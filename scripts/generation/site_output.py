"""Write static files and verify local references without a browser or network."""

from html.parser import HTMLParser
import json
from pathlib import Path
import posixpath
import re
import shutil
import subprocess
from urllib.parse import unquote, urlsplit


def write_if_changed(path: Path, content: str) -> bool:
    data = content.encode("utf-8")
    if path.is_file() and path.read_bytes() == data:
        return False
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)
    return True


def stage_site(site: Path, destination: Path, rendered: dict[Path, str]) -> None:
    """Assemble a fresh Pages artifact without copying local drafts or stale generated files."""
    destination = destination.resolve()
    source_root = site.resolve()
    if destination.is_relative_to(source_root):
        raise ValueError("The output directory must be outside site/")
    if destination.exists() and (not destination.is_dir() or any(destination.iterdir())):
        raise ValueError(f"Choose a new or empty output directory: {destination}")

    # Use the index for membership, but read the working copy for local previews.
    try:
        tracked = subprocess.check_output(["git", "ls-files", "-z", "--error-unmatch", "--", "."], cwd=site)
    except subprocess.CalledProcessError as exc:
        raise ValueError("Staging requires a Git checkout with tracked site files") from exc
    destination.mkdir(parents=True, exist_ok=True)
    for name in tracked.decode("utf-8").split("\0"):
        if not name:
            continue
        source = site / name
        if source in rendered:
            continue
        if source.is_symlink() or not source.resolve().is_relative_to(source_root):
            raise ValueError(f"Invalid static site input: {name}")
        target = destination / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, target)
    for path, content in rendered.items():
        write_if_changed(destination / path.relative_to(site), content)
    (destination / ".nojekyll").touch()


class _Links(HTMLParser):
    def __init__(self, page: str, files: set[str]):
        super().__init__()
        self.page = page
        self.files = files
        self.errors: list[str] = []

    def handle_starttag(self, tag, attrs):
        for name, value in attrs:
            if name not in {"href", "src", "data-ledger-url"} or not value:
                continue
            link = urlsplit(value)
            if link.scheme or link.netloc or not link.path:
                continue
            path = unquote(link.path)
            base = "" if path.startswith("/") else posixpath.dirname(self.page)
            target = posixpath.normpath(posixpath.join(base, path.lstrip("/")))
            index = posixpath.normpath(posixpath.join(target, "index.html"))
            if index not in self.files and (path.endswith("/") or target not in self.files):
                self.errors.append(f"{self.page}:{self.getpos()[0]}: missing local target {value}")


def check_site(site: Path, rendered: dict[Path, str] | None = None) -> list[str]:
    """Check the deployment tree, overlaying fresh outputs during read-only PR checks."""
    overlay = {p.relative_to(site).as_posix(): text for p, text in (rendered or {}).items()}
    files = {p.relative_to(site).as_posix() for p in site.rglob("*") if p.is_file()} | overlay.keys()

    def read(name: str) -> str:
        return overlay[name] if name in overlay else (site / name).read_text(encoding="utf-8")

    errors = []
    for page in sorted(files):
        if page.endswith(".html"):
            parser = _Links(page, files)
            parser.feed(read(page))
            parser.close()
            errors.extend(parser.errors)

    # These resources are loaded by JavaScript and may be absent on a clean checkout.
    for name, key in (("assets/contributors.json", "contributors"), ("assets/defects_ledger.json", "items")):
        if name not in files:
            errors.append(f"Missing {name}")
            continue
        try:
            data = json.loads(read(name))
        except ValueError:
            data = None
        if not isinstance(data, dict) or not isinstance(data.get(key), list):
            errors.append(f"{name}: expected a list at {key}")
    if "review-version.json" not in files:
        return errors + ["Missing review-version.json"]
    try:
        revision = json.loads(read("review-version.json"))
    except ValueError:
        revision = None
    if not isinstance(revision, str) or not re.fullmatch(r"[a-f0-9]{64}", revision):
        return errors + ["Invalid review-version.json"]
    for prefix in ("", "en/"):
        for name in ("review.html", "pilot.html"):
            page = prefix + name
            if page not in files:
                errors.append(f"Missing {page}")
                continue
            payload = read(page).partition('id="review-data">')[2].partition("</script>")[0]
            try:
                data = json.loads(payload)
            except ValueError:
                errors.append(f"{page}: invalid review data")
                continue
            if (not isinstance(data, dict) or data.get("revision") != revision
                    or data.get("practice") is not (name == "pilot.html")):
                errors.append(f"{page}: wrong review revision or practice mode")
    return errors
