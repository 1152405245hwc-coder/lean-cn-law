"""Required incremental architecture check; semantic agreement is a separate advisory."""
import argparse
import hashlib
from datetime import date, datetime, timezone
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
TRANSITION_MANIFEST = Path(__file__).resolve().with_name("semantics_conformance_transition.json")
sys.path.insert(0, str(ROOT / "scripts"))


def complete_source_rows(source: dict) -> list[str]:
    """Read optional, independently pinned raw text through the existing corpus parser."""
    text = source.get("complete_text")
    if text is None:
        return []
    from parsers import article_parts, child_paths, ITEM_RE, parse_cn_numeral, parse_single_markdown
    manifest = (ROOT / text["manifest"]).resolve()
    file = (manifest.parent / text["file"]).resolve()
    if not (manifest.is_relative_to(ROOT / "corpus") and file.is_relative_to(ROOT / "corpus")):
        raise ValueError("Complete source evidence must be in the corpus")
    [row] = [r for r in json.loads(manifest.read_text(encoding="utf-8"))
             if r["file"] == text["file"]]
    if (row.get("law_id"), row.get("edition"), row.get("kind")) != (
            source["law"], source["edition"], "consolidated_edition"):
        raise ValueError(f"Complete source does not attest the registered law edition: {file}")
    raw = file.read_bytes()
    if hashlib.sha256(raw).hexdigest() != row["body_sha256"]:
        raise ValueError(f"Complete source digest mismatch: {file}")
    articles = parse_single_markdown(source["law"], file, file.relative_to(ROOT).as_posix(), source_bytes=raw)
    q = lambda x: json.dumps(x, ensure_ascii=False)
    result = []
    for article in articles:
        base, suffix = article_parts(article.article_no)
        paragraphs = "[" + ", ".join(q(str(p.para_no)) for p in article.paragraphs) + "]"
        children = json.dumps(child_paths(article))
        def add(path: str, quote: str) -> None:
            if quote.strip():
                result.append(f"⟨⟨⟨.registered {q(source['law'])}, {q(source['edition'])}, "
                              f"⟨{base},{suffix}⟩, {q(path)}⟩, {q(quote)}⟩, {paragraphs}, {children}⟩")
        add("0", article.full_text)
        for para in article.paragraphs:
            add(str(para.para_no), "\n".join([para.text, *para.items]))
            for item in para.items:
                label = ITEM_RE.match(item)
                if label:
                    n = parse_cn_numeral(label.group(1) or label.group(2))
                    add(f"{para.para_no}.{n}", item)
    return result


def structural_snapshot_inputs() -> tuple[list[str], str, str]:
    """Reuse independently reviewed snapshot metadata; import skeletons only."""
    records = json.loads((ROOT / "scripts/norm_verify_registrations.json").read_text(encoding="utf-8"))["sources"]
    imports, values, complete = set(), [], []
    for source in records:
        statute, fingerprint = source["statute"], source["fingerprint"]
        for decl in (statute, fingerprint):
            if not all(part.isidentifier() for part in decl.split(".")):
                raise ValueError(f"Invalid structural source declaration: {decl}")
            imports.add(decl.rsplit(".", 1)[0])
        quote = lambda key: json.dumps(source[key], ensure_ascii=False)
        values.append(f"⟨⟨{quote('law')}, {quote('edition')}⟩, {statute}, "
                      f"{quote('effective')}, {fingerprint}, {quote('sha256')}⟩")
        complete.extend(complete_source_rows(source))
    # Bound elaboration depth without changing the Lean proof budget.
    chunks = ["[" + ",\n".join(complete[i:i+64]) + "]" for i in range(0,len(complete),64)]
    rendered_complete = "(List.flatten [" + ",\n".join(chunks) + "])"
    return sorted(imports), "[" + ", ".join(values) + "]", rendered_complete


def _is_positive_int(value) -> bool:
    return isinstance(value, int) and not isinstance(value, bool) and value > 0


def load_transition_config(manifest_path: Path = TRANSITION_MANIFEST) -> dict | None:
    """Load and validate the bounded pre-#1864 transition manifest; None restores full strictness."""
    if not manifest_path.is_file():
        return None
    data = json.loads(manifest_path.read_text(encoding="utf-8"))
    if not isinstance(data, dict):
        raise ValueError(f"Transition manifest must be a JSON object: {manifest_path}")
    expires_raw = data.get("expires_on")
    if not isinstance(expires_raw, str):
        raise ValueError(f"Transition manifest missing string expires_on: {manifest_path}")
    date.fromisoformat(expires_raw)
    grandfathered = data.get("grandfathered_prs", [])
    excluded = data.get("excluded_negative_controls", [])
    if not isinstance(grandfathered, list) or not all(_is_positive_int(n) for n in grandfathered):
        raise ValueError(f"Transition manifest grandfathered_prs must be positive ints: {manifest_path}")
    if not isinstance(excluded, list) or not all(_is_positive_int(n) for n in excluded):
        raise ValueError(f"Transition manifest excluded_negative_controls must be positive ints: {manifest_path}")
    overlap = sorted(set(grandfathered) & set(excluded))
    if overlap:
        raise ValueError(f"Transition manifest lists excluded negative controls as grandfathered: {overlap}")
    return {
        "expires_on": expires_raw,
        "grandfathered_prs": frozenset(grandfathered),
        "excluded_negative_controls": frozenset(excluded),
    }


def detect_pr_number(explicit_pr: int | None = None, environ: dict[str, str] | None = None) -> int | None:
    """Resolve the current PR number from CLI override or GitHub Actions pull_request payload."""
    if explicit_pr is not None:
        if not _is_positive_int(explicit_pr):
            raise ValueError(f"--pr-number must be a positive integer, got {explicit_pr!r}")
        return explicit_pr
    env = os.environ if environ is None else environ
    if env.get("GITHUB_EVENT_NAME") not in {"pull_request", "pull_request_target"}:
        return None
    event_path = env.get("GITHUB_EVENT_PATH")
    if not event_path:
        return None
    path = Path(event_path)
    if not path.is_file():
        return None
    try:
        payload = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None
    pr = payload.get("pull_request") if isinstance(payload, dict) else None
    number = pr.get("number") if isinstance(pr, dict) else None
    return number if _is_positive_int(number) else None


def is_grandfathered_pr(
    pr_number: int | None,
    *,
    today: date | None = None,
    manifest_path: Path = TRANSITION_MANIFEST,
) -> tuple[bool, str | None]:
    """Return (True, expires_on) only for an explicitly listed pre-#1864 PR within the active window."""
    if pr_number is None:
        return (False, None)
    config = load_transition_config(manifest_path)
    if config is None:
        return (False, None)
    current_day = datetime.now(timezone.utc).date() if today is None else today
    expires = date.fromisoformat(config["expires_on"])
    if current_day > expires:
        return (False, None)
    if pr_number in config["excluded_negative_controls"]:
        return (False, None)
    if pr_number in config["grandfathered_prs"]:
        return (True, config["expires_on"])
    return (False, None)


def changed_modules(base):
    output = subprocess.check_output(
        ["git", "diff", "--name-only", "-z", "--diff-filter=ACMR", base, "HEAD", "--", "CnLaw/Semantics"],
        cwd=ROOT,
    )
    return sorted({p[:-5].replace("/", ".") for p in output.decode().split("\0") if p.endswith(".lean")})


def scripts_lean_violations(base, root=ROOT, head="HEAD"):
    """Legacy Lean scripts can shrink; new Lean belongs to a library or test target."""
    changes = subprocess.check_output(
        ["git", "diff", "--no-renames", "--name-only", "-z", "--diff-filter=AMT",
         base, head, "--", ":(icase,glob)scripts/**/*.lean"], cwd=root,
    )
    violations = []
    for path in filter(None, changes.decode().split("\0")):
        before = subprocess.run(["git", "show", f"{base}:{path}"], cwd=root,
                                capture_output=True, check=False)
        after = subprocess.check_output(["git", "show", f"{head}:{path}"], cwd=root)
        # Require an ordered byte-line subsequence, so migrations can remove
        # legacy material but cannot add or rewrite Lean inside scripts.
        old_lines = iter(before.stdout.splitlines(keepends=True))
        if before.returncode or not all(
            any(new == old for old in old_lines) for new in after.splitlines(keepends=True)
        ):
            violations.append(path)
    return violations


def edition_owner_candidates(root=ROOT) -> set[str]:
    """Find import candidates, not owners. Lean checks actual compiled attributes.

    Keep dedicated Editions modules visible for older direct metadata. An explicit
    family attribute in an ordinary single-file topic must also be visible even
    if a new duplicate owner deliberately does not import it.
    """
    return {".".join(p.relative_to(root).with_suffix("").parts)
            for p in (root / "CnLaw/Semantics").rglob("*.lean")
            if p.name == "Editions.lean" or
            "legal_edition_family" in p.read_text(encoding="utf-8")}


def changed_edition_candidates(changed: list[str], candidates: set[str],
                               base: str | None, root=ROOT) -> set[str]:
    """Also inspect previous text so deleting a family marker cannot hide its consumers."""
    result = set(changed) & candidates
    if base is not None:
        for module in set(changed) - result:
            path = module.replace(".", "/") + ".lean"
            previous = subprocess.run(["git", "show", f"{base}:{path}"], cwd=root,
                                      stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                                      check=False)
            if previous.returncode == 0 and b"legal_edition_family" in previous.stdout:
                result.add(module)
    return result


def edition_reverse_dependents(changed_owners: set[str], root=ROOT) -> set[str]:
    """Import candidates only: the authoritative identity/key check is in Lean.

    If an Editions owner changes, validate its contract against source bindings
    in unchanged consumers without turning all of their old architecture debt
    into a new required gate.
    """
    from semantic_mutation_check import discover_direct_importers
    seen = set()
    queue = [m.replace(".", "/") + ".lean" for m in changed_owners]
    same_topics = {p.relative_to(root).as_posix()
                   for owner in queue if Path(owner).name == "Editions.lean"
                   for p in (root / owner).parent.rglob("*.lean")}
    while queue:
        path = queue.pop()
        if path in seen:
            continue
        seen.add(path)
        queue.extend(p for p in discover_direct_importers(path, root)
                     if p.startswith("CnLaw/Semantics/") and p not in seen)
    return {p.removesuffix(".lean").replace("/", ".") for p in seen | same_topics}


def module_build_batches(imports, platform=None):
    """Use a single Lake graph on POSIX when safely within the argument budget."""
    if (os.name if platform is None else platform) == "nt":
        return [imports[i:i + 140] for i in range(0, len(imports), 140)]
    # Bound the direct subprocess argv (not a shell string). Keep space for
    # the environment and fixed command, even on systems with lower ARG_MAX.
    limit = 60_000
    batches, batch = [], []
    used = 0
    for module in imports:
        size = len(os.fsencode(module)) + 1
        if batch and used + size > limit:
            batches.append(batch)
            batch, used = [], 0
        batch.append(module)
        used += size
    if batch:
        batches.append(batch)
    return batches


def main(argv: list[str] | None = None):
    parser = argparse.ArgumentParser(__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--base")
    mode.add_argument("--inventory", action="store_true", help="report all existing Semantics files; advisory")
    parser.add_argument(
        "--pr-number",
        type=int,
        default=None,
        help="PR number for bounded pre-#1864 transition check; auto-detected in GitHub Actions PR runs",
    )
    parser.add_argument(
        "--transition-manifest",
        type=Path,
        default=TRANSITION_MANIFEST,
        help=argparse.SUPPRESS,
    )
    args = parser.parse_args(argv)
    advisory_transition = False
    expires_on = None
    pr_number = None
    if args.inventory:
        modules = sorted(".".join(p.relative_to(ROOT).with_suffix("").parts)
                         for p in (ROOT / "CnLaw/Semantics").rglob("*.lean"))
    else:
        violations = scripts_lean_violations(args.base)
        if violations:
            raise SystemExit(
                "New or rewritten Lean is not allowed in scripts; move it to its owning "
                "Lean library or reviewed test module:\n" + "\n".join(violations)
            )
        modules = changed_modules(args.base)
        pr_number = detect_pr_number(args.pr_number)
        advisory_transition, expires_on = is_grandfathered_pr(
            pr_number, manifest_path=args.transition_manifest
        )
    if not modules:
        print("No added or modified Semantics modules.")
        return 0
    if any(not all(part.isidentifier() for part in m.split(".")) for m in modules):
        raise ValueError("Unsupported module name in Semantics change")
    # Central owners must be visible even if a parallel definition does not
    # import the pre-existing owner. The checked set remains the diff only.
    owners = edition_owner_candidates()
    changed_owners = changed_edition_candidates(modules, owners, args.base)
    structural_imports, structures, complete_sources = structural_snapshot_inputs()
    imports = sorted(set(modules) | owners | edition_reverse_dependents(changed_owners) | set(structural_imports))
    for batch in module_build_batches(imports):
        subprocess.run(["lake", "build", "CnLawNormVerify.Conformance", *batch],
                       cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory() as tmp:
        driver = Path(tmp) / "Audit.lean"
        driver.write_text("".join(f"import {m}\n" for m in imports)
                          + "import CnLawNormVerify.Conformance\n"
                          + "\n#eval auditSemantics [" + ", ".join(f'"{m}"' for m in modules) + "]"
                          + (' "." true true' if advisory_transition else ' "." true false' if args.inventory else ' "." false false')
                          + ' ' + structures + ' ' + complete_sources + "\n",
                          encoding="utf-8")
        if advisory_transition:
            proc = subprocess.run(
                ["lake", "env", "lean", str(driver)],
                cwd=ROOT,
                check=False,
                stdout=subprocess.PIPE,
                text=True,
                encoding="utf-8",
            )
            sys.stdout.write(proc.stdout)
            if proc.returncode:
                raise subprocess.CalledProcessError(proc.returncode, proc.args, output=proc.stdout)
            error_count = sum(1 for line in proc.stdout.splitlines() if line.startswith("ERROR "))
            if error_count:
                warning = (
                    f"Pre-#1864 grandfathered PR #{pr_number}: {error_count} Semantics conformance "
                    f"diagnostic(s) recorded as migration debt under bounded transition window "
                    f"(expires {expires_on})."
                )
                print(f"::warning::{warning}")
                summary_path = os.environ.get("GITHUB_STEP_SUMMARY")
                if summary_path:
                    with open(summary_path, "a", encoding="utf-8") as fh:
                        fh.write(
                            f"\n### Semantics 架构过渡期提示（PR #{pr_number}）\n"
                            f"- 过渡窗口截止日期：`{expires_on}`（到期自动恢复严格门禁）\n"
                            f"- 本次记录存量迁移诊断：**{error_count}** 项（详见步骤日志）\n"
                        )
            else:
                print(
                    f"Pre-#1864 grandfathered PR #{pr_number} passed strict Semantics conformance "
                    f"with 0 structural issues."
                )
        else:
            subprocess.run(["lake", "env", "lean", str(driver)], cwd=ROOT, check=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
