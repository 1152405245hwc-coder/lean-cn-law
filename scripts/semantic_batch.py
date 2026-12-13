"""Read-only PR summary of changes to evidenced national statute topics."""

from __future__ import annotations

import argparse
from io import BytesIO
import json
from pathlib import Path
import subprocess
import tarfile

ROOT = Path(__file__).resolve().parents[1]
SHARDS = "data/semantic_coverage"


def base_records(base: str, root: Path = ROOT) -> list[dict[str, str]]:
    """Read all old shards in one Git archive, including those deleted by a PR."""
    def git(*args: str) -> bytes:
        return subprocess.check_output(["git", *args], cwd=root)

    sha = git("rev-parse", "--verify", "--end-of-options", base + "^{commit}").decode().strip()
    if not git("ls-tree", sha, "--", SHARDS):
        return []
    data = git("archive", "--format=tar", f"{sha}:{SHARDS}")
    rows = []
    with tarfile.open(fileobj=BytesIO(data), mode="r:") as archive:
        for member in archive:
            if member.isfile() and "/" not in member.name and member.name.endswith(".json"):
                rows.extend(json.load(archive.extractfile(member)))
    return rows


def summarize(before: list[dict[str, str]], after: list[dict[str, str]], total: int) -> str:
    """Separate first registrations from additions to previously registered laws."""
    prior = {r["law_id"] for r in before}
    current = {r["law_id"] for r in after}
    old_articles = {(r["law_id"], r["article"]) for r in before}
    extra = {(r["law_id"], r["article"]) for r in after if r["law_id"] in prior} - old_articles
    needed = max(0, total // 2 + 1 - len(current))
    lines = [
        "### 全国法律专题登记预览 / National statute topic preview",
        "",
        f"已登记 Registered **{len(prior)} → {len(current)} / {total}** · "
        f"首次登记 First registrations **{len(current - prior)}** · "
        f"原有法律新增条号 Additional articles in existing laws **{len(extra)}**",
        "",
    ]
    if needed:
        lines.append(f"距过半还需 {needed} 部 / Laws needed for a majority **{needed}**")
    else:
        lines.append(f"当前覆盖率 / Current coverage **{len(current) / total:.1%}**")
    if prior - current:
        lines.append(f"请核查失去全部登记的法律 / Check lost registrations **{len(prior - current)}**.")
    lines.extend([
        "",
        "只统计登记变化。请复核法源、适用条件、例外与边界证明。已有专题的深化和纠错同样优先。",
        "Registrations only. Review sources, scope, exceptions and boundary proofs. "
        "Give extensions and corrections equal priority.",
        "",
        "选题 / Find a batch — `python scripts/semantic_coverage.py --uncovered`",
    ])
    return "\n".join(lines)


if __name__ == "__main__":
    from semantic_coverage import collect_coverage

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", required=True, help="PR base commit or local reference")
    args = parser.parse_args()
    coverage = collect_coverage(ROOT)
    print(summarize(base_records(args.base), coverage["records"], coverage["total"]))
