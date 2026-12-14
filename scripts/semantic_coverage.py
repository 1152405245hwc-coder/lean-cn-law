"""Check national law → article → Lean theorem evidence and list coverage gaps.

Each shard is a JSON list of {law_id, article, module, theorem}. Article keys
follow the national skeleton (e.g. "17_1" for article 17-1, "body" if unnumbered).
This checks references; reviewers assess the substance of each proof.
"""

from __future__ import annotations

import argparse
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FIELDS = {"law_id", "article", "module", "theorem"}
SECTION = re.compile(
    r'^def s_\w+ : Sec := ⟨"(?P<law>cn_\d+_\d+)#(?:art(?P<number>\d+(?:_\d+)?)|body)", '
    r'"(?P=law)", \d+, \.inForce,', re.MULTILINE
)
_MODULE_NAME = r"[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*"
_GENERATED_LINE = re.compile(
    rf'^(?:import (?P<module>{_MODULE_NAME})|namespace {_MODULE_NAME}|'
    rf'open {_MODULE_NAME}(?: {_MODULE_NAME})*|def s_\w+ : Sec := ⟨(?:'
    r'(?<![\w#])"[^"\\\r\n]*(?:\\[^\r\n][^"\\\r\n]*)*"|'
    r'[\w \t.,:()\[\]{}⟨⟩#])*⟩)[ \t]*(?:--[^\r\n]*)?\r?$',
    re.MULTILINE,
)
_PREFIX_TRIVIA = re.compile(r"\s+|--[^\n]*|/-")
_COMMENT_TOKEN = re.compile(r"/-|-/")
_PART_SUFFIX = re.compile(r"\.Part(?:00[1-9]|0[1-9][0-9]|[1-9][0-9]{2,})\Z")


def _generated_lines(source: str):
    """Stop at the first line outside the generator's restricted format."""
    pos = 0
    imports = True
    while pos < len(source):
        trivia = _PREFIX_TRIVIA.match(source, pos)
        if trivia is not None:
            pos = trivia.end()
            if trivia[0] == "/-":
                depth = 1
                while depth:
                    end = _COMMENT_TOKEN.search(source, pos)
                    if end is None:
                        return
                    depth += 1 if end[0] == "/-" else -1
                    pos = end.end()
            continue
        line = _GENERATED_LINE.match(source, pos)
        if line is None or (line["module"] is not None and not imports):
            return
        if line["module"] is None:
            imports = False
        yield line
        pos = line.end()


def _live_articles(root: Path, statute: dict) -> set[str]:
    """Use actual live article IDs, including insertions, never 1..article_count."""
    module = root.joinpath(*statute["module"].split("."))
    lines = list(_generated_lines(module.with_suffix(".lean").read_text(encoding="utf-8")))
    imports = {
        line["module"] for line in lines
        if line["module"] and line["module"].rsplit(".", 1)[0] == statute["module"]
        and _PART_SUFFIX.search(line["module"])
    }
    for name in sorted(imports):
        path = root.joinpath(*name.split(".")).with_suffix(".lean")
        lines.extend(_generated_lines(path.read_text(encoding="utf-8")))
    return {
        match["number"] or "body"
        for line in lines
        for match in SECTION.finditer(line[0])
        if match["law"] == statute["law_id"]
    }


def _statutes(root: Path) -> dict[str, dict]:
    catalog = json.loads((root / "reports/national_300_skeleton_index.json").read_text(encoding="utf-8"))
    statutes = {row["law_id"]: row for row in catalog["statutes"]}
    if not statutes or len(statutes) != len(catalog["statutes"]) or len(statutes) != catalog["totals"]["live_statutes"]:
        raise ValueError("National statute index has duplicate IDs or an inconsistent total")
    return statutes


def collect_coverage(root: Path = ROOT, *, theorems: dict[str, list[str]] | None = None) -> dict:
    """Derive the numerator and denominator from the same national statute catalog."""
    statutes = _statutes(root)
    if theorems is None:
        # As in --check-topic, inspect sources even before global registries are refreshed.
        if __package__:
            from .sync_registry import discover_public_theorems_by_module
        else:
            from sync_registry import discover_public_theorems_by_module

        theorems = discover_public_theorems_by_module(root)

    records = []
    articles: dict[str, set[str]] = {}
    witnesses: dict[tuple[str, str], str] = {}
    for shard in sorted((root / "data/semantic_coverage").glob("*.json")):
        rows = json.loads(shard.read_text(encoding="utf-8"))
        if not isinstance(rows, list) or not rows:
            raise ValueError(f"{shard.name}: expected a non-empty JSON array")
        for i, row in enumerate(rows, 1):
            where = f"{shard.name} row {i}"
            if not isinstance(row, dict) or set(row) != FIELDS or not all(
                isinstance(v, str) and v and v == v.strip() for v in row.values()
            ):
                raise ValueError(f"{where}: expected non-empty strings for {sorted(FIELDS)}")
            law, article = row["law_id"], row["article"]
            module, theorem = row["module"], row["theorem"]
            if law not in statutes:
                raise ValueError(f"{where}: unknown national law {law}")
            if law not in articles:
                articles[law] = _live_articles(root, statutes[law])
            if article not in articles[law]:
                raise ValueError(f"{where}: unknown live article {law} / {article}")
            if not module.startswith(("CnLaw.Semantics.", "CnLaw.Findings.")) or theorem not in theorems.get(module, []):
                raise ValueError(f"{where}: missing public semantic or findings theorem {theorem} in {module}")
            key = module, theorem
            if key in witnesses:
                raise ValueError(f"{where}: duplicate theorem {theorem} already used at {witnesses[key]}")
            witnesses[key] = where
            records.append(row)
    if not records:
        raise ValueError("No evidence shards found in data/semantic_coverage/")

    counts: dict[str, int] = {}
    queue = []
    for law, row in sorted(statutes.items()):
        dept = row["department"]
        counts[dept] = counts.get(dept, 0) + int(law in articles)
        queue.append({
            "law_id": law,
            "short_title": row["short_title"],
            "department_en": row["department_en"],
            "article_count": row["article_count"],
            "covered": law in articles,
        })
    return {
        "total": len(statutes),
        "covered": len(articles),
        "uncovered": len(statutes) - len(articles),
        "by_department": counts,
        "law_ids": sorted(articles),
        "statutes": queue,
        "records": records,
    }


def article_report(law_id: str, bounds: list[str] | None = None, *, root: Path = ROOT) -> dict:
    """List actual live addresses, including those without a registered witness."""
    statute = _statutes(root).get(law_id)
    if statute is None:
        raise ValueError(f"Unknown national law {law_id}")
    keys = sorted(_live_articles(root, statute),
                  key=lambda key: () if key == "body" else tuple(map(int, key.split("_"))))
    if not keys:
        raise ValueError(f"No live articles found for {law_id}")
    if bounds:
        first, last = bounds
        for key in bounds:
            if key not in keys:
                raise ValueError(f"Unknown live article {law_id} / {key}")
        keys = keys[keys.index(first):keys.index(last) + 1]
        if not keys:
            raise ValueError("Article range is reversed")

    data = collect_coverage(root)
    witnesses = {key: [] for key in keys}
    for record in data["records"]:
        if record["law_id"] == law_id and record["article"] in witnesses:
            witnesses[record["article"]].append({
                "path": record["module"].replace(".", "/") + ".lean",
                "theorem": record["theorem"],
            })
    return {
        "law_id": law_id,
        "short_title": statute["short_title"],
        "national_registered_laws": data["covered"],
        "national_laws": data["total"],
        "national_registered_articles": len({(r["law_id"], r["article"]) for r in data["records"]}),
        "registered_in_selection": sum(bool(items) for items in witnesses.values()),
        "articles": [{"article": key, "witnesses": items} for key, items in witnesses.items()],
        "note": "Local registrations only. Check source, PRs and Projects separately. Claim status unknown.",
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--uncovered", action="store_true", help="List laws without registered proofs")
    parser.add_argument("--department", help="Filter the statute list by national department ID, e.g. Economic")
    parser.add_argument("--law-id", help="List live articles and registered proofs for one national law")
    parser.add_argument("--articles", nargs=2, metavar=("FIRST", "LAST"),
                        help="Inclusive live article keys for --law-id, e.g. 937 950")
    parser.add_argument("--json", action="store_true", help="Print full national totals and filtered statute list")
    args = parser.parse_args()
    if args.articles and not args.law_id:
        parser.error("--articles requires --law-id")
    if args.law_id and (args.uncovered or args.department):
        parser.error("--law-id cannot be combined with statute list filters")
    try:
        if args.law_id:
            report = article_report(args.law_id, args.articles)
            if args.json:
                print(json.dumps(report, ensure_ascii=False, indent=2))
                return
            print(f"National registrations: {report['national_registered_laws']}/{report['national_laws']} laws, "
                  f"{report['national_registered_articles']} distinct article keys")
            print(f"{args.law_id} {report['short_title']}: "
                  f"{report['registered_in_selection']}/{len(report['articles'])} selected keys registered")
            print(report["note"])
            print("article\tregistration\tproofs")
            for row in report["articles"]:
                proofs = " | ".join(f"{w['path']} {w['theorem']}" for w in row["witnesses"])
                state = "registered" if proofs else "unregistered"
                print(f"{row['article']}\t{state}\t{proofs}")
            return
        data = collect_coverage()
    except (ValueError, OSError) as error:
        parser.error(str(error))
    departments = sorted({r["department_en"] for r in data["statutes"]})
    if args.department and args.department not in departments:
        parser.error("Choose --department from " + ", ".join(departments))
    data["statutes"] = [
        row for row in data["statutes"]
        if (not args.uncovered or not row["covered"])
        and (not args.department or args.department == row["department_en"])
    ]
    if args.json:
        print(json.dumps(data, ensure_ascii=False, indent=2))
        return
    done, total = data["covered"], data["total"]
    print(f"National laws with registered Lean topics: {done}/{total} ({done / total:.1%})")
    if args.uncovered or args.department:
        print("law_id\tdepartment\tregistration\tarticles\ttitle")
        for row in data["statutes"]:
            state = "registered" if row["covered"] else "unregistered"
            print(f"{row['law_id']}\t{row['department_en']}\t{state}\t{row['article_count']}\t{row['short_title']}")


if __name__ == "__main__":
    main()
