"""Join semantic candidates, Lean proof references and curated public review events."""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
REPORT = ROOT / "reports/national_300_semantic_audit"
DATA = ROOT / "results/national_300_semantic_audit"
OUTPUT = REPORT / "review-ledger.md"
REPO = "https://github.com/lean-cn-law/lean-cn-law"
STAGES = {"claim": "认领", "opinion": "意见", "objection": "异议",
          "revision": "模型修订", "decision": "复核处置"}


def read_lines(path):
    return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]


def unique(rows, key):
    result = {}
    for row in rows:
        cid = row[key]
        if not re.fullmatch("[a-f0-9]{12}", cid) or cid in result:
            raise ValueError(f"Invalid or duplicate candidate {cid}")
        result[cid] = row
    return result


def candidates():
    original = unique(read_lines(REPORT / "survived_candidates.jsonl"), "id")
    indexed = []
    for part, key in (("a", "items"), ("b", "candidates")):
        doc = json.loads((DATA / f"proof_index_part_{part}.json").read_text(encoding="utf-8"))
        entries = doc[key]
        stats = Counter(row["proof_status"] for row in entries)
        summary = doc["summary"]
        if len(entries) != summary["total_candidates"] or any(
            stats[key] != summary[key] for key in
            ("lean_proved_new", "lean_proved_existing", "doctrinal_review_only")
        ):
            raise ValueError(f"Proof index {part} totals disagree")
        indexed.extend(entries)
    index = unique(indexed, "candidate_id")
    if original.keys() != index.keys():
        raise ValueError(f"Proof index differs from candidates: {original.keys() ^ index.keys()}")

    headings = {}
    for path in sorted(REPORT.glob("[0-9][0-9]_*.md")):
        lines = path.read_text(encoding="utf-8").splitlines()
        dept = re.search(r"【(.+?)】", lines[0])[1]
        for lineno, line in enumerate(lines, 1):
            match = re.match(r"### (\d+)\. .*?：(.*)", line)
            if match:
                k = (dept, match[2])
                if k in headings:
                    raise ValueError(f"Ambiguous report heading {k}")
                headings[k] = (path.name, lineno, int(match[1]))
    from sync_registry import discover_public_theorems_by_module
    declarations = discover_public_theorems_by_module(ROOT)
    files = {}
    for cid, row in index.items():
        source = original[cid]
        if row["title"] not in (source["headline"], source.get("refined_title")):
            raise ValueError(f"Wrong candidate title {cid}")
        name, line, number = headings.pop((row["department"], row["title"]))
        row["location"] = (name, line, number)
        row["issue"] = 440 + max(2, int(name[:2]))
        file = row["lean_file"]
        if row["proof_status"] == "doctrinal_review_only":
            if file or row["theorems"]:
                raise ValueError(f"Unexpected theorem for {cid}")
            continue
        if not file.startswith("CnLaw/") or ".." in Path(file).parts or not row["theorems"]:
            raise ValueError(f"Missing proof for {cid}")
        if file not in files:
            files[file] = (ROOT / file).read_text(encoding="utf-8")
        for theorem in row["theorems"]:
            module = file.removesuffix(".lean").replace("/", ".")
            if theorem not in declarations[module]:
                raise ValueError(f"Wrong declaration {cid}: {theorem}")
            ident = theorem.split(".")[-1]
            match = re.search(r"\btheorem\s+" + re.escape(ident) + r"(?![\w'])", files[file])
            if not match:
                raise ValueError(f"Broken theorem link {cid}: {theorem}")
            row.setdefault("proof_line", files[file].count("\n", 0, match.start()) + 1)
    if headings:
        raise ValueError("Report contains unindexed candidates")
    return index


def group_events(rows, index):
    grouped = defaultdict(list)
    seen = set()
    for event in rows:
        kind = event["kind"]
        if kind not in STAGES or not event["ids"] or not event["note"].strip():
            raise ValueError(f"Invalid event {event}")
        if kind in ("revision", "decision") and not event.get("pr"):
            raise ValueError("Model revisions and dispositions require a reviewed PR")
        for key in ("issue", "comment", "pr"):
            if key != "pr" or key in event:
                if type(event[key]) is not int or event[key] <= 0:
                    raise ValueError(f"Invalid {key}")
        for cid in event["ids"]:
            key = (cid, event["comment"], kind, event.get("pr"))
            if index[cid]["issue"] != event["issue"] or key in seen:
                raise ValueError(f"Wrong department or duplicate {key}")
            seen.add(key)
            grouped[cid].append(event)
    return grouped


def render(index, grouped):
    counts = Counter(r["proof_status"] for r in index.values())
    out = [
        "# 全国法律语义体检 · 法学复核追踪 / Legal review ledger", "",
        f"共 {len(index)} 项。新增证明索引 {counts['lean_proved_new']} 项，既有证明索引 "
        f"{counts['lean_proved_existing']} 项，单列法学判断 {counts['doctrinal_review_only']} 项。"
        f"已有认领或意见关联 {len(grouped)} 项。", "",
        "证明仅针对模型前提。下表记录意见和认领，处置以链接中的独立复核记录为准。空白表示尚无关联记录。"
        "点击分册序号查看候选，点击证明查看首条定理。检索编号可在 "
        "[A 组](../../results/national_300_semantic_audit/proof_index_part_a.json) 或 "
        "[B 组](../../results/national_300_semantic_audit/proof_index_part_b.json) 查看完整证明列表。", "",
        "Proof links concern model assumptions. Claims and opinions do not establish legal conclusions. "
        "Open the linked discussion to challenge a premise or supply evidence.", "",
        "生成方法见[维护手册](../../docs/maintainer-playbook.md) · "
        "[Maintenance](../../docs/en/maintainer-playbook.md)", "",
    ]
    last = None
    for cid, row in sorted(index.items(), key=lambda pair: pair[1]["location"]):
        if row["department"] != last:
            if last:
                out.append("")
            last = row["department"]
            out.extend([f"## {last} · [讨论 #{row['issue']}]({REPO}/issues/{row['issue']})", "",
                        "| 分册 | 候选编号 | 法条 | 模型 | 意见与进度 |",
                        "|---|---|---|---|---|"])
        name, line, number = row["location"]
        ref = "单列法学判断"
        if row["lean_file"]:
            ref = f"[证明](../../{row['lean_file']}#L{row['proof_line']})"
        history = []
        for e in grouped.get(cid, []):
            url = f"{REPO}/issues/{e['issue']}#issuecomment-{e['comment']}"
            link = f" [PR #{e['pr']}]({REPO}/pull/{e['pr']})" if "pr" in e else ""
            history.append(f"[{STAGES[e['kind']]}]({url}) {e['note']}{link}")
        law = row["law"].strip("《》")
        out.append(f"| [{number}]({name}?plain=1#L{line}) | `{cid}` | {law}{row['article']} | {ref} | "
                   + " / ".join(history).replace("|", "\\|") + " |")
    return "\n".join(out) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--pending", action="store_true", help="List public comments awaiting linkage")
    args = parser.parse_args()
    index = candidates()
    events = read_lines(DATA / "review_events.jsonl")
    result = render(index, group_events(events, index))
    if args.pending:
        from repo_rsi_digest import API_BASE, DEFAULT_REPO, _gh_paginate, _resolve_github_token
        token = _resolve_github_token()
        linked = {e["comment"] for e in events}
        for issue in sorted({r["issue"] for r in index.values()}):
            url = f"{API_BASE}/repos/{DEFAULT_REPO}/issues/{issue}/comments?per_page=100"
            for comment in _gh_paginate(url, token):
                if comment["id"] not in linked:
                    print(comment["html_url"])
    elif args.check:
        if OUTPUT.read_bytes() != result.encode("utf-8"):
            raise SystemExit("Run python scripts/review_ledger.py to refresh the ledger")
    else:
        OUTPUT.write_text(result, encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
