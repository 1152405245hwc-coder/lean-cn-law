"""Read the practice research snapshot without changing legal review records."""
from collections import Counter
import json
from urllib.parse import urlsplit


REPORT = "reports/practice-review/verdicts-726/verdicts.jsonl"
LABELS = {
    "已被利用": ("exploited", "Successful use"),
    "利用失败": ("failed", "Unsuccessful use"),
    "已被封堵": ("closed", "Branch addressed"),
    "模型误报": ("false-positive", "Model false positive"),
    "风险仍存": ("risk", "Risk remains"),
    "证据不足": ("insufficient", "Insufficient evidence"),
}


def read_verdicts(root):
    records = {}
    seen = set()
    for line in (root / REPORT).read_text(encoding="utf-8").splitlines():
        row = json.loads(line)
        key = row["primary_id"]
        if key in records or row["id"] in seen or not row["id"].endswith(":" + key):
            raise ValueError(f"Duplicate or inconsistent practice ID {key}")
        seen.add(row["id"])
        if row["status"] not in LABELS or row["independent_review_required"] is not True:
            raise ValueError(f"Unexpected practice classification for {key}")
        for url in [row["record"], *row["public_sources"]]:
            parsed = urlsplit(url)
            if parsed.scheme != "https" or not parsed.hostname or parsed.username is not None:
                raise ValueError(f"Invalid evidence URL for {key}")
        slug, english = LABELS[row["status"]]
        records[key] = {field: row[field] for field in (
            "id", "status", "scope", "as_of", "claim_tested", "reason", "limits",
            "record", "public_sources", "evidence_group",
        )}
        records[key].update(slug=slug, english=english)
    return records


def matched_verdicts(ledger, records):
    """Expose a short lookup key only after checking the source-qualified ID."""
    matches = {}
    for item in ledger["items"]:
        row = records.get(item["primary_id"])
        if row and row["id"] == item["id"]:
            matches[item["primary_id"]] = row
    return matches


def summary(ledger, records, zh):
    counts = Counter(row["slug"] for row in matched_verdicts(ledger, records).values())
    total = len(ledger["items"])
    paired = sum(counts.values())
    title = "实务判定" if zh else "Practice assessments"
    note = ("仅针对所查情形。利用失败不推定主观意图，已被封堵仅指该分支已有处理路径。AI 辅助整理，仍需独立法学复核。"
            if zh else "Limited to the scenario tested. An unsuccessful outcome does not establish intent or lack of intent. "
            "A remedy may cover only one branch. AI-assisted findings need independent legal review.")
    links = [
        f'<a href="defects/index.html?practice={slug}"><strong>{counts[slug]}</strong>{label if zh else english}</a>'
        for label, (slug, english) in LABELS.items()
    ]
    if paired < total:
        links.append(f'<a href="defects/index.html?practice=missing"><strong>{total - paired}</strong>'
                     f'{"暂无记录" if zh else "No record"}</a>')
    return (f'      <section class="practice-overview"><h3>{title} · {paired} / {total}</h3>\n'
            '        <div class="practice-counts">' + "\n          ".join(links) + '</div>\n'
            f'        <p>{note}</p></section>')
