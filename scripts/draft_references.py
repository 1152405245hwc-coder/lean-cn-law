#!/usr/bin/env python3
"""Reverse explicit citations from the frozen 300 laws and in-force administrative regulations."""

from __future__ import annotations

import argparse
from hashlib import sha256
from collections import Counter
import json
from pathlib import Path
import re
from urllib.parse import quote

from china_law_mirror import PINNED_COMMIT, strip_prc_prefix, verify_pinned_mirror
from legal_numeric_parse import parse_cn_number
from parsers import ARTICLE_LABEL_RE, NUMERAL, china_law_article_paths

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "results/draft_references.jsonl"
SUMMARY = ROOT / "results/draft_references_summary.json"
HEADING_ONLY = {"法律/海上交通安全法/第113条.md": "# 第一百一十三条"}
CLAUSE = re.compile(rf"(?:第{NUMERAL}[款项]|第[（(]{NUMERAL}[）)]项)*\s*(、|和|及|以及|或者|至|到|－|—|-)\s*")
BOOK = re.compile(r"《([^《》\n]+)》")
LOCATOR = re.compile(rf"(?:的)?\s*(?:第{NUMERAL}[编章节]\s*)*")


def title_key(title: str) -> str:
    return strip_prc_prefix(title.strip().removeprefix("《").removesuffix("》"))


def article_id(label: str) -> str:
    match = ARTICLE_LABEL_RE.fullmatch(label)
    if not match:
        raise ValueError(f"unrecognized article number {label}")
    parts = [parse_cn_number(s) for s in match.groups() if s]
    if any(v is None or v <= 0 or v.denominator != 1 for v in parts):
        raise ValueError(f"invalid article number {label}")
    return "-".join(map(str, parts))


def identity(key: str) -> tuple[int, ...]:
    return tuple(map(int, key.split("-")))


def locators(text: str, start: int, available: list[str] | None = None):
    pos = LOCATOR.match(text, start).end()
    m = ARTICLE_LABEL_RE.match(text, pos)
    if m is None:
        yield None, "title"
        return
    last = article_id(m[0])
    yield last, "article"
    while sep := CLAUSE.match(text, m.end()):
        m = ARTICLE_LABEL_RE.match(text, sep.end())
        if not m:
            break
        current = article_id(m[0])
        if sep[1] in ("至", "到", "－", "—", "-"):
            if available and last in available and current in available and identity(last) < identity(current):
                for key in available[available.index(last) + 1:available.index(current)]:
                    yield key, "range"
            else:
                yield None, "unresolved_range"
        yield current, "article"
        last = current


def mentions(text: str, bare: re.Pattern):
    spans = []
    for m in BOOK.finditer(text):
        spans.append(m.span())
        yield title_key(m[1]), m.end()
    for m in bare.finditer(text):
        if not any(a <= m.start() < b for a, b in spans):
            yield title_key(m[0]), m.end()


def documents():
    laws = json.loads((ROOT / "reports/national_300_skeleton_index.json").read_bytes())
    regs = json.loads((ROOT / "corpus/catalog/admin_regulations_lock.json").read_bytes())
    if laws["pinned_mirror_commit"] != PINNED_COMMIT or regs["mirror"]["commit"] != PINNED_COMMIT:
        raise ValueError("mixed mirror commits")
    for law in laws["statutes"]:
        yield "law", law["title_zh"], law["mirror_path"], law["article_count"]
    for reg in regs["instruments"]:
        if reg["status"] == "in_force":
            yield "regulation", reg["title"], reg["path"], reg["article_count"]


def checked_documents():
    docs = list(documents())
    counts = Counter(d[0] for d in docs)
    if counts != {"law": 300, "regulation": 584} or len({title_key(t) for _, t, _, _ in docs}) != len(docs):
        raise ValueError("unexpected source coverage or duplicate normalized name")
    return docs


def build(mirror: Path) -> list[dict]:
    verify_pinned_mirror(mirror, scopes=("宪法", "法律", "决定", "行政法规"))
    docs = checked_documents()
    inventory = {}
    numbers = {}
    for _, title, rel, expected in docs:
        path = mirror / rel
        files = china_law_article_paths(path) if path.is_dir() else []
        if files:
            labels = [article_id(f.stem) for f in files]
            if len(labels) != expected or len(set(labels)) != len(labels):
                raise ValueError(f"file count or identity mismatch: {rel}")
            numbers[title_key(title)] = sorted(labels, key=identity)
        else:
            if expected > 1:
                raise ValueError(f"missing numbered text: {rel}")
            files = [path if path.is_file() else path / "全文.md"]
            numbers[title_key(title)] = []
        inventory[rel] = files
    titles = set(numbers)
    # Require an explicit article number for names written without brackets.
    bare = re.compile(r"(?:中华人民共和国)?(?:"
                      + "|".join(map(re.escape, sorted(titles, key=lambda t: (-len(t), t))))
                      + rf")(?=第{NUMERAL}条)")
    records = []
    missing = set()
    for kind, title, rel, _ in docs:
        for file in inventory[rel]:
            raw = file.read_text(encoding="utf-8")
            name = file.relative_to(mirror).as_posix()
            if not raw.strip() or (ARTICLE_LABEL_RE.fullmatch(file.stem) and not raw.partition("\n")[2].strip()):
                if raw.strip() != HEADING_ONLY.get(name):
                    raise ValueError(f"empty file: {file}")
                missing.add(name)
                continue
            article = article_id(file.stem) if ARTICLE_LABEL_RE.fullmatch(file.stem) else None
            _, marker, body = raw.partition("<!-- INFO END -->")
            if not marker:
                body = raw
            for line_no, line in enumerate(body.splitlines(), 1 + raw.count("\n") - body.count("\n")):
                if not line or line.startswith("#") or ("《" not in line and "条" not in line):
                    continue
                if not ARTICLE_LABEL_RE.fullmatch(file.stem) and (label := ARTICLE_LABEL_RE.match(line)):
                    article = article_id(label[0])
                for target, end in mentions(line, bare):
                    if not target or target == title_key(title):
                        continue
                    for number, basis in locators(line, end, numbers.get(target)):
                        records.append(dict(
                            target_title=target, target_article=number, basis=basis,
                            target_in_catalog=target in titles,
                            source_title=title, source_type=kind, source_article=article or "正文",
                            source_path=name, line=line_no, offset=end,
                            excerpt=line[max(0, end-len(target)-18):end+50],
                        ))
    if missing != set(HEADING_ONLY):
        raise ValueError("unexpected change to heading-only source files")
    return sorted(records, key=lambda r: (r["target_title"], r["source_path"], r["line"], r["offset"]))


def serialize(rows: list[dict]) -> tuple[bytes, bytes]:
    """Validate the links offline. Only a mirror rebuild can detect omissions in the source scan."""
    docs = checked_documents()
    sources = {t: (kind, rel) for kind, t, rel, _ in docs}
    titles = {title_key(t) for t in sources}
    for row in rows:
        kind, rel = sources[row["source_title"]]
        if (row["source_type"] != kind or
                not (row["source_path"] == rel or row["source_path"].startswith(rel + "/")) or
                row["target_in_catalog"] is not (row["target_title"] in titles) or
                row["line"] < 1 or row["offset"] < 1):
            raise ValueError("invalid reference source or target scope")
        if row["basis"] in ("title", "unresolved_range"):
            if row["target_article"] is not None:
                raise ValueError("unexpected title-level article number")
        elif row["basis"] not in ("article", "range") or not re.fullmatch(
                r"[1-9][0-9]*(?:-[1-9][0-9]*)?", row["target_article"] or ""):
            raise ValueError("invalid article target")
    payload = "".join(json.dumps(r, ensure_ascii=False, separators=(",", ":")) + "\n" for r in rows).encode()
    summary = {"snapshot": PINNED_COMMIT, "source_catalog": dict(Counter(d[0] for d in docs)),
               "heading_only": sorted(HEADING_ONLY), "sources_with_hits": len({r["source_title"] for r in rows}),
               "outside_catalog": sum(not r["target_in_catalog"] for r in rows),
               "total": len(rows), "by_basis": dict(Counter(r["basis"] for r in rows)),
               "by_source": dict(Counter(r["source_type"] for r in rows)),
               "sha256": sha256(payload).hexdigest()}
    return payload, (json.dumps(summary, ensure_ascii=False, indent=2) + "\n").encode()


def incoming(target_title: str) -> list[dict]:
    target = title_key(target_title)
    if not target:
        raise ValueError("empty target")
    out = []
    with OUT.open(encoding="utf-8") as src:
        for line in src:
            r = json.loads(line)
            if r["target_title"] == target:
                path = quote(r["source_path"])
                r["source_url"] = f"https://github.com/lexifina/china-law/blob/{PINNED_COMMIT}/{path}#L{r['line']}"
                out.append(r)
    return out


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--mirror", type=Path)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check", action="store_true")
    args = p.parse_args()
    if args.write and not args.mirror:
        p.error("--write requires --mirror")
    rows = build(args.mirror) if args.mirror else [json.loads(l) for l in OUT.read_bytes().splitlines()]
    payload, summary = serialize(rows)
    if args.write:
        OUT.write_bytes(payload)
        SUMMARY.write_bytes(summary)
    elif OUT.read_bytes() != payload or SUMMARY.read_bytes() != summary:
        raise ValueError("reverse index drift")
    print(len(rows), Counter(r["basis"] for r in rows), Counter(r["source_type"] for r in rows))


if __name__ == "__main__":
    main()
