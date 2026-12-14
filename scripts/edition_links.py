#!/usr/bin/env python3
"""Reconcile judicial article links with bounded full-text backfills in the pinned law history."""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from datetime import date, timedelta
from hashlib import sha256
import json
from pathlib import Path
import re

from china_law_mirror import PINNED_COMMIT
import judicial_links as jl
from legislative_predictive_power import prefetch_blobs
from parsers import ARTICLE_LABEL_RE, article_parts, parse_article_label

OUT = jl.ROOT / "results/edition_links/alignments.jsonl"
REPORT = jl.ROOT / "reports/edition_links.md"


LAYOUT = "2b03041460d20bbafdfcc1c49c8e31916047fcc1"
MATCHED = ("same_number", "renumbered")


def legacy_windows(mirror):
    """Before the directory migration, use days of commencement between consecutive ordinary acts."""
    jl.git(mirror, "merge-base", "--is-ancestor", LAYOUT, PINNED_COMMIT)
    paths = json.loads(jl.git(mirror, "show", f"{LAYOUT}:data/paths.json"))["paths"]
    log = jl.git(mirror, "log", "--no-renames", "--name-only",
                 "--format=@@%H|%(trailers:key=In-force,valueonly,separator=)|"
                 "%(trailers:key=Kind,valueonly,separator=)", f"{LAYOUT}^")
    acts = defaultdict(dict)
    old_paths = {}
    for chunk in log.split("@@")[1:]:
        header, *files = chunk.splitlines()
        commit, day, kind = header.split("|")
        if not day or kind in ("correction", "layout", "editorial"):
            continue
        date.fromisoformat(day)
        for folder in {f.split("/")[0] for f in files if "/art-" in f}:
            path = paths.get(folder, "")
            if path.startswith("法律/"):
                acts[path].setdefault(day, commit)
                old_paths[commit, path] = folder
    result = defaultdict(list)
    for path, editions in acts.items():
        days = sorted(editions)
        for start, next_day in zip(days, days[1:]):
            end = (date.fromisoformat(next_day) - timedelta(days=1)).isoformat()
            result[path].append((start, end, editions[start]))
    return result, old_paths


def windows(mirror):
    """Only dated, bounded replacement texts, never an inferred date from a Git author."""
    if jl.git(mirror, "rev-parse", "--is-shallow-repository").strip() != "false":
        raise ValueError("full history is required")
    log = jl.git(mirror, "log", "--format=@@%H%n%s%n%(trailers:key=Corrects,valueonly)",
                 PINNED_COMMIT, "--", "法律")
    result, old_paths = legacy_windows(mirror)
    for chunk in log.split("@@")[1:]:
        commit, subject, tail = chunk.split("\n", 2)
        if "补入" not in subject:
            continue
        for path, start, stop in re.findall(r"^(法律/\S+) (\d{4}-\d\d-\d\d)\.\.(\d{4}-\d\d-\d\d)$",
                                             tail, re.M):
            if date.fromisoformat(start) > date.fromisoformat(stop):
                raise ValueError("reversed historical window")
            result[path].append((start, stop, commit))
    return result, old_paths


def resolve_window(versions, event):
    # Some backfills are refined by a second, narrower backfill.
    matches = [(a, b, c) for a, b, c in versions if a <= event <= b]
    narrow = [v for v in matches if all(w[0] <= v[0] and v[1] <= w[1] for w in matches)]
    return narrow[0] if len(narrow) == 1 else None


def body_fingerprint(text):
    heading, _, body = text.partition("\n")
    if not ARTICLE_LABEL_RE.fullmatch(heading.removeprefix("# ").strip()):
        return None
    compact = re.sub(r"\s+", "", body)
    if len(compact) < 8 or "（删去）" in compact:
        return None
    return sha256(compact.encode()).hexdigest()


def file_article(file):
    if not isinstance(file, str):
        return None
    legacy = re.fullmatch(r"art-(\d+)(?:-(\d+))?\.md", file)
    if legacy:
        return int(legacy[1]), int(legacy[2] or 0)
    if file.endswith(".md") and ARTICLE_LABEL_RE.fullmatch(file[:-3]):
        return article_parts(parse_article_label(file[:-3]))
    return None


def tree(mirror, commit, path):
    files = {}
    for entry in jl.git(mirror, "ls-tree", "-z", f"{commit}:{path}").split("\0")[:-1]:
        header, file = entry.split("\t")
        key = file_article(file)
        if key is None:
            continue
        if key in files or not header.startswith("100644 blob "):
            raise ValueError(f"invalid historical article: {commit}:{path}/{file}")
        files[key] = (file, header.split()[-1])
    if not files:
        raise ValueError(f"no articles: {commit}:{path}")
    return files


def compare(old, key, current):
    if not old:
        return "missing_text", None
    targets = [k for k, digest in current.items() if digest == old]
    if len(targets) > 1:
        return "ambiguous", None
    if not targets:
        return "text_changed", None
    return ("same_number" if targets[0] == key else "renumbered"), targets[0]


def align(mirror):
    versions, old_paths = windows(mirror)
    laws = {r["law_id"]: r for r in jl.laws()[1]}
    sources, hits = jl.read_rows(jl.SOURCES), jl.read_rows(jl.CITATIONS)
    grouped = defaultdict(list)
    for i, hit in enumerate(hits):
        source = sources[hit["source"]]
        if "article" not in hit or source["status"] != "mirror_active" or hit["kind"] != "explicit":
            continue
        law = laws[hit["target"]]
        if source["event_date"] >= law["effective_date"]:
            continue
        path = law["mirror_path"]
        edition = resolve_window(versions[path], source["event_date"])
        grouped[(law["law_id"], edition, hit["article"], hit["subarticle"])].append(i)

    trees = {}
    for ident, edition, _, _ in grouped:
        if edition:
            for commit in (edition[2], PINNED_COMMIT):
                if (ident, commit) not in trees:
                    path = laws[ident]["mirror_path"]
                    trees[ident, commit] = tree(mirror, commit, old_paths.get((commit, path), path))
    blobs = prefetch_blobs(mirror, [oid for t in trees.values() for _, oid in t.values()])
    fingerprints = {oid: body_fingerprint(text) for oid, text in blobs.items()}
    rows = []
    for (ident, edition, a, b), indices in grouped.items():
        row = {"law_id": ident, "original": [a, b], "citations": indices, "outcome": "no_window"}
        if edition:
            start, stop, commit = edition
            file, oid = trees[ident, commit].get((a, b), (None, None))
            digest = fingerprints.get(oid)
            current = trees[ident, PINNED_COMMIT]
            status, target = compare(digest, (a, b), {k: fingerprints[h] for k, (_, h) in current.items()})
            path = laws[ident]["mirror_path"]
            row.update(outcome=status, start=start, stop=stop, commit=commit,
                       old_path=old_paths.get((commit, path), path), old_file=file,
                       body_sha256=digest, current=list(target) if target else None,
                       new_file=current[target][0] if target else None)
        rows.append(row)
    return rows


def validate_alignment(row, law):
    """Check stored evidence relationships; only a mirror replay can verify the bodies."""
    outcome = row["outcome"]
    if outcome not in (*MATCHED, "no_window", "missing_text", "ambiguous", "text_changed"):
        raise ValueError("unknown alignment outcome")
    original, current = row["original"], row.get("current")
    for key in (original, current) if outcome in MATCHED else (original,):
        if (not isinstance(key, list) or len(key) != 2 or any(type(n) is not int for n in key)
                or key[0] <= 0 or key[1] < 0):
            raise ValueError("invalid alignment article")
    if outcome == "no_window":
        if any(row.get(k) is not None for k in
               ("start", "stop", "commit", "old_path", "old_file", "body_sha256", "current", "new_file")):
            raise ValueError("no_window citation has alignment evidence")
        return

    for key in ("start", "stop"):
        day = row.get(key)
        if not isinstance(day, str) or date.fromisoformat(day).isoformat() != day:
            raise ValueError("invalid historical window")
    if row["start"] > row["stop"]:
        raise ValueError("reversed historical window")
    commit, path = row.get("commit"), row.get("old_path")
    if not isinstance(commit, str) or not re.fullmatch(r"[0-9a-f]{40}", commit):
        raise ValueError("invalid historical commit")
    # Modern paths name the law; legacy single-folder mappings still need the mirror.
    if (not isinstance(path, str) or not path or path in (".", "..") or
            (path != law["mirror_path"] and not re.fullmatch(r"[^/\\]+", path))):
        raise ValueError("invalid historical law path")
    old_file, digest = row.get("old_file"), row.get("body_sha256")
    if old_file is not None and file_article(old_file) != tuple(original):
        raise ValueError("historical file/article mismatch")
    if outcome == "missing_text":
        if digest is not None:
            raise ValueError("missing text has a fingerprint")
    elif (old_file is None or not isinstance(digest, str) or
          not re.fullmatch(r"[0-9a-f]{64}", digest)):
        raise ValueError("missing or invalid historical text evidence")
    if outcome in MATCHED:
        if (file_article(row.get("new_file")) != tuple(current) or
                (original == current) != (outcome == "same_number")):
            raise ValueError("invalid match")
    elif current is not None or row.get("new_file") is not None:
        raise ValueError("unresolved citation has a target")


def citation_map(rows, hits, sources):
    laws = {r["law_id"]: r for r in jl.laws()[1]}
    eligible = {i for i, h in enumerate(hits) if h["kind"] == "explicit" and "article" in h
                and sources[h["source"]]["status"] == "mirror_active"
                and sources[h["source"]]["event_date"] < laws[h["target"]]["effective_date"]}
    result = {}
    for row in rows:
        if not row["citations"]:
            raise ValueError("empty citation group")
        if row["law_id"] not in laws:
            raise ValueError("citation drift")
        validate_alignment(row, laws[row["law_id"]])
        for i in row["citations"]:
            if type(i) is not int or i not in eligible or i in result:
                raise ValueError("unexpected citation")
            hit = hits[i]
            if row["original"] != [hit["article"], hit["subarticle"]] or row["law_id"] != hit["target"]:
                raise ValueError("citation drift")
            if row["outcome"] != "no_window":
                when = sources[hit["source"]]["event_date"]
                if not row["start"] <= when <= row["stop"]:
                    raise ValueError("outside historical window")
            result[i] = row
    if set(result) != eligible:
        raise ValueError("incomplete cross-edition audit")
    return result


def references_for(title: str) -> list[dict]:
    """Attach a parallel text match, leaving the printed number and source untouched."""
    law = jl.laws()[0].get(title)
    if not law:
        return []
    sources, hits = jl.read_rows(jl.SOURCES), jl.read_rows(jl.CITATIONS)
    mapping = citation_map(jl.read_rows(OUT), hits, sources)
    refs = []
    for i, hit in enumerate(hits):
        source = sources[hit["source"]]
        if hit["target"] != law or not source["tip"]:
            continue
        row = mapping.get(i, {})
        target = None
        if row.get("outcome") in MATCHED:
            current = row["current"]
            target = str(current[0]) + (f"-{current[1]}" if current[1] else "")
        refs.append({**jl.expand(hit, source), "edition_status": row.get("outcome", "not_compared"),
                     "aligned_article": target})
    return refs


def candidate_changes(mapping, candidates):
    out = []
    for candidate in candidates:
        articles = set(jl.candidate_articles(candidate))
        for i, row in mapping.items():
            if row["outcome"] != "renumbered" or row["law_id"] != candidate["law_id"]:
                continue
            was, now = tuple(row["original"]) in articles, tuple(row["current"]) in articles
            if was or now:
                out.append((candidate["id"], i, was, now))
    return out


def report(rows):
    sources, hits = jl.read_rows(jl.SOURCES), jl.read_rows(jl.CITATIONS)
    mapping = citation_map(rows, hits, sources)
    delta = candidate_changes(mapping, jl.read_rows(jl.LINKS))
    counts = Counter(r["outcome"] for r in mapping.values())
    lines = ["# 司法解释所引主法的跨版本条号核对", "",
             "主法修订并重排条文序号后，早期司法解释中保留的旧条号往往不再指向同一条文。"
             f"本表针对固定镜像中标为现行有效、且事件日期早于主法版本标签的 {len(mapping):,} 处明引，"
             "按解释日期回查主法历史正文，并在忽略条号标题与正文空白后与现行主法逐条比对。"
             "只有在新版中找到唯一完全相同的正文时才给出定位建议；历史窗口缺失、正文发生改动或存在多重匹配的情况均留待人工复核。",
             "", "|对齐判定|引文数|", "|---|---:|"]
    for k, name in [("same_number", "同号同文"), ("renumbered", "异号同文"),
                    ("no_window", "历史窗口缺失或交叠不明"), ("missing_text", "原条缺失或过短"),
                    ("text_changed", "没有完全相同的正文"), ("ambiguous", "同文多处")]:
        lines.append(f"|{name}|{counts[k]:,}|")
    lines += ["", "## 与全国候选交叉后的定位变化", "",
              "同一部司法解释可能在多处引用同一条文。下表完整保留原始引文链接，便于复核者核对时际适用、转引目的与具体款项；"
              "“移出”“移入”“保留”仅反映同条号匹配位置的变化，不改变任何候选的法学定性。",
              "", "|候选|所引原条|同文新条|定位变化|引文来源|", "|---|---|---|---|---|"]
    for ident, i, was, now in delta:
        row, hit = mapping[i], hits[i]
        ev = jl.expand(hit, sources[hit["source"]])
        fmt = lambda key: str(key[0]) + (f"之{key[1]}" if key[1] else "")
        label = "保留" if was and now else "移出" if was else "移入"
        lines.append(f"|{ident}|{fmt(row['original'])}|{fmt(row['current'])}|{label}|"
                     f"[{ev['source_title']} {hit['file'][:-3]}]({ev['url']})|")
    lines += ["", "[机器明细](../results/edition_links/alignments.jsonl) · "
              "[跨版本定位说明](../docs/edition-links.md)", ""]
    return "\n".join(lines)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--mirror", type=Path)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--write", action="store_true")
    args = p.parse_args()
    if args.write and not args.mirror:
        p.error("--write requires --mirror")
    rows = align(args.mirror) if args.mirror else jl.read_rows(OUT)
    for path, text in [(OUT, jl.jsonl(rows)), (REPORT, report(rows))]:
        if args.write:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(text.encode())
        elif path.read_bytes() != text.encode():
            raise ValueError(f"edition alignment drift: {path}")
    print(f"{len(rows)} edition/article groups")


if __name__ == "__main__":
    main()
