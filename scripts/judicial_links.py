#!/usr/bin/env python3
"""Index the two courts' mirror citations and replay links to the national candidate set."""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from datetime import date
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
from urllib.parse import quote

from china_law_mirror import PINNED_COMMIT, parse_commit_trailers
from legislative_predictive_power import prefetch_blobs
from national_batch_audit import REPEALED_STATUTES
from parsers import ARTICLE_LABEL, NUMERAL, parse_article_identity

ROOT = Path(__file__).resolve().parents[1]
SKELETON = ROOT / "reports/national_300_skeleton_index.json"
CANDIDATES = ROOT / "reports/national_300_semantic_audit/survived_candidates.jsonl"
OUT = ROOT / "results/judicial_links"
REPORT = ROOT / "reports/judicial_links.md"
SOURCES = OUT / "sources.jsonl"
CITATIONS = OUT / "citations.jsonl"
LINKS = OUT / "candidates.jsonl"
AS_OF = "2026-12-12"
REPO = "https://github.com/lexifina/china-law"
COURTS = {"最高人民法院": 681, "最高人民检察院": 46}
SEC = re.compile(r'^def s_\w+ : Sec := ⟨"(cn_\d+_\d+)#art(\d+)(?:_(\d+))?"', re.M)
ARTICLE = re.compile(rf"{ARTICLE_LABEL}(?:第{NUMERAL}款)?(?:第[（(]?{NUMERAL}[）)]?项)?")
JOIN = re.compile(r"\s*(、|和|及|以及|或|或者|至|到|－|—|-)\s*(?=第)")
BARE_LEFT = re.compile(
    r"(?:依照|根据|依据|适用|按照|参照|违反|符合|实施|构成|达到|影响|认定|承担|履行|遵守|"
    r"具备|审理|受理|审查|超过|修订|修正前|修正后|修改前|修改后|犯|见|有|依|按|对|与|在|"
    r"了|除|不受|计入|包括|行使|援引|或者|或|支付|是指|提供|收到|界定|从事|"
    r"赔偿|告知|处分|结合|就|无|执行|提交|提起|将|产生|保存|藏匿|制造|虚开|未尽|指定|拨付|主张|未满|落入|确定|因|"
    r"由|以|及|和|为|是|于|用|照|的|据|但|[^\w《〈])$")
VERSION_HINT = re.compile(r"(?:修订|修正前|修正后|修改前|修改后|原|旧|新)$")
OFFENCE_TABLE = re.compile(
    r"司法解释/最高人民法院/最高人民法院、最高人民检察院关于执行《中华人民共和国刑法》确定罪名的补充规定"
    r"(?:（[二三四五六七]）)?")
OLD = {name: key for key, row in REPEALED_STATUTES.items() for name in (key, row["full"])}


def jsonl(rows):
    return "".join(json.dumps(row, ensure_ascii=False, separators=(",", ":")) + "\n" for row in rows)


def read_rows(path):
    return [json.loads(s) for s in path.read_text(encoding="utf-8").splitlines()]


def laws():
    data = json.loads(SKELETON.read_bytes())
    if data["pinned_mirror_commit"] != PINNED_COMMIT or len(data["statutes"]) != 300:
        raise ValueError("unexpected national snapshot")
    aliases = {}
    for law in data["statutes"]:
        key = law["law_id"]
        for name in (law["short_title"], law["title_zh"], key):
            if aliases.setdefault(name, key) != key:
                raise ValueError(f"ambiguous statute {name}")
    return aliases, data["statutes"]


def article_sets(statutes):
    """Read printed identities, including inserted articles, from the committed national skeleton."""
    numbers = defaultdict(set)
    for path in (ROOT / "CnLawNational/S").rglob("*.lean"):
        for key, a, b in SEC.findall(path.read_text(encoding="utf-8")):
            article = (int(a), int(b or 0))
            if article in numbers[key]:
                raise ValueError(f"duplicate article {key} {article}")
            numbers[key].add(article)
    expected = {s["law_id"]: s["article_count"] for s in statutes if not s["is_unnumbered_body"]}
    if {k: len(v) for k, v in numbers.items()} != expected:
        raise ValueError("national article inventory mismatch")
    return numbers


def git(mirror, *args, stdin=None):
    return subprocess.run(["git", "-C", str(mirror), "-c", "core.quotepath=false", *args],
                          input=stdin, capture_output=True, check=True).stdout.decode("utf-8")


def snapshots(mirror):
    """Read immutable trees, including every distinct historical path/tree pair.

    A change can delete an old folder and create a new one. Test each post-change
    tree, never attributing a deletion to the successor's title. Corrections can
    restore a previous tree and carry no independent status.
    """
    if git(mirror, "rev-parse", "--is-shallow-repository").strip() != "false":
        raise ValueError("full judicial history required")
    listing = git(mirror, "ls-tree", "-z", PINNED_COMMIT, "--", *(f"司法解释/{c}/" for c in COURTS))
    tips = {}
    for entry in listing.split("\0")[:-1]:
        head, path = entry.split("\t")
        if not head.startswith("040000 tree "):
            raise ValueError(f"unexpected path {path}")
        tips[path] = head.split()[-1]
    if Counter(p.split("/")[1] for p in tips) != COURTS:
        raise ValueError("judicial directory coverage mismatch")
    history = git(mirror, "log", "--no-renames", "--format=@@commit@@%H%n%B%n@@files@@",
                  "--name-only", PINNED_COMMIT, "--", "司法解释")
    events = []
    for chunk in history.split("@@commit@@")[1:]:
        header, files = chunk.split("@@files@@")
        sha, text = header.split("\n", 1)
        meta = parse_commit_trailers(text)
        for path in sorted({s.rpartition("/")[0] for s in files.strip().splitlines()}):
            events.append((sha, path, meta))
    queries = "".join(f"{sha}:{path}\n" for sha, path, _ in events)
    answers = git(mirror, "cat-file", "--batch-check", stdin=queries.encode()).splitlines()
    snapshots = {}
    latest = {}
    for (sha, path, meta), answer in zip(events, answers, strict=True):
        if answer.endswith(" missing"):
            continue  # Renamed or removed directory.
        oid, kind, size = answer.split()
        if kind != "tree":
            raise ValueError(f"unexpected object {answer}")
        if meta["kind"] != "correction":
            latest.setdefault(path, meta)
        snapshots.setdefault((path, oid), (sha, meta))
    if any((path, oid) not in snapshots for path, oid in tips.items()):
        raise ValueError("incomplete judicial history")
    for (path, oid), (sha, meta) in sorted(snapshots.items()):
        tip = tips.get(path) == oid
        original = latest[path] if tip else meta
        if tip and original["kind"] == "repeal":
            status = "repeal_notice"
        elif not tip:
            status = "historical"
        elif meta["in_force"] != original["in_force"]:
            status = "undetermined"
        else:
            status = {"有效": "mirror_active", "已废止": "mirror_repealed",
                      "已修改": "mirror_amended"}.get(original["status"], "undetermined")
        if tip and meta["in_force"] > AS_OF:
            status = "future"
        yield {"path": path, "tree": oid, "tip": tip, "event": sha, "status": status,
               "event_kind": meta["kind"], "event_date": meta["in_force"],
               "label": original["status"], "label_date": original["in_force"],
               "provenance": original["source"]}


def extract_sources(mirror):
    sources = list(snapshots(mirror))
    files = []
    for source in sources:
        paths = {}
        for entry in git(mirror, "ls-tree", "-rz", source["tree"]).split("\0")[:-1]:
            header, name = entry.split("\t")
            if not header.startswith("100644 blob "):
                raise ValueError(f"unexpected object {name}")
            if name not in {"README.md", "目录.md"}:
                if not name.endswith(".md"):
                    raise ValueError(f"unrecognized body file {name}")
                paths[name] = header.split()[-1]
        if (not paths) != (source["status"] == "repeal_notice"):
            raise ValueError(f"body/notice mismatch {source['path']}")
        source["files"] = len(paths)
        files.append(paths)
    blobs = prefetch_blobs(mirror, [oid for paths in files for oid in paths.values()])
    for source, paths in zip(sources, files, strict=True):
        for name, oid in paths.items():
            text = blobs[oid]
            if not any(s.strip() and not s.startswith("#") for s in text.splitlines()):
                raise ValueError(f"missing body {source['path']}/{name}")
    return sources, files, blobs


def key(article):
    a = parse_article_identity(re.match(ARTICLE_LABEL, article)[0])
    return a.base, a.suffix


def targets(text, available):
    """Expand explicit series in print order. Skip ambiguous ranges and preserve endpoints."""
    m = ARTICLE.match(text)
    if not m:
        return [], 0
    prev, stop = key(m[0]), m.end()
    result = [(prev, "explicit")]
    while join := JOIN.match(text, stop):
        m = ARTICLE.match(text, join.end())
        if not m:
            break
        current = key(m[0])
        if join[1] in {"至", "到", "－", "—", "-"}:
            if prev in available and current in available and prev < current and not (
                    "款" in text[:stop] or "项" in text[:stop] or "款" in m[0] or "项" in m[0]):
                result.extend((a, "range") for a in sorted(available) if prev < a < current)
            else:
                result[-1] = (prev, "unresolved_range")
                result.append((current, "unresolved_range"))
                prev, stop = current, m.end()
                continue
        result.append((current, "explicit"))
        prev, stop = current, m.end()
    return result, stop


class CitationIndex:
    def __init__(self, aliases, numbers):
        self.aliases = aliases
        self.numbers = numbers
        plain = {k for k in aliases.keys() | OLD.keys() if "《" not in k and not k.startswith("cn_")}
        alternatives = "|".join(map(re.escape, sorted(plain, key=lambda x: (-len(x), x))))
        self.names = re.compile(rf"《([^《》\n]+)》|({alternatives})(?=\s*第)")

    def find(self, line):
        for m in self.names.finditer(line):
            name = m[1] or m[2]
            if name not in self.aliases and name not in OLD:
                continue
            prefix = line[:m.start()]
            if m[2] and prefix and not BARE_LEFT.search(prefix) and not VERSION_HINT.search(prefix):
                continue
            target = self.aliases.get(name)
            if not target:
                yield {"target": OLD[name], "kind": "retired_title", "quote": m[0]}
                continue
            available = self.numbers.get(target, set())
            offset = re.compile(r"\s*").match(line, m.end()).end()
            group, length = targets(line[offset:], available)
            if not group and m[1]:
                yield {"target": target, "kind": "named_only", "quote": m[0]}
            mark = VERSION_HINT.search(prefix)
            start = mark.start() if mark else m.start()
            for (a, b), how in group:
                if mark and how == "explicit":
                    how = "version_marked"
                yield {"target": target, "kind": how, "quote": line[start:offset + length],
                       "article": a, "subarticle": b, "target_exists": (a, b) in available}

    def table_entries(self, line):
        """Read the Criminal Law column only. Parentheses can cite a separate amendment."""
        text = line.removeprefix("# ")
        group, stop = targets(text, set())
        if not group or text[stop:stop + 1] not in ("", "（", "、"):
            return
        law = self.aliases["刑法"]
        for (a, b), _ in group:
            yield {"target": law, "kind": "offence_table", "quote": text[:stop],
                   "article": a, "subarticle": b, "target_exists": (a, b) in self.numbers[law]}

    def scan(self, files, blobs, sources=None):
        found = []
        tables = []
        for i, paths in enumerate(files):
            table = (sources is not None and OFFENCE_TABLE.fullmatch(sources[i]["path"])
                     and "序言.md" in paths and
                     "刑法条文罪名" in "".join(blobs[paths["序言.md"]].split()))
            for file, oid in sorted(paths.items()):
                for n, line in enumerate(blobs[oid].splitlines(), 1):
                    if "第" not in line and "《" not in line:
                        continue
                    if table and line.startswith(("第", "# 第")):
                        for hit in self.table_entries(line):
                            tables.append({"source": i, "file": file, "line": n, **hit})
                    if line.startswith("#"):
                        continue
                    seen = set()
                    for hit in self.find(line):
                        marker = tuple(hit.values())
                        if marker not in seen:
                            found.append({"source": i, "file": file, "line": n, **hit})
                            seen.add(marker)
        return found + tables


def candidate_articles(row):
    """Resolve both raw sweep candidates and compressed rows without losing an insertion."""
    bases = sorted(set(row["articles"]))
    if not bases or any(type(a) is not int or a <= 0 for a in bases):
        raise ValueError("invalid candidate location")
    if row.get("id") == "7787f7ed5987":
        if bases != [37]:
            raise ValueError("changed Article 37-1 anchor")
        if "article_keys" in row:
            if row["law_id"] != "cn_08_001" or row["article_keys"] != [[37, 1]]:
                raise ValueError("incorrect Article 37-1 identity")
        elif (row["short_title"] != "刑法" or not row["headline"].startswith("第37条之一")
              or "禁止其自刑罚执行完毕之日或者假释之日起从事相关职业" not in row["quote"]):
            raise ValueError("changed Article 37-1 evidence")
        return [(37, 1)]
    if re.search(rf"第{NUMERAL}条之{NUMERAL}", row.get("headline", "")):
        raise ValueError("unreviewed candidate article insertion")
    return [(a, 0) for a in bases]


def refs_to_candidates(aliases, sources, citations):
    """Do not conflate an article link with a related law title or an adjudication."""
    dates = {s["law_id"]: s["effective_date"] for s in laws()[1]}
    by_article = defaultdict(list)
    for i, hit in enumerate(citations):
        if "article" in hit and hit["target_exists"]:
            by_article[(hit["target"], hit["article"], hit["subarticle"])].append(i)
    rows = []
    for candidate in read_rows(CANDIDATES):
        law = aliases[candidate["short_title"]]
        if aliases[candidate["title"]] != law:
            raise ValueError("candidate law mismatch")
        identities = candidate_articles(candidate)
        mismatch = candidate["effective"] != dates[law]
        matches, review = [], []
        for a, suffix in identities:
            for i in by_article.get((law, a, suffix), []):
                hit = citations[i]
                source = sources[hit["source"]]
                if (source["status"] == "mirror_active" and hit["kind"] == "explicit" and
                        not mismatch and source["event_date"] >= dates[law]):
                    matches.append(i)
                else:
                    review.append(i)
        rows.append({"id": candidate["id"], "law_id": law,
                     "articles": [a for a, _ in identities], "article_keys": [list(p) for p in identities],
                     "candidate_edition": candidate["effective"], "edition_mismatch": mismatch,
                     "law_edition": dates[law],
                     "direct": matches, "other": review,
                     "queue": "direct" if matches else "other" if review else "no_article_link"})
    if len(rows) != 393 or len({r["id"] for r in rows}) != 393:
        raise ValueError("candidate coverage mismatch")
    return rows


def expand(hit, source):
    path = source["path"] + "/" + hit["file"]
    commit = PINNED_COMMIT if source["tip"] else source["event"]
    return {"law_id": hit["target"], "article": hit.get("article"), "subarticle": hit.get("subarticle"),
            "source_title": source["path"].split("/")[-1], "source_path": path,
            "source_line": hit["line"], "quote": hit["quote"], "status": source["status"],
            "target_exists": hit.get("target_exists"), "kind": hit["kind"], "commit": commit,
            "event_date": source["event_date"],
            "url": f"{REPO}/blob/{commit}/{quote(path)}#L{hit['line']}"}


def references_for(title: str) -> list[dict]:
    """Direct and range-derived links in the pinned tree. The status is a mirror label only."""
    law = laws()[0].get(title)
    if not law:
        return []
    sources = read_rows(SOURCES)
    return [expand(hit, sources[hit["source"]]) for hit in read_rows(CITATIONS)
            if hit["target"] == law and "article" in hit and sources[hit["source"]]["tip"]]


def candidate_evidence(candidate_id, rows, sources, citations):
    row = next((r for r in rows if r["id"] == candidate_id), None)
    if row is None:
        raise ValueError("unknown national candidate ID")
    return {**row, **{k: [expand(citations[i], sources[citations[i]["source"]]) for i in row[k]]
                       for k in ("direct", "other")}}


def validate(sources, citations, index):
    """Re-parse retained quotes offline. A full Git rebuild is needed to find omissions."""
    tips = [s["path"] for s in sources if s["tip"]]
    if (len(set(tips)) != len(tips) or Counter(p.split("/")[1] for p in tips) != COURTS or
            len(sources) != len({(s["path"], s["tree"]) for s in sources})):
        raise ValueError("missing or duplicate judicial source")
    for s in sources:
        when = date.fromisoformat(s["event_date"])
        if not all(re.fullmatch(r"[0-9a-f]{40}", s[k]) for k in ("tree", "event")):
            raise ValueError("invalid source hash")
        if (type(s["tip"]) is not bool or type(s["files"]) is not int or s["files"] < 0 or
                s["tip"] == (s["status"] == "historical") or
                (s["status"] == "repeal_notice") != (s["files"] == 0) or
                (s["status"] == "mirror_active" and (
                    s["label"] != "有效" or s["label_date"] != s["event_date"] or
                    when.isoformat() > AS_OF))):
            raise ValueError("inconsistent source status")
    seen = set()
    for row in citations:
        i = row["source"]
        if (type(i) is not int or not 0 <= i < len(sources) or not sources[i]["files"] or
                type(row["line"]) is not int or row["line"] < 1 or
                not re.fullmatch(r"[^/\\]+\.md", row["file"])):
            raise ValueError("invalid citation anchor")
        hit = {k: v for k, v in row.items() if k not in {"source", "file", "line"}}
        if "article" in hit and (type(hit["article"]) is not int or type(hit["subarticle"]) is not int
                                 or type(hit["target_exists"]) is not bool):
            raise ValueError("invalid citation target")
        if row["kind"] == "retired_title":
            if OLD.get(row["quote"].strip("《》")) != row["target"]:
                raise ValueError("unregistered retired title")
        elif row["kind"] == "offence_table":
            if (not OFFENCE_TABLE.fullmatch(sources[i]["path"]) or
                    hit not in index.table_entries(row["quote"])):
                raise ValueError("invalid Criminal Law table anchor")
        elif hit not in index.find(row["quote"]):
            raise ValueError(f"citation does not replay: {row}")
        identity = tuple(sorted(row.items()))
        if identity in seen:
            raise ValueError("duplicate citation")
        seen.add(identity)


def counts(sources, citations, rows):
    status = dict(sorted(Counter(s["status"] for s in sources).items()))
    tips = [s for s in sources if s["tip"]]
    anchored = [h for h in citations if "article" in h]
    return {
        "mirror": PINNED_COMMIT, "as_of": AS_OF,
        "skeleton_sha256": sha256(SKELETON.read_bytes()).hexdigest(),
        "candidate_sha256": sha256(CANDIDATES.read_bytes()).hexdigest(),
        "directories": len(tips), "status": status,
        "snapshot_files": sum(s["files"] for s in tips),
        "past_files": sum(s["files"] for s in sources if not s["tip"]),
        "by_kind": dict(sorted(Counter(h["kind"] for h in citations).items())),
        "snapshot_article_links": sum(sources[h["source"]]["tip"] for h in anchored),
        "past_article_links": sum(not sources[h["source"]]["tip"] for h in anchored),
        "missing_targets": sum(not h["target_exists"] for h in anchored),
        "retired_title_in_active": sum(h["kind"] == "retired_title" and
                                       sources[h["source"]]["status"] == "mirror_active"
                                       for h in citations),
        "candidate_queue": dict(sorted(Counter(r["queue"] for r in rows).items())),
        "edition_mismatch": [r["id"] for r in rows if r["edition_mismatch"]],
    }


def render_report(stats, rows, sources, citations):
    q, s = stats["candidate_queue"], stats["status"]
    lines = [
        "# 两高司法解释与全国法律候选的条号对照", "",
        "法学复核全国性法律疑似漏洞时，首要步骤是查明最高人民法院、最高人民检察院是否已有配套司法解释。"
        "本报告自动抽取两高司法解释对全国性法律的条号明引，并与 393 项全国语义扫雷留存候选逐一对接，为人工复核提供优先阅读路标。", "",
        f"本次扫描基于固定镜像 [`{PINNED_COMMIT[:12]}`]({REPO}/tree/{PINNED_COMMIT}/司法解释) 的 "
        f"{stats['directories']} 个目录（最高法 681 个、最高检 46 个，含 {s['repeal_notice']} 个仅存废止公告的目录），"
        f"并额外纳入 {s['historical']} 个与固定树不同的历史目录版本。"
        "上游 [859 条归档记录](" + REPO + "/blob/" + PINNED_COMMIT + "/COVERAGE.md) 按数据库条目计数，"
        "与按路径和 Git 树去重的版本统计不可直接换算。", "",
        f"固定树共读取 {stats['snapshot_files']:,} 个正文、序言与附件文件，抽取 {stats['snapshot_article_links']:,} 处条号关联；"
        f"历史目录版本另读 {stats['past_files']:,} 个文件，抽取 {stats['past_article_links']:,} 处关联。"
        f"其中共 {stats['missing_targets']} 个目标在当前全国骨架中找不到对应条号；"
        f"镜像标为现行有效的文本中有 {stats['retired_title_in_active']} 处提及已废止规范，复核时请先查过渡条款与时际适用。", "",
        "|393 项候选的复核优先级|项数|", "|---|---:|",
        f"|优先核对（`direct`）：同条明引、镜像标有效且解释日期不早于主法版本标签|{q['direct']}|",
        f"|次级线索（`other`）：仅有旧版、日期待核、区间展开或其他待核实关联|{q['other']}|",
        f"|暂未命中（`no_article_link`）：未发现可唯一定位的同条关联|{q['no_article_link']}|", "",
        "说明：即使进入优先组，也须逐项核查修法后的具体款项、主体、例外与解释权限；未命中同条关联可能源于默示转引、条号变动或解析局限，"
        "所有 393 项候选均保留开放复核状态。"
        "[检索与方法说明](../docs/judicial-links.md) · [24 项逐项初读](../docs/judicial-triage.md) · "
        "[逐项数据](../results/judicial_links/candidates.jsonl) · [统计与摘要](../results/judicial_links/summary.json)", "",
        "## 版本标签另需核对", "",
        "以下候选记录的法规版本日期与当前全国法律骨架标签不一致，仍保留在 393 项中，暂不进入优先组：", "",
        *(f"- `{r['id']}`：候选日期 `{r['candidate_edition']}`，骨架日期 `{r['law_edition']}`"
          for r in rows if r["edition_mismatch"]), "",
        "## 有条号关联的候选清单（38 项）", "",
        f"《确定罪名的补充规定》表格另恢复 {stats['by_kind']['offence_table']} 处刑法条号，单标为 `offence_table` 且仅入次级线索组。"
        "下表每行展示一条代表性来源，运行 `python scripts/judicial_links.py --candidate <ID>` 可查看完整引文列表；“优先”“其他”两列均按引文位置计数。", "",
        "|候选|主法及待核条号|优先|其他|代表性来源|", "|---|---|---:|---:|---|",
    ]
    titles = {law["law_id"]: law["short_title"] for law in laws()[1]}
    for r in sorted(rows, key=lambda row: (row["queue"], row["id"])):
        matched = r["direct"] or r["other"]
        if not matched:
            continue
        h = citations[matched[0]]
        source = expand(h, sources[h["source"]])
        name = source["source_title"].replace("|", "｜")
        arts = "、".join(f"{a}之{b}" if b else str(a) for a, b in candidate_articles(r))
        lines.append(f"|{r['id']}|{titles[r['law_id']]} {arts}|{len(r['direct'])}|{len(r['other'])}|"
                     f"[{name} {h['file'][:-3]}]({source['url']})|")
    return "\n".join([*lines, ""])


def artifacts(mirror=None):
    aliases, statutes = laws()
    index = CitationIndex(aliases, article_sets(statutes))
    if mirror:
        sources, files, blobs = extract_sources(mirror)
        citations = index.scan(files, blobs, sources)
    else:
        sources, citations = read_rows(SOURCES), read_rows(CITATIONS)
    validate(sources, citations, index)
    rows = refs_to_candidates(aliases, sources, citations)
    stats = counts(sources, citations, rows)
    outputs = {SOURCES: jsonl(sources), CITATIONS: jsonl(citations), LINKS: jsonl(rows),
               REPORT: render_report(stats, rows, sources, citations)}
    stats["sha256"] = {p.name: sha256(t.encode()).hexdigest() for p, t in outputs.items()}
    outputs[OUT / "summary.json"] = json.dumps(stats, ensure_ascii=False, indent=2) + "\n"
    return outputs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mirror", type=Path)
    options = parser.add_mutually_exclusive_group(required=True)
    options.add_argument("--check", action="store_true")
    options.add_argument("--write", action="store_true")
    options.add_argument("--candidate")
    options.add_argument("--law")
    args = parser.parse_args()
    if args.candidate or args.law:
        if args.mirror:
            parser.error("queries use committed files only")
        result = (references_for(args.law) if args.law else
                  candidate_evidence(args.candidate, read_rows(LINKS), read_rows(SOURCES), read_rows(CITATIONS)))
        print(json.dumps(result, ensure_ascii=False, indent=2))
        return
    if args.write and not args.mirror:
        parser.error("--write requires --mirror")
    for path, text in artifacts(args.mirror).items():
        if args.write:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(text.encode("utf-8"))
        elif path.read_bytes() != text.encode("utf-8"):
            raise ValueError(f"{path} out of sync")
    print("Judicial links verified: " + ("mirror" if args.mirror else "offline replay"))


if __name__ == "__main__":
    main()
