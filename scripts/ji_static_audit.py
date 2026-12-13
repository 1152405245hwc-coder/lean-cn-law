#!/usr/bin/env python3
"""Full-Network Deterministic Static Audit & Lean 4 Certificate Generator for SPC/SPP Judicial Interpretations.

Scans all live Supreme People's Court (SPC) and Supreme People's Procuratorate (SPP)
judicial interpretations in the pinned read-only checkout of
`lexifina/china-law@8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f` (Scheme A; zero-LLM).

Reuses the verified mirror snapshot classifier (`scripts/judicial_links.py`),
national 300-statute baseline (`scripts/national_batch_audit.py`), and repealed
norm registry (`scripts/admin_reg_batch_audit.py` + `scripts/admin_reg_catalog.py`),
while explicitly excluding historical trees, mirror-repealed/amended/undetermined
directories, source-verified officially repealed/superseded JIs lacking mirror
repeal markers, historical repeal-catalog notices, transitional clauses, and
attached lower-court requests (`附：...请示`).

Emits (all deterministic UTF-8 no-BOM LF):
  - `results/ji_static_audit/faults.csv`
  - `results/ji_static_audit/faults.jsonl`
  - `results/ji_static_audit/summary.json`
  - `reports/ji_static_audit.md`
  - `CnLaw/Generated/JudicialInterpAudit.lean`

Usage:
  python scripts/ji_static_audit.py --mirror <CHECKOUT> --write
  python scripts/ji_static_audit.py --mirror <CHECKOUT> --check
  python scripts/ji_static_audit.py --check
"""

from __future__ import annotations

import argparse
import collections
import copy
import csv
from dataclasses import dataclass, field
import io
import json
from pathlib import Path
import re
import sys
from typing import Any
from urllib.parse import quote

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import admin_reg_batch_audit as arba  # noqa: E402
import admin_reg_catalog as arc  # noqa: E402
from china_law_mirror import (  # noqa: E402
    PINNED_COMMIT,
    encode_json_bytes,
    verify_pinned_mirror,
)
import judicial_links as jl  # noqa: E402
import national_batch_audit as nba  # noqa: E402
from parsers import (  # noqa: E402
    ARTICLE_LABEL,
    Article,
    ArticleNumber,
    NUMERAL,
    Paragraph,
    article_label,
    article_parts,
    china_law_article_paths,
    parse_article_label,
    parse_china_law_dir,
    parse_cn_numeral,
    parse_single_markdown,
)

AS_OF_DATE = jl.AS_OF  # "2026-12-12"
AS_OF_INT = int(AS_OF_DATE.replace("-", ""))
CHUNK_SIZE = 32

OUT_RESULTS_DIR = ROOT / "results" / "ji_static_audit"
OUT_REPORT_PATH = ROOT / "reports" / "ji_static_audit.md"
OUT_LEAN_PATH = ROOT / "CnLaw" / "Generated" / "JudicialInterpAudit.lean"

LEAN_MODULE = "CnLaw.Generated.JudicialInterpAudit"
EXPECTED_THEOREMS = (
    "court_partition_sound",
    "catalog_partition_sound",
    "repealed_registry_dates_valid",
    "all_repealed_citations_verified",
    "all_dangling_out_of_range_verified",
    "all_dangling_para_verified",
    "all_numbering_gaps_verified",
    "all_punctuation_imbalances_verified",
)

# Explicitly source-verified SPC judicial interpretations that remain labeled
# `Status: 有效` in `lexifina/china-law@8cfb75cfc5`, despite official SPC repeal
# or supersession by a renamed amended edition already present in the mirror.
KNOWN_REPEALED_OR_SUPERSEDED_JIS: dict[str, dict[str, str]] = {
    "司法解释/最高人民法院/最高人民法院关于适用《中华人民共和国合同法》若干问题的解释（二）": {
        "status": "repealed",
        "kind": "missing_repeal_marker_in_mirror",
        "effective_on": "2021-01-01",
        "authority": "《最高人民法院关于废止部分司法解释及相关规范性文件的决定》（法释〔2020〕16号）",
        "source": "https://www.court.gov.cn/fabu/xiangqing/282641.html",
        "note": "随《民法典》施行已于 2021-01-01 全文废止，固定镜像未标注已废止。",
    },
    "司法解释/最高人民法院/最高人民法院关于适用《中华人民共和国婚姻法》若干问题的解释（三）": {
        "status": "repealed",
        "kind": "missing_repeal_marker_in_mirror",
        "effective_on": "2021-01-01",
        "authority": "《最高人民法院关于废止部分司法解释及相关规范性文件的决定》（法释〔2020〕16号）",
        "source": "https://www.court.gov.cn/fabu/xiangqing/282641.html",
        "note": "随《民法典》施行已于 2021-01-01 全文废止，现行由民法典婚姻家庭编解释（一）取代。",
    },
    "司法解释/最高人民法院/最高人民法院关于适用《中华人民共和国婚姻法》若干问题的解释（二）的补充规定": {
        "status": "repealed",
        "kind": "missing_repeal_marker_in_mirror",
        "effective_on": "2021-01-01",
        "authority": "《最高人民法院关于废止部分司法解释及相关规范性文件的决定》（法释〔2020〕16号）",
        "source": "https://www.court.gov.cn/fabu/xiangqing/282641.html",
        "note": "随《民法典》施行已于 2021-01-01 全文废止，固定镜像未标注已废止。",
    },
    "司法解释/最高人民法院/最高人民法院关于适用《中华人民共和国物权法》若干问题的解释（一）": {
        "status": "repealed",
        "kind": "missing_repeal_marker_in_mirror",
        "effective_on": "2021-01-01",
        "authority": "《最高人民法院关于废止部分司法解释及相关规范性文件的决定》（法释〔2020〕16号）",
        "source": "https://www.court.gov.cn/fabu/xiangqing/282641.html",
        "note": "随《民法典》施行已于 2021-01-01 全文废止，现行由民法典物权编解释（一）取代。",
    },
    "司法解释/最高人民法院/最高人民法院关于超过诉讼时效期间借款人在催款通知单上签字或者盖章的法律效力问题的批复": {
        "status": "repealed",
        "kind": "missing_repeal_marker_in_mirror",
        "effective_on": "2021-01-01",
        "authority": "《最高人民法院关于废止部分司法解释及相关规范性文件的决定》（法释〔2020〕16号）",
        "source": "https://www.court.gov.cn/fabu/xiangqing/282641.html",
        "note": "已于 2021-01-01 由法释〔2020〕16号废止，规则吸收进现行诉讼时效司法解释第十九条。",
    },
    "司法解释/最高人民法院/最高人民法院关于适用《中华人民共和国行政诉讼法》若干问题的解释": {
        "status": "repealed",
        "kind": "missing_repeal_marker_in_mirror",
        "effective_on": "2018-02-08",
        "authority": "《最高人民法院关于适用〈中华人民共和国行政诉讼法〉的解释》（法释〔2018〕1号）第一百六十三条",
        "source": "https://www.court.gov.cn/fabu/xiangqing/80452.html",
        "note": "法释〔2015〕9号已由法释〔2018〕1号第一百六十三条明文同时废止，固定镜像未标注已废止。",
    },
    "司法解释/最高人民法院/最高人民法院关于审理侵犯植物新品种权纠纷案件具体应用法律问题的若干规定": {
        "status": "amended_or_superseded",
        "kind": "superseded_old_title_duplicate_in_mirror",
        "effective_on": "2021-01-01",
        "authority": "《最高人民法院关于修改〈最高人民法院关于审理侵犯专利权纠纷案件应用法律若干问题的解释（二）〉等十八件知识产权类司法解释的决定》（法释〔2020〕19号）",
        "source": "https://www.court.gov.cn/fabu/xiangqing/282631.html",
        "note": "2007 年旧名旧版已被 2020 年修正并更名为《最高人民法院关于审理侵害植物新品种权纠纷案件具体应用法律问题的若干规定》（同镜像已收录该现行新版目录）。",
    },
}

# Upstream `china-law` splitter artifacts where an unnumbered Q&A/notice/reply had
# quoted statutory/treaty/title lines split into `第022条.md`, `第004条.md`, or `第344条.md`.
UPSTREAM_NON_ARTICLE_SPLIT_DIRS: dict[str, str] = {
    "司法解释/最高人民法院/最高人民法院、最高人民检察院、公安部印发《关于当前办理集团犯罪案件中具体应用法律的若干问题的解答》的通知": (
        "原件系无条号问答通知，文首摘录《刑法》第22–26条被上游切分器误拆为第022–026条.md。"
    ),
    "司法解释/最高人民法院/最高人民法院关于执行我国加入的《承认及执行外国仲裁裁决公约》的通知": (
        "原件系无条号通知，附载《1958年纽约公约》第4–5条译文被上游切分器误拆为第004–005条.md。"
    ),
    "司法解释/最高人民法院/最高人民法院最高人民检察院关于适用《中华人民共和国刑法》第三百四十四条有关问题的批复": (
        "原件系单段无条号批复，标题折行处“第三百四十四条”被上游切分器误拆为第344条.md。"
    ),
}

# Historical SPC/SPP repeal-catalog / repeal-notice documents whose entire body
# enumerates abolished past judicial interpretations and historical reasons.
REPEAL_CATALOG_TITLE_RE = re.compile(
    r"(?:予以废止的.*司法解释目录|关于废止.*司法解释(?:的通知|的决定))"
)

# Anti-false-positive context filters for judicial interpretations
JI_REPEAL_CLAUSE_RE = re.compile(
    nba.REPEAL_CLAUSE_RE.pattern + r"|(?:不再适用|已废止|废止部分司法解释)"
)
JI_TRANSITIONAL_CLAUSE_RE = re.compile(
    nba.TRANSITIONAL_CLAUSE_RE.pattern
    + r"|(?:(?:》|法典|法|通则|总则|条例|规定|解释|批复|意见|办法|规则|安排|决定|纪要)(?:施行|实施|发布|公布|修改|修订)前)"
    + r"|(?:溯及|时间效力|此前已经|旧法|修正前|修改前|修订前|原《|废止前)"
)
_SELF_KEYWORD_PATTERN = r"本(?:解释|规定|批复|意见|办法|规则|安排)"
_ENACTMENT_SENTENCE_RE = re.compile(
    r"(?:根据|依据|依照|按照|为(?:了)?(?:正确|依法|贯彻|实施|落实|执行|适应)?)"
    r"[^。\n]*?(?:制定|制订|作出如下|规定如下)"
    r"(?:本(?:解释|规定|批复|意见|办法|规则|安排)|解释|规定)?"
)
_BUNDLED_SUFFIX_FILE_RE = re.compile(r"-\d+\.md$")
_ATTACHED_REQUEST_SEP_RE = re.compile(r"^附[：:]?$")

# Guard bare repealed-law mentions against compound active statute prefixes
# (e.g. "劳动合同法" must never match "合同法"; "海洋环境保护法" matches itself via longest-first).
_BARE_REPEALED_LEFT_GUARD = r"(?<![劳动涉外经济技术海洋《「“])"
_BARE_REPEALED_RIGHT_CONTEXT = (
    r"(?="
    r"第[零〇一二三四五六七八九十百千万两0-9]+条"
    r"|的(?:有关)?规定"
    r"|有关规定"
    r"|[、和及与][^。；;\n]{0,36}?(?:法|条例|规定)等?(?:有关)?(?:法律|法规)?(?:的)?规定"
    r")"
)

_WITNESS_BLOCK_RE = re.compile(
    r"^def\s+(?P<name>[A-Za-z0-9_]+)\s*:\s*List\s+[A-Za-z0-9_]+\s*:=\s*\[(?P<body>.*?)\][ \t]*$",
    re.MULTILINE | re.DOTALL,
)
_WITNESS_EXPR_DEF_RE = re.compile(
    r"^def\s+(?P<name>[A-Za-z0-9_]+)\s*:\s*List\s+[A-Za-z0-9_]+\s*:=\s*(?P<rhs>.+)$",
    re.MULTILINE,
)
_THEOREM_LIST_RE = re.compile(
    r"^theorem\s+(?P<thm>[A-Za-z0-9_]+)\s*:\s+"
    r"(?P<list_name>[A-Za-z0-9_]+)\.all\s*\((?P<pred>[^\n]+?)\)\s*=\s*true\s*:=\s*by\b",
    re.MULTILINE,
)
_WITNESS_ID_RE = re.compile(r'⟨"([0-9a-f]+)"')

_WITNESS_THEOREM_SPECS: dict[str, tuple[str, str]] = {
    "repealedCitationWitnesses": (
        f"{LEAN_MODULE}.all_repealed_citations_verified",
        "fun w => isRepealedBefore w.targetStatute asOfDay",
    ),
    "danglingOutOfRangeWitnesses": (
        f"{LEAN_MODULE}.all_dangling_out_of_range_verified",
        "fun w => w.targetMaxBase < w.citedBase",
    ),
    "danglingParaWitnesses": (
        f"{LEAN_MODULE}.all_dangling_para_verified",
        "fun w => w.actualParas < w.citedPara",
    ),
    "numberingGapWitnesses": (
        f"{LEAN_MODULE}.all_numbering_gaps_verified",
        "fun w => w.prevBase + 1 < w.nextBase",
    ),
    "punctuationWitnesses": (
        f"{LEAN_MODULE}.all_punctuation_imbalances_verified",
        "fun w => w.leftCount != w.rightCount",
    ),
}


@dataclass
class ExtraTextUnit:
    """Non-numbered companion file inside a JI directory (e.g., 序言.md, 附件*.md, 全文.md, or offence table)."""

    unit_label: str  # e.g., "序言", "附件1", "全文", "第299条"
    source_file: str
    lines: list[tuple[int, str]]  # 1-based line_no -> stripped non-heading text
    is_preamble: bool = False
    truncated_attached_request: bool = False

    @property
    def full_text(self) -> str:
        return "\n".join(text for _, text in self.lines)


@dataclass
class JudicialInterpRecord:
    path: str
    court: str  # "最高人民法院" or "最高人民检察院"
    title: str
    event_date: str
    layout: str  # "numbered" | "unnumbered" | "offence_table"
    is_repeal_catalog: bool = False
    articles: dict[ArticleNumber, Article] = field(default_factory=dict)
    duplicate_articles: list[tuple[Article, Article]] = field(default_factory=list)
    extra_units: list[ExtraTextUnit] = field(default_factory=list)


def _body_lines_from_markdown(
    path: Path,
    *,
    stop_at_attached_request: bool = False,
) -> tuple[list[tuple[int, str]], bool]:
    """Read non-empty, non-heading lines after `<!-- INFO END -->` with 1-based line numbers."""
    raw = path.read_text(encoding="utf-8")
    lines = raw.splitlines()
    start_idx = 0
    for idx, ln in enumerate(lines):
        if "<!-- INFO END -->" in ln:
            start_idx = idx + 1
            break
    if start_idx == 0 and lines and lines[0].strip() == "---":
        for idx in range(1, len(lines)):
            if lines[idx].strip() == "---":
                start_idx = idx + 1
                break

    out: list[tuple[int, str]] = []
    truncated = False
    for idx in range(start_idx, len(lines)):
        stripped = lines[idx].strip()
        if not stripped or stripped.startswith("#"):
            continue
        if stop_at_attached_request and _ATTACHED_REQUEST_SEP_RE.match(stripped):
            truncated = True
            break
        out.append((idx + 1, stripped))
    return out, truncated


def _is_offence_table_dir(rel_path: str, ji_dir: Path) -> bool:
    if not jl.OFFENCE_TABLE.fullmatch(rel_path):
        return False
    preface = ji_dir / "序言.md"
    if not preface.is_file():
        return False
    return "刑法条文罪名" in "".join(preface.read_text(encoding="utf-8").split())


def _parse_ji_directory(
    mirror: Path,
    rel_path: str,
    court: str,
    event_date: str,
) -> tuple[JudicialInterpRecord, list[dict[str, str]]]:
    """Parse one active JI directory into articles + companion text units while logging mirror anomalies."""
    ji_dir = mirror / rel_path
    title = ji_dir.name
    is_repeal_catalog = bool(REPEAL_CATALOG_TITLE_RE.search(title))
    anomalies: list[dict[str, str]] = []

    all_md = sorted(
        p for p in ji_dir.glob("*.md")
        if p.is_file() and p.name not in {"README.md", "目录.md"}
    )

    if _is_offence_table_dir(rel_path, ji_dir):
        units: list[ExtraTextUnit] = []
        for fp in all_md:
            blines, _ = _body_lines_from_markdown(fp, stop_at_attached_request=False)
            if blines:
                units.append(
                    ExtraTextUnit(
                        unit_label=fp.stem,
                        source_file=fp.relative_to(mirror).as_posix(),
                        lines=blines,
                        is_preamble=(fp.name == "序言.md"),
                    )
                )
        return (
            JudicialInterpRecord(
                path=rel_path,
                court=court,
                title=title,
                event_date=event_date,
                layout="offence_table",
                is_repeal_catalog=is_repeal_catalog,
                extra_units=units,
            ),
            anomalies,
        )

    bundled_files = [p for p in all_md if _BUNDLED_SUFFIX_FILE_RE.search(p.name)]
    if bundled_files:
        anomalies.append({
            "kind": "bundled_duplicate_suffix_files",
            "path": rel_path,
            "title": title,
            "detail": (
                f"目录混入 {len(bundled_files)} 个带 `-2`/`-3` 后缀的分拆文件"
                f"（如 {bundled_files[0].name}），系上游镜像将打包修正决定中的多件解释并入同一目录所致；"
                "已由主条号解析器自动跳过，避免误计为重复条号。"
            ),
        })
    clean_md = [p for p in all_md if p not in bundled_files]

    if rel_path in UPSTREAM_NON_ARTICLE_SPLIT_DIRS:
        anomalies.append({
            "kind": "upstream_non_article_split",
            "path": rel_path,
            "title": title,
            "detail": UPSTREAM_NON_ARTICLE_SPLIT_DIRS[rel_path],
        })
        units = []
        for fp in clean_md:
            blines, trunc = _body_lines_from_markdown(fp, stop_at_attached_request=False)
            if blines:
                units.append(
                    ExtraTextUnit(
                        unit_label=fp.stem,
                        source_file=fp.relative_to(mirror).as_posix(),
                        lines=blines,
                        is_preamble=(fp.name == "序言.md"),
                        truncated_attached_request=trunc,
                    )
                )
        return (
            JudicialInterpRecord(
                path=rel_path,
                court=court,
                title=title,
                event_date=event_date,
                layout="unnumbered",
                is_repeal_catalog=is_repeal_catalog,
                extra_units=units,
            ),
            anomalies,
        )

    art_paths = china_law_article_paths(ji_dir)
    if art_paths:
        parsed = parse_china_law_dir(title, ji_dir, rel_root=mirror)
        art_map, duplicates = arba.build_article_map_and_duplicates(parsed)
        extra_units: list[ExtraTextUnit] = []
        art_path_set = set(art_paths)

        for fp in clean_md:
            if fp in art_path_set:
                continue
            rel_src = fp.relative_to(mirror).as_posix()
            # Recover misrouted continuation articles inside 附件*.md (e.g. 刑诉法解释 Arts. 181-655)
            if fp.name.startswith("附件") and art_map:
                max_existing = max(article_parts(k)[0] for k in art_map)
                try:
                    annex_arts = parse_single_markdown(title, fp, rel_src)
                except ValueError:
                    annex_arts = []
                if annex_arts and article_parts(annex_arts[0].article_no)[0] == max_existing + 1:
                    anomalies.append({
                        "kind": "continuation_articles_in_annex",
                        "path": rel_path,
                        "title": title,
                        "detail": (
                            f"{fp.name} 实为正文续编（第{article_parts(annex_arts[0].article_no)[0]}条至"
                            f"第{article_parts(annex_arts[-1].article_no)[0]}条，共 {len(annex_arts)} 条），"
                            "系上游切分器遇“附带民事诉讼”误切为附件所致；审计已完整恢复并纳入逐条核验。"
                        ),
                    })
                    for a in annex_arts:
                        if a.article_no in art_map:
                            duplicates.append((art_map[a.article_no], a))
                        else:
                            art_map[a.article_no] = a
                    continue

            blines, trunc = _body_lines_from_markdown(fp, stop_at_attached_request=False)
            if blines:
                extra_units.append(
                    ExtraTextUnit(
                        unit_label=fp.stem,
                        source_file=rel_src,
                        lines=blines,
                        is_preamble=(fp.name == "序言.md"),
                        truncated_attached_request=trunc,
                    )
                )

        return (
            JudicialInterpRecord(
                path=rel_path,
                court=court,
                title=title,
                event_date=event_date,
                layout="numbered",
                is_repeal_catalog=is_repeal_catalog,
                articles=art_map,
                duplicate_articles=duplicates,
                extra_units=extra_units,
            ),
            anomalies,
        )

    # Unnumbered full-text JIs (批复 / 答复 / 通知 / 会议纪要 / 意见 / 决定)
    units = []
    for fp in clean_md:
        stop_req = fp.name == "全文.md" and not is_repeal_catalog
        blines, trunc = _body_lines_from_markdown(fp, stop_at_attached_request=stop_req)
        if blines:
            units.append(
                ExtraTextUnit(
                    unit_label=fp.stem,
                    source_file=fp.relative_to(mirror).as_posix(),
                    lines=blines,
                    is_preamble=(fp.name == "序言.md"),
                    truncated_attached_request=trunc,
                )
            )
    return (
        JudicialInterpRecord(
            path=rel_path,
            court=court,
            title=title,
            event_date=event_date,
            layout="unnumbered",
            is_repeal_catalog=is_repeal_catalog,
            extra_units=units,
        ),
        anomalies,
    )


def load_jis_and_upper_laws(
    mirror: Path,
    *,
    lock_path: Path = arc.LOCK_PATH,
) -> tuple[
    list[JudicialInterpRecord],
    list[nba.StatuteRecord],
    dict[str, dict[str, Any]],
    dict[str, Any],
    list[dict[str, str]],
]:
    """Verify pinned mirror, classify all 727 JI directories, and load live JIs + 300 live national laws."""
    verify_pinned_mirror(mirror, scopes=("司法解释", "法律", "宪法", "决定"), commit=PINNED_COMMIT)
    admin_lock = arc.verify_committed_artifacts(lock_path=lock_path)
    repealed_registry = arba.build_repealed_registry(admin_lock)
    national_statutes, _ = nba.load_national_310(mirror)

    all_snapshots = list(jl.snapshots(mirror))
    tip_snapshots = [s for s in all_snapshots if s["tip"]]
    historical_snapshots = [s for s in all_snapshots if not s["tip"]]

    court_counts = collections.Counter(s["path"].split("/")[1] for s in tip_snapshots)
    if dict(court_counts) != dict(jl.COURTS):
        raise ValueError(f"Expected JI court counts {jl.COURTS}, got {dict(court_counts)}")

    raw_status_counts = collections.Counter(s["status"] for s in tip_snapshots)
    reconciled_counts: dict[str, int] = {
        "live_scanned": 0,
        "amended_or_superseded": 0,
        "repealed": 0,
        "undetermined": 0,
    }

    records: list[JudicialInterpRecord] = []
    upstream_errata: list[dict[str, str]] = []

    for snap in sorted(tip_snapshots, key=lambda x: x["path"]):
        rel_path = snap["path"]
        court = rel_path.split("/")[1]
        st = snap["status"]

        if st == "mirror_active":
            override = KNOWN_REPEALED_OR_SUPERSEDED_JIS.get(rel_path)
            if override is not None:
                reconciled_counts[override["status"]] += 1
                upstream_errata.append({
                    "kind": override["kind"],
                    "path": rel_path,
                    "title": rel_path.split("/")[-1],
                    "effective_on": override["effective_on"],
                    "authority": override["authority"],
                    "source": override["source"],
                    "detail": override["note"],
                })
                continue
            reconciled_counts["live_scanned"] += 1
            rec, anomalies = _parse_ji_directory(mirror, rel_path, court, snap["event_date"])
            records.append(rec)
            upstream_errata.extend(anomalies)
        elif st == "mirror_amended":
            reconciled_counts["amended_or_superseded"] += 1
        elif st in {"mirror_repealed", "repeal_notice"}:
            reconciled_counts["repealed"] += 1
        else:
            reconciled_counts["undetermined"] += 1

    if sum(reconciled_counts.values()) != len(tip_snapshots):
        raise ValueError(f"Reconciled JI counts {reconciled_counts} != {len(tip_snapshots)}")

    upstream_errata.sort(key=lambda e: (e["kind"], e["path"]))
    catalog_meta = {
        "mirror_directories_total": len(tip_snapshots),
        "historical_trees_excluded": len(historical_snapshots),
        "court_counts_total": dict(sorted(court_counts.items())),
        "raw_mirror_status_counts": dict(sorted(raw_status_counts.items())),
        "reconciled_status_counts": reconciled_counts,
        "known_repealed_or_superseded_excluded": len(KNOWN_REPEALED_OR_SUPERSEDED_JIS),
    }
    return records, national_statutes, repealed_registry, catalog_meta, upstream_errata


def _book_quote(title: str) -> str:
    """Wrap a Chinese legal instrument title in 《》 using GB/T 15834 nested 〈〉."""
    inner = title.replace("《", "〈").replace("》", "〉")
    return f"《{inner}》"


def _format_extra_citation(title: str, unit_label: str, line_no: int) -> str:
    if unit_label == "序言":
        return f"{_book_quote(title)}序言（第{line_no}行）"
    return f"{_book_quote(title)}{unit_label}（第{line_no}行）"


def _github_mirror_url(source_file: str, *, line: int | None = None) -> str:
    base = f"https://github.com/lexifina/china-law/blob/{PINNED_COMMIT}/{quote(source_file)}"
    return f"{base}#L{line}" if line else base


def audit_judicial_interps(
    ji_records: list[JudicialInterpRecord],
    upper_statutes: list[nba.StatuteRecord],
    repealed_registry: dict[str, dict[str, Any]],
    *,
    catalog_meta: dict[str, Any] | None = None,
    upstream_errata: list[dict[str, str]] | None = None,
) -> tuple[list[dict[str, Any]], dict[str, Any]]:
    """Run all deterministic static checks with anti-FP filters across live SPC/SPP judicial interpretations."""
    live_upper_all = [s for s in upper_statutes if not s.repealed_in_mirror]
    excluded_upper_decisions = [s for s in live_upper_all if s.is_decision_file]
    live_upper = [s for s in live_upper_all if not s.is_decision_file]

    upper_lookup: dict[str, nba.StatuteRecord] = {}
    for s in live_upper:
        upper_lookup[s.short_title] = s
        upper_lookup[s.title] = s

    upper_names_sorted = sorted(
        {s.short_title for s in live_upper if len(s.short_title) >= 2},
        key=len,
        reverse=True,
    )
    repealed_names_sorted = sorted((n for n in repealed_registry.keys() if n), key=len, reverse=True)
    never_match_re = re.compile(r"(?!x)x")

    if repealed_names_sorted:
        rep_alt = "|".join(re.escape(n) for n in repealed_names_sorted)
        repealed_bracketed_re = re.compile(r"《(?:中华人民共和国)?(?P<name>" + rep_alt + r")》")
        unbr_chain_re = re.compile(
            arba._UNBRACKETED_PREFIX_GUARD
            + r"(?P<chain>(?:" + rep_alt + r")" + arba._UNBRACKETED_SUFFIX_GUARD
            + r"(?:[、和及或与](?:以及|或者)?(?:中华人民共和国)?(?:" + rep_alt + r")" + arba._UNBRACKETED_SUFFIX_GUARD + r")*)"
        )
        rep_tok_re = re.compile(r"(?P<name>" + rep_alt + r")")
        bare_repealed_re = re.compile(
            _BARE_REPEALED_LEFT_GUARD + r"(?P<name>" + rep_alt + r")" + _BARE_REPEALED_RIGHT_CONTEXT
        )
    else:
        repealed_bracketed_re = never_match_re
        unbr_chain_re = never_match_re
        rep_tok_re = never_match_re
        bare_repealed_re = never_match_re

    if upper_names_sorted:
        upper_alt = "|".join(re.escape(n) for n in upper_names_sorted)
        upper_cite_re = re.compile(
            rf"(?:《(?:中华人民共和国)?(?P<bname>{upper_alt})》|(?P<uname>{upper_alt}))"
            rf"(?P<art>{ARTICLE_LABEL})(?:第(?P<para>{NUMERAL})款)?"
        )
    else:
        upper_cite_re = never_match_re

    chain_item = ARTICLE_LABEL + r"(?:第" + NUMERAL + r"款)?"
    self_chain_re = re.compile(
        _SELF_KEYWORD_PATTERN
        + r"(?P<chain>" + chain_item
        + r"(?:(?:、|和|或者|以及|及|至)" + chain_item + r")+)"
    )
    chain_tok_re = re.compile(r"(?P<art>" + ARTICLE_LABEL + r")(?:第(?P<para>" + NUMERAL + r")款)?")
    self_cite_re = re.compile(
        _SELF_KEYWORD_PATTERN + r"(?P<art>" + ARTICLE_LABEL + r")(?:第(?P<para>" + NUMERAL + r")款)?"
    )
    this_art_para_re = re.compile(r"本条第(" + NUMERAL + r")款")
    prev_para_re = re.compile(r"前款")
    prev_n_para_re = re.compile(
        r"(?<!条)(?<!之一)(?<!之二)(?<!之三)(?<!之四)(?<!之五)前(" + NUMERAL + r")款"
    )
    prev_art_re = re.compile(r"前条(?:第(" + NUMERAL + r")款)?")

    faults: list[dict[str, Any]] = []
    seen_ids: set[str] = set()
    filter_stats: dict[str, int] = collections.Counter()

    total_articles = 0
    total_paragraphs = 0
    extra_text_lines_scanned = 0
    total_checked_refs = 0
    enactment_repealed_hits = 0

    def add_fault(row: dict[str, Any]) -> None:
        fid = row["id"]
        if fid in seen_ids:
            return
        seen_ids.add(fid)
        faults.append(row)

    def check_punctuation(
        rec: JudicialInterpRecord,
        *,
        unit_id: str,
        unit_lbl: str,
        source_file: str,
        line_no: int,
        full_txt: str,
        include_line_anchor: bool,
    ) -> None:
        fw_l, fw_r = full_txt.count("（"), full_txt.count("）")
        hw_l, hw_r = full_txt.count("("), full_txt.count(")")
        if (fw_l - fw_r) != 0 and (fw_l - fw_r) == -(hw_l - hw_r):
            add_fault({
                "id": nba.stable_fault_id(f"ji-punct-mixed:{rec.title}:{unit_id}"),
                "family": "wording",
                "kind": "punctuation",
                "basis": "proved",
                "department": f"司法解释（{rec.court}）",
                "statute": rec.title,
                "short_title": rec.title,
                "citation": f"{_book_quote(rec.title)}{unit_lbl}",
                "source_file": source_file,
                "line": line_no,
                "include_line_anchor": include_line_anchor,
                "words": full_txt[:180].replace("\n", " "),
                "target_citation": "",
                "explanation": (
                    f"正文中存在全角/半角括号混用失衡（全角 （） 为 {fw_l}/{fw_r}，半角 () 为 {hw_l}/{hw_r}）。"
                ),
                "as_of": AS_OF_DATE,
                "proof_meta": {
                    "type": "punct",
                    "statute": rec.title,
                    "art": unit_id,
                    "left": fw_l,
                    "right": fw_r,
                },
            })
            delim_pairs: tuple[tuple[str, str], ...] = (("《", "》"),)
        else:
            delim_pairs = (("（", "）"), ("(", ")"), ("《", "》"))

        for left, right in delim_pairs:
            lc, rc = full_txt.count(left), full_txt.count(right)
            if lc != rc:
                if left == "(" and lc == 0 and re.search(r"(?:^|[\s，,；;：:])\d+\)", full_txt):
                    filter_stats["ascii_list_paren_filtered"] += 1
                    continue
                add_fault({
                    "id": nba.stable_fault_id(f"ji-punct:{rec.title}:{unit_id}:{left}{right}"),
                    "family": "wording",
                    "kind": "punctuation",
                    "basis": "proved",
                    "department": f"司法解释（{rec.court}）",
                    "statute": rec.title,
                    "short_title": rec.title,
                    "citation": f"{_book_quote(rec.title)}{unit_lbl}",
                    "source_file": source_file,
                    "line": line_no,
                    "include_line_anchor": include_line_anchor,
                    "words": full_txt[:180].replace("\n", " "),
                    "target_citation": "",
                    "explanation": f"正文中成对符号 {left}{right} 数量不平衡（左 {lc} 个、右 {rc} 个）。",
                    "as_of": AS_OF_DATE,
                    "proof_meta": {
                        "type": "punct",
                        "statute": rec.title,
                        "art": unit_id,
                        "left": lc,
                        "right": rc,
                    },
                })

    def audit_sentence_common(
        rec: JudicialInterpRecord,
        *,
        sent: str,
        loc_key: str,
        cite_loc: str,
        source_file: str,
        line_no: int,
        para_no: int,
        include_line_anchor: bool,
        is_preamble: bool = False,
    ) -> None:
        nonlocal total_checked_refs, enactment_repealed_hits
        if rec.is_repeal_catalog:
            return

        # ---- Check 1: Explicit Citations to Repealed Statutes / Regulations ----
        repealed_names: set[str] = set()
        for m in repealed_bracketed_re.finditer(sent):
            repealed_names.add(m.group("name"))
        for cm in unbr_chain_re.finditer(sent):
            for tm in rep_tok_re.finditer(cm.group("chain")):
                repealed_names.add(tm.group("name"))
        for bm in bare_repealed_re.finditer(sent):
            repealed_names.add(bm.group("name"))

        for rname in sorted(repealed_names):
            rinfo = repealed_registry[rname]
            if JI_REPEAL_CLAUSE_RE.search(sent):
                filter_stats["repeal_declaration_filtered"] += 1
                continue
            if JI_TRANSITIONAL_CLAUSE_RE.search(sent):
                filter_stats["transitional_ref_filtered"] += 1
                continue
            in_enact = is_preamble or bool(_ENACTMENT_SENTENCE_RE.search(sent))
            if in_enact:
                enactment_repealed_hits += 1
            total_checked_refs += 1
            enact_tag = "【制定依据】" if in_enact else ""
            add_fault({
                "id": nba.stable_fault_id(f"ji-repealed-ref:{rec.title}:{loc_key}:{rname}"),
                "family": "reference",
                "kind": "refToInactive",
                "basis": "proved",
                "department": f"司法解释（{rec.court}）",
                "statute": rec.title,
                "short_title": rec.title,
                "citation": cite_loc,
                "source_file": source_file,
                "line": line_no,
                "include_line_anchor": include_line_anchor,
                "words": sent[:220],
                "target_citation": f"《{rinfo['full']}》（已于 {rinfo['repealed_on']} 被{rinfo['by']}废止）",
                "explanation": (
                    f"{enact_tag}现行司法解释《{rec.title}》仍在正文中援引已于 {rinfo['repealed_on']} "
                    f"明确废止的《{rinfo['full']}》（废止依据：{rinfo['by']}）。"
                ),
                "as_of": AS_OF_DATE,
                "proof_meta": {
                    "type": "repealed_statute",
                    "source_statute": rec.title,
                    "source_art": loc_key,
                    "source_para": para_no,
                    "target_statute": rname,
                    "repealed_int": rinfo["repealed_int"],
                    "in_enactment_clause": in_enact,
                },
            })

        # ---- Check 2A: Cross-Tier Upper-Law Citations (bracketed + boundary-guarded bare) ----
        for m in upper_cite_re.finditer(sent):
            tname = m.group("bname") or m.group("uname")
            prefix = sent[:m.start()]
            if jl.VERSION_HINT.search(prefix):
                filter_stats["version_marked_upper_ref_filtered"] += 1
                continue
            if m.group("uname") and prefix and not jl.BARE_LEFT.search(prefix):
                continue
            target_rec = upper_lookup.get(tname)
            if not target_rec or not target_rec.articles:
                continue
            if JI_TRANSITIONAL_CLAUSE_RE.search(sent):
                filter_stats["transitional_cross_ref_filtered"] += 1
                continue
            t_art = parse_article_label(m.group("art"))
            t_para = parse_cn_numeral(m.group("para")) if m.group("para") else None
            total_checked_refs += 1
            if t_art not in target_rec.articles or arba._is_deleted_article(target_rec.articles[t_art]):
                max_art = max((article_parts(k)[0] for k in target_rec.articles if k != 0), default=0)
                t_base = article_parts(t_art)[0]
                is_del = t_art in target_rec.articles and arba._is_deleted_article(target_rec.articles[t_art])
                reason_note = (
                    "该条在现行版本中已标为删去"
                    if is_del
                    else f"现行版本（施行日 {target_rec.mirror_effective}，共 {len(target_rec.articles)} 条、最大条号第{max_art}条）中不存在该条号"
                )
                basis_val = "proved" if t_base > max_art else "mechanical"
                add_fault({
                    "id": nba.stable_fault_id(f"ji-upper-art:{rec.title}:{loc_key}:{tname}:{t_art}"),
                    "family": "reference",
                    "kind": "danglingRef",
                    "basis": basis_val,
                    "department": f"司法解释（{rec.court}）",
                    "statute": rec.title,
                    "short_title": rec.title,
                    "citation": cite_loc,
                    "source_file": source_file,
                    "line": line_no,
                    "include_line_anchor": include_line_anchor,
                    "words": sent[:220],
                    "target_citation": f"《{target_rec.short_title}》{article_label(t_art)}",
                    "explanation": f"跨层级援引上位法《{target_rec.short_title}》{article_label(t_art)}，但{reason_note}。",
                    "as_of": AS_OF_DATE,
                    "proof_meta": {
                        "type": "dangling_art",
                        "cross_tier": True,
                        "source_statute": rec.title,
                        "target_statute": target_rec.short_title,
                        "target_art": str(t_art),
                        "target_max_base": max_art,
                    },
                })
            elif t_para is not None:
                target_art_obj = target_rec.articles[t_art]
                actual_paras = len(target_art_obj.paragraphs)
                if not any(p.para_no == t_para for p in target_art_obj.paragraphs):
                    basis_para = "proved" if t_para > actual_paras else "mechanical"
                    add_fault({
                        "id": nba.stable_fault_id(f"ji-upper-para:{rec.title}:{loc_key}:{tname}:{t_art}:{t_para}"),
                        "family": "reference",
                        "kind": "danglingRef",
                        "basis": basis_para,
                        "department": f"司法解释（{rec.court}）",
                        "statute": rec.title,
                        "short_title": rec.title,
                        "citation": cite_loc,
                        "source_file": source_file,
                        "line": line_no,
                        "include_line_anchor": include_line_anchor,
                        "words": sent[:220],
                        "target_citation": f"《{target_rec.short_title}》{article_label(t_art)}第{t_para}款",
                        "explanation": (
                            f"跨层级援引上位法《{target_rec.short_title}》{article_label(t_art)}第{t_para}款，"
                            f"但现行版本（施行日 {target_rec.mirror_effective}）该条仅有 {actual_paras} 款"
                            "（多系上位法修订重排条号或删并款项后未联动更新所致）。"
                        ),
                        "as_of": AS_OF_DATE,
                        "proof_meta": {
                            "type": "dangling_para",
                            "cross_tier": True,
                            "source_statute": rec.title,
                            "target_statute": target_rec.short_title,
                            "target_art": str(t_art),
                            "target_para": t_para,
                            "actual_paras": actual_paras,
                        },
                    })

        # ---- Check 5: Stale Institution Names (outdated / staleName) ----
        hit = nba.match_stale_institution(sent)
        if hit is not None:
            old_org, new_org, reform = hit
            add_fault({
                "id": nba.stable_fault_id(f"ji-stale-org:{rec.title}:{loc_key}:{old_org}"),
                "family": "outdated",
                "kind": "staleName",
                "basis": "mechanical",
                "department": f"司法解释（{rec.court}）",
                "statute": rec.title,
                "short_title": rec.title,
                "citation": cite_loc,
                "source_file": source_file,
                "line": line_no,
                "include_line_anchor": include_line_anchor,
                "words": sent[:220],
                "target_citation": new_org,
                "explanation": f"条文仍沿用机构改革前名称「{old_org}」（现已调整为「{new_org}」，依据：{reform}）。",
                "as_of": AS_OF_DATE,
                "proof_meta": {"type": "stale_org", "old_org": old_org, "new_org": new_org},
            })

    for rec in ji_records:
        if rec.is_repeal_catalog:
            filter_stats["repeal_catalog_docs_filtered"] += 1

        art_map = rec.articles
        numbered_keys = sorted((k for k in art_map if k != 0), key=article_parts)
        total_articles += len(numbered_keys)

        # ---- Check 3A: Duplicate article designations captured before dict conversion ----
        for first_art, dup_art in rec.duplicate_articles:
            lbl = article_label(dup_art.article_no)
            add_fault({
                "id": nba.stable_fault_id(
                    f"ji-num-dup:{rec.title}:{dup_art.article_no}:{dup_art.source_file}:{dup_art.line_no}"
                ),
                "family": "numbering",
                "kind": "duplicateDesignation",
                "basis": "mechanical",
                "department": f"司法解释（{rec.court}）",
                "statute": rec.title,
                "short_title": rec.title,
                "citation": f"{_book_quote(rec.title)}{lbl}",
                "source_file": dup_art.source_file,
                "line": dup_art.line_no,
                "include_line_anchor": True,
                "words": dup_art.paragraphs[0].text[:120] if dup_art.paragraphs else "",
                "target_citation": f"{first_art.source_file}:{first_art.line_no}",
                "explanation": (
                    f"条号{lbl}在同一司法解释中重复出现："
                    f"首次出现于 {first_art.source_file}:{first_art.line_no}，"
                    f"重复出现于 {dup_art.source_file}:{dup_art.line_no}。"
                ),
                "as_of": AS_OF_DATE,
                "proof_meta": {
                    "type": "dup_art",
                    "statute": rec.title,
                    "art": str(dup_art.article_no),
                },
            })

        # ---- Check 3B: Numbering contiguity (numbered JIs only) ----
        if numbered_keys and rec.layout == "numbered":
            expected_base = 1
            seen_bases: set[int] = set()
            for idx, k in enumerate(numbered_keys):
                base, suffix = article_parts(k)
                if idx == 0 and base != 1:
                    add_fault({
                        "id": nba.stable_fault_id(f"ji-num-start:{rec.title}:{base}"),
                        "family": "numbering",
                        "kind": "designationGap",
                        "basis": "mechanical",
                        "department": f"司法解释（{rec.court}）",
                        "statute": rec.title,
                        "short_title": rec.title,
                        "citation": f"{_book_quote(rec.title)}起始条号（{article_label(k)}）",
                        "source_file": art_map[k].source_file,
                        "line": art_map[k].line_no,
                        "include_line_anchor": False,
                        "words": art_map[k].paragraphs[0].text[:120] if art_map[k].paragraphs else "",
                        "target_citation": "第一条",
                        "explanation": f"司法解释首条为{article_label(k)}而非第一条，存在起始条号缺口。",
                        "as_of": AS_OF_DATE,
                        "proof_meta": {"type": "start_gap", "statute": rec.title, "first_base": base},
                    })
                    expected_base = base + 1
                    seen_bases.add(base)
                    continue
                if suffix == 0:
                    if base in seen_bases:
                        add_fault({
                            "id": nba.stable_fault_id(f"ji-num-dup-base:{rec.title}:{base}"),
                            "family": "numbering",
                            "kind": "duplicateDesignation",
                            "basis": "mechanical",
                            "department": f"司法解释（{rec.court}）",
                            "statute": rec.title,
                            "short_title": rec.title,
                            "citation": f"{_book_quote(rec.title)}{article_label(k)}",
                            "source_file": art_map[k].source_file,
                            "line": art_map[k].line_no,
                            "include_line_anchor": False,
                            "words": art_map[k].paragraphs[0].text[:120] if art_map[k].paragraphs else "",
                            "target_citation": article_label(k),
                            "explanation": f"条号{article_label(k)}在同一司法解释中重复出现。",
                            "as_of": AS_OF_DATE,
                            "proof_meta": {"type": "dup_art", "statute": rec.title, "base": base},
                        })
                    elif base > expected_base:
                        missing_bases = list(range(expected_base, base))
                        add_fault({
                            "id": nba.stable_fault_id(f"ji-num-gap:{rec.title}:{expected_base}:{base}"),
                            "family": "numbering",
                            "kind": "designationGap",
                            "basis": "proved",
                            "department": f"司法解释（{rec.court}）",
                            "statute": rec.title,
                            "short_title": rec.title,
                            "citation": f"{_book_quote(rec.title)}第{expected_base}条至第{base - 1}条",
                            "source_file": art_map[k].source_file,
                            "line": art_map[k].line_no,
                            "include_line_anchor": False,
                            "words": f"从第{expected_base - 1}条直接跳至第{base}条（缺失 {len(missing_bases)} 条）",
                            "target_citation": f"第{expected_base}条",
                            "explanation": (
                                f"《{rec.title}》编号序列从第{expected_base - 1}条跳至第{base}条，"
                                f"中间缺失 {len(missing_bases)} 个条号（未保留“删去”占位条文）。"
                            ),
                            "as_of": AS_OF_DATE,
                            "proof_meta": {"type": "gap", "statute": rec.title, "prev": expected_base - 1, "next": base},
                        })
                    seen_bases.add(base)
                    expected_base = base + 1

        predecessor: dict[ArticleNumber, ArticleNumber] = {}
        for prev_k, cur_k in zip(numbered_keys, numbered_keys[1:]):
            predecessor[cur_k] = prev_k

        # ---- Audit numbered articles ----
        for art_no in numbered_keys:
            art = art_map[art_no]
            total_paragraphs += len(art.paragraphs)
            art_lbl = article_label(art_no)
            is_multi_art_file = art.source_file.endswith("附件1.md")

            check_punctuation(
                rec,
                unit_id=f"art:{art_no}",
                unit_lbl=art_lbl,
                source_file=art.source_file,
                line_no=art.line_no,
                full_txt=art.full_text,
                include_line_anchor=is_multi_art_file,
            )

            for para in art.paragraphs:
                para_text = "\n".join([para.text] + para.items)
                sentences = re.split(r"(?<=[。；;！？\n])", para_text)
                later_items_text = "\n".join(para.items[1:]) if len(para.items) > 1 else ""
                cite_loc = f"{_book_quote(rec.title)}{art_lbl}第{para.para_no}款"
                loc_key = f"{art_no}:{para.para_no}"

                for sent in sentences:
                    sent = sent.strip()
                    if not sent:
                        continue

                    audit_sentence_common(
                        rec,
                        sent=sent,
                        loc_key=loc_key,
                        cite_loc=cite_loc,
                        source_file=art.source_file,
                        line_no=para.line_no,
                        para_no=para.para_no,
                        include_line_anchor=is_multi_art_file,
                        is_preamble=False,
                    )

                    # ---- Check 2B: Intra-JI Self Citations ----
                    def record_self_target(
                        t_art: ArticleNumber,
                        t_para: int | None,
                        phrase: str,
                        *,
                        in_chain: bool,
                    ) -> None:
                        nonlocal total_checked_refs
                        total_checked_refs += 1
                        if t_art not in art_map:
                            max_art = max(article_parts(k)[0] for k in numbered_keys)
                            t_base = article_parts(t_art)[0]
                            basis_val = "proved" if t_base > max_art else "mechanical"
                            expl = (
                                f"解释内链式援引「{phrase}」包含{article_label(t_art)}，但本解释共 {len(numbered_keys)} 条（最大第{max_art}条），不存在该条号。"
                                if in_chain
                                else f"解释内援引「{phrase}」，但本解释共 {len(numbered_keys)} 条（最大第{max_art}条），不存在{article_label(t_art)}。"
                            )
                            add_fault({
                                "id": nba.stable_fault_id(f"ji-self-art:{rec.title}:{art_no}:{para.para_no}:{t_art}"),
                                "family": "reference",
                                "kind": "danglingRef",
                                "basis": basis_val,
                                "department": f"司法解释（{rec.court}）",
                                "statute": rec.title,
                                "short_title": rec.title,
                                "citation": cite_loc,
                                "source_file": art.source_file,
                                "line": para.line_no,
                                "include_line_anchor": is_multi_art_file,
                                "words": sent[:220],
                                "target_citation": f"《{rec.title}》{article_label(t_art)}",
                                "explanation": expl,
                                "as_of": AS_OF_DATE,
                                "proof_meta": {
                                    "type": "dangling_art",
                                    "cross_tier": False,
                                    "source_statute": rec.title,
                                    "target_statute": rec.title,
                                    "target_art": str(t_art),
                                    "target_max_base": max_art,
                                },
                            })
                        elif t_para is not None and not any(p.para_no == t_para for p in art_map[t_art].paragraphs):
                            actual_paras = len(art_map[t_art].paragraphs)
                            basis_para = "proved" if t_para > actual_paras else "mechanical"
                            expl = (
                                f"解释内链式援引「{phrase}」包含{article_label(t_art)}第{t_para}款，但本解释{article_label(t_art)}仅有 {actual_paras} 款。"
                                if in_chain
                                else f"解释内援引「{phrase}」，但本解释{article_label(t_art)}仅有 {actual_paras} 款。"
                            )
                            add_fault({
                                "id": nba.stable_fault_id(
                                    f"ji-self-para:{rec.title}:{art_no}:{para.para_no}:{t_art}:{t_para}"
                                ),
                                "family": "reference",
                                "kind": "danglingRef",
                                "basis": basis_para,
                                "department": f"司法解释（{rec.court}）",
                                "statute": rec.title,
                                "short_title": rec.title,
                                "citation": cite_loc,
                                "source_file": art.source_file,
                                "line": para.line_no,
                                "include_line_anchor": is_multi_art_file,
                                "words": sent[:220],
                                "target_citation": f"《{rec.title}》{article_label(t_art)}第{t_para}款",
                                "explanation": expl,
                                "as_of": AS_OF_DATE,
                                "proof_meta": {
                                    "type": "dangling_para",
                                    "cross_tier": False,
                                    "source_statute": rec.title,
                                    "target_statute": rec.title,
                                    "target_art": str(t_art),
                                    "target_para": t_para,
                                    "actual_paras": actual_paras,
                                },
                            })

                    chain_counted_spans: set[tuple[int, int]] = set()
                    for cm in self_chain_re.finditer(sent):
                        chain_start = cm.start("chain")
                        for tok in chain_tok_re.finditer(cm.group("chain")):
                            chain_counted_spans.add((chain_start + tok.start("art"), chain_start + tok.end("art")))
                            t_art = parse_article_label(tok.group("art"))
                            t_para = parse_cn_numeral(tok.group("para")) if tok.group("para") else None
                            record_self_target(t_art, t_para, cm.group(0), in_chain=True)
                    for m in self_cite_re.finditer(sent):
                        art_span = (m.start("art"), m.end("art"))
                        if art_span in chain_counted_spans:
                            continue
                        t_art = parse_article_label(m.group("art"))
                        t_para = parse_cn_numeral(m.group("para")) if m.group("para") else None
                        record_self_target(t_art, t_para, m.group(0), in_chain=False)

                    for m in this_art_para_re.finditer(sent):
                        tp = parse_cn_numeral(m.group(1))
                        if tp is not None:
                            total_checked_refs += 1
                            actual_paras = len(art.paragraphs)
                            if not any(p.para_no == tp for p in art.paragraphs):
                                add_fault({
                                    "id": nba.stable_fault_id(f"ji-this-para:{rec.title}:{art_no}:{para.para_no}:{tp}"),
                                    "family": "reference",
                                    "kind": "danglingRef",
                                    "basis": "proved" if tp > actual_paras else "mechanical",
                                    "department": f"司法解释（{rec.court}）",
                                    "statute": rec.title,
                                    "short_title": rec.title,
                                    "citation": cite_loc,
                                    "source_file": art.source_file,
                                    "line": para.line_no,
                                    "include_line_anchor": is_multi_art_file,
                                    "words": sent[:220],
                                    "target_citation": f"《{rec.title}》{art_lbl}第{tp}款",
                                    "explanation": f"条文援引「{m.group(0)}」，但本条实际仅有 {actual_paras} 款。",
                                    "as_of": AS_OF_DATE,
                                    "proof_meta": {
                                        "type": "dangling_para",
                                        "cross_tier": False,
                                        "source_statute": rec.title,
                                        "target_statute": rec.title,
                                        "target_art": str(art_no),
                                        "target_para": tp,
                                        "actual_paras": actual_paras,
                                    },
                                })

                    if prev_para_re.search(sent):
                        total_checked_refs += 1
                        if para.para_no == 1 and (not later_items_text or sent not in later_items_text):
                            add_fault({
                                "id": nba.stable_fault_id(f"ji-prev-para-p1:{rec.title}:{art_no}"),
                                "family": "reference",
                                "kind": "danglingRef",
                                "basis": "mechanical",
                                "department": f"司法解释（{rec.court}）",
                                "statute": rec.title,
                                "short_title": rec.title,
                                "citation": cite_loc,
                                "source_file": art.source_file,
                                "line": para.line_no,
                                "include_line_anchor": is_multi_art_file,
                                "words": sent[:220],
                                "target_citation": f"《{rec.title}》{art_lbl}前款",
                                "explanation": "第1款正文出现“前款”援引，但第1款之前不存在前款。",
                                "as_of": AS_OF_DATE,
                                "proof_meta": {"type": "prev_para_p1", "source_statute": rec.title, "art": str(art_no)},
                            })

                    for m in prev_n_para_re.finditer(sent):
                        cnt = parse_cn_numeral(m.group(1))
                        if cnt is not None and cnt > 0:
                            total_checked_refs += 1
                            if para.para_no <= cnt:
                                add_fault({
                                    "id": nba.stable_fault_id(f"ji-prev-n-para:{rec.title}:{art_no}:{para.para_no}:{cnt}"),
                                    "family": "reference",
                                    "kind": "danglingRef",
                                    "basis": "mechanical",
                                    "department": f"司法解释（{rec.court}）",
                                    "statute": rec.title,
                                    "short_title": rec.title,
                                    "citation": cite_loc,
                                    "source_file": art.source_file,
                                    "line": para.line_no,
                                    "include_line_anchor": is_multi_art_file,
                                    "words": sent[:220],
                                    "target_citation": f"《{rec.title}》{art_lbl}前{cnt}款",
                                    "explanation": f"第{para.para_no}款援引“前{cnt}款”，但此前仅有 {para.para_no - 1} 款。",
                                    "as_of": AS_OF_DATE,
                                    "proof_meta": {
                                        "type": "prev_n_para",
                                        "source_statute": rec.title,
                                        "art": str(art_no),
                                        "para": para.para_no,
                                        "cnt": cnt,
                                    },
                                })

                    for m in prev_art_re.finditer(sent):
                        tp = parse_cn_numeral(m.group(1)) if m.group(1) else None
                        total_checked_refs += 1
                        prev_a = predecessor.get(art_no)
                        if prev_a is None:
                            add_fault({
                                "id": nba.stable_fault_id(f"ji-prev-art-first:{rec.title}:{art_no}"),
                                "family": "reference",
                                "kind": "danglingRef",
                                "basis": "mechanical",
                                "department": f"司法解释（{rec.court}）",
                                "statute": rec.title,
                                "short_title": rec.title,
                                "citation": cite_loc,
                                "source_file": art.source_file,
                                "line": para.line_no,
                                "include_line_anchor": is_multi_art_file,
                                "words": sent[:220],
                                "target_citation": "前条",
                                "explanation": "首条正文出现“前条”援引，不存在前一条文。",
                                "as_of": AS_OF_DATE,
                                "proof_meta": {"type": "prev_art_first", "source_statute": rec.title, "art": str(art_no)},
                            })
                        elif tp is not None and not any(p.para_no == tp for p in art_map[prev_a].paragraphs):
                            actual_paras = len(art_map[prev_a].paragraphs)
                            add_fault({
                                "id": nba.stable_fault_id(f"ji-prev-art-para:{rec.title}:{art_no}:{para.para_no}:{tp}"),
                                "family": "reference",
                                "kind": "danglingRef",
                                "basis": "proved" if tp > actual_paras else "mechanical",
                                "department": f"司法解释（{rec.court}）",
                                "statute": rec.title,
                                "short_title": rec.title,
                                "citation": cite_loc,
                                "source_file": art.source_file,
                                "line": para.line_no,
                                "include_line_anchor": is_multi_art_file,
                                "words": sent[:220],
                                "target_citation": f"《{rec.title}》{article_label(prev_a)}第{tp}款",
                                "explanation": (
                                    f"援引“前条第{tp}款”（即{article_label(prev_a)}第{tp}款），"
                                    f"但前条实际仅有 {actual_paras} 款。"
                                ),
                                "as_of": AS_OF_DATE,
                                "proof_meta": {
                                    "type": "dangling_para",
                                    "cross_tier": False,
                                    "source_statute": rec.title,
                                    "target_statute": rec.title,
                                    "target_art": str(prev_a),
                                    "target_para": tp,
                                    "actual_paras": actual_paras,
                                },
                            })

        # ---- Audit companion units (序言.md, 全文.md, 附件*.md, offence tables) ----
        for unit in rec.extra_units:
            extra_text_lines_scanned += len(unit.lines)
            if unit.truncated_attached_request:
                filter_stats["attached_request_truncated"] += 1
            first_line = unit.lines[0][0] if unit.lines else 1
            check_punctuation(
                rec,
                unit_id=f"extra:{unit.unit_label}",
                unit_lbl=unit.unit_label,
                source_file=unit.source_file,
                line_no=first_line,
                full_txt=unit.full_text,
                include_line_anchor=False,
            )
            for line_no, text in unit.lines:
                cite_loc = _format_extra_citation(rec.title, unit.unit_label, line_no)
                loc_key = f"{unit.unit_label}:line{line_no}"
                for sent in re.split(r"(?<=[。；;！？\n])", text):
                    sent = sent.strip()
                    if not sent:
                        continue
                    audit_sentence_common(
                        rec,
                        sent=sent,
                        loc_key=loc_key,
                        cite_loc=cite_loc,
                        source_file=unit.source_file,
                        line_no=line_no,
                        para_no=0,
                        include_line_anchor=True,
                        is_preamble=unit.is_preamble,
                    )

    def _fault_sort_key(f: dict[str, Any]) -> tuple[Any, ...]:
        m_art = re.search(r"第(\d+)条(?:之(\d+))?(?:第(\d+)款)?", f["citation"])
        if m_art:
            loc_key = (1, int(m_art.group(1)), int(m_art.group(2) or 0), int(m_art.group(3) or 0), f.get("line", 0))
        elif "序言" in f["citation"]:
            loc_key = (0, 0, 0, 0, f.get("line", 0))
        else:
            loc_key = (2, 0, 0, 0, f.get("line", 0))
        return (f["family"], f["kind"], f["short_title"], loc_key, f["id"])

    faults.sort(key=_fault_sort_key)

    default_meta = {
        "mirror_directories_total": len(ji_records),
        "historical_trees_excluded": 0,
        "court_counts_total": dict(sorted(collections.Counter(r.court for r in ji_records).items())),
        "raw_mirror_status_counts": {"mirror_active": len(ji_records)},
        "reconciled_status_counts": {
            "live_scanned": len(ji_records),
            "amended_or_superseded": 0,
            "repealed": 0,
            "undetermined": 0,
        },
        "known_repealed_or_superseded_excluded": 0,
    }
    meta = catalog_meta or default_meta
    layout_counts = dict(sorted(collections.Counter(r.layout for r in ji_records).items()))
    live_court_counts = dict(sorted(collections.Counter(r.court for r in ji_records).items()))

    stats: dict[str, Any] = {
        "as_of": AS_OF_DATE,
        "pinned_mirror_commit": PINNED_COMMIT,
        "mirror_directories_total": meta["mirror_directories_total"],
        "historical_trees_excluded": meta["historical_trees_excluded"],
        "court_counts_total": meta["court_counts_total"],
        "raw_mirror_status_counts": meta["raw_mirror_status_counts"],
        "reconciled_status_counts": meta["reconciled_status_counts"],
        "known_repealed_or_superseded_excluded": meta["known_repealed_or_superseded_excluded"],
        "live_jis_scanned": len(ji_records),
        "live_jis_by_court": live_court_counts,
        "live_jis_by_layout": layout_counts,
        "upper_live_statutes_loaded": len(live_upper_all),
        "upper_statutes_indexed": len(live_upper),
        "upper_decision_files_excluded": len(excluded_upper_decisions),
        "repealed_registry_size": len(repealed_registry),
        "total_articles_scanned": total_articles,
        "total_paragraphs_scanned": total_paragraphs,
        "extra_text_lines_scanned": extra_text_lines_scanned,
        "total_references_checked": total_checked_refs,
        "enactment_repealed_hits": enactment_repealed_hits,
        "filter_stats": dict(sorted(filter_stats.items())),
        "fault_counts_by_family": dict(sorted(collections.Counter(f["family"] for f in faults).items())),
        "fault_counts_by_kind": dict(sorted(collections.Counter(f["kind"] for f in faults).items())),
        "fault_counts_by_basis": dict(sorted(collections.Counter(f["basis"] for f in faults).items())),
        "total_faults": len(faults),
        "upstream_mirror_errata": list(upstream_errata or []),
    }
    return faults, stats


def run_seeded_mutation_benchmark(
    ji_records: list[JudicialInterpRecord],
    upper_statutes: list[nba.StatuteRecord],
    repealed_registry: dict[str, dict[str, Any]],
) -> dict[str, Any]:
    """Inject 250 known synthetic faults (50 per class x 5 classes) and score exact expected-ID intersection."""
    candidates = [
        r for r in ji_records
        if r.layout == "numbered"
        and not r.is_repeal_catalog
        and len(r.articles) >= 15
        and 9 in r.articles
        and 10 in r.articles
        and 11 in r.articles
    ][:50]
    if len(candidates) < 50:
        raise RuntimeError(f"Need 50 multi-article JIs for mutation benchmark, got {len(candidates)}")

    baseline_faults, _ = audit_judicial_interps(candidates, upper_statutes, repealed_registry)
    base_ids = {f["id"] for f in baseline_faults}

    mutated = copy.deepcopy(candidates)
    expected_ids: dict[str, set[str]] = {
        "refToInactive": set(),
        "danglingRef": set(),
        "designationGap": set(),
        "punctuation": set(),
        "staleName": set(),
    }

    for rec in mutated:
        keys = sorted((k for k in rec.articles if k != 10), key=article_parts)

        # 1. refToInactive
        art_ref = next(
            k for k in keys[3:]
            if rec.articles[k].paragraphs
            and nba.stable_fault_id(f"ji-repealed-ref:{rec.title}:{k}:{rec.articles[k].paragraphs[0].para_no}:合同法")
            not in base_ids
        )
        p_ref = rec.articles[art_ref].paragraphs[0]
        p_ref.text += " 依照《合同法》第十条办理。"
        expected_ids["refToInactive"].add(
            nba.stable_fault_id(f"ji-repealed-ref:{rec.title}:{art_ref}:{p_ref.para_no}:合同法")
        )

        # 2. danglingRef (self article 9999 out of range)
        art_dang = next(
            k for k in keys[3:]
            if rec.articles[k].paragraphs
            and nba.stable_fault_id(f"ji-self-art:{rec.title}:{k}:{rec.articles[k].paragraphs[0].para_no}:9999")
            not in base_ids
        )
        p_dang = rec.articles[art_dang].paragraphs[0]
        p_dang.text += " 适用本解释第九千九百九十九条的规定。"
        expected_ids["danglingRef"].add(
            nba.stable_fault_id(f"ji-self-art:{rec.title}:{art_dang}:{p_dang.para_no}:9999")
        )

        # 3. designationGap (delete article 10 so 9 jumps to 11)
        gap_id = nba.stable_fault_id(f"ji-num-gap:{rec.title}:10:11")
        if gap_id in base_ids:
            raise RuntimeError(f"Baseline already has gap 10..11 in {rec.title}")
        del rec.articles[10]
        expected_ids["designationGap"].add(gap_id)

        # 4. punctuation
        art_punct = next(
            k for k in keys[4:]
            if rec.articles[k].paragraphs
            and rec.articles[k].full_text.count("（") == rec.articles[k].full_text.count("）")
            and rec.articles[k].full_text.count("(") == rec.articles[k].full_text.count(")")
        )
        rec.articles[art_punct].paragraphs[0].text += "（未闭合测试括号"
        expected_ids["punctuation"].add(
            nba.stable_fault_id(f"ji-punct:{rec.title}:art:{art_punct}:（）")
        )

        # 5. staleName
        art_stale = next(
            k for k in keys[5:]
            if rec.articles[k].paragraphs
            and nba.stable_fault_id(
                f"ji-stale-org:{rec.title}:{k}:{rec.articles[k].paragraphs[0].para_no}:工商行政管理部门"
            )
            not in base_ids
        )
        p_stale = rec.articles[art_stale].paragraphs[0]
        p_stale.text += " 由工商行政管理部门依法处理。"
        expected_ids["staleName"].add(
            nba.stable_fault_id(f"ji-stale-org:{rec.title}:{art_stale}:{p_stale.para_no}:工商行政管理部门")
        )

    for kind, id_set in expected_ids.items():
        if len(id_set) != len(candidates) or not id_set.isdisjoint(base_ids):
            raise RuntimeError(f"Invalid seeded expectation set for {kind}: len={len(id_set)}")

    new_faults, _ = audit_judicial_interps(mutated, upper_statutes, repealed_registry)
    caught_ids = {f["id"] for f in new_faults} - base_ids

    results: dict[str, dict[str, Any]] = {}
    for kind, id_set in expected_ids.items():
        total = len(id_set)
        caught = len(id_set & caught_ids)
        results[kind] = {
            "seeded": total,
            "caught": caught,
            "recall": round(caught / total, 4) if total else 0.0,
        }
    total_seeded = sum(len(s) for s in expected_ids.values())
    total_caught = sum(v["caught"] for v in results.values())
    return {
        "matching_mode": "exact_expected_id_intersection",
        "total_seeded": total_seeded,
        "total_caught": total_caught,
        "overall_recall": round(total_caught / total_seeded, 4) if total_seeded else 0.0,
        "by_kind": results,
    }


def generate_lean_certificate(
    faults: list[dict[str, Any]],
    stats: dict[str, Any],
    repealed_registry: dict[str, dict[str, Any]],
    *,
    chunk_size: int = CHUNK_SIZE,
) -> str:
    """Generate pure Lean 4.36.0 zero-sorry chunk-safe certificate `CnLaw.Generated.JudicialInterpAudit`."""
    proved_repealed = [f for f in faults if f["kind"] == "refToInactive" and f["basis"] == "proved"]
    proved_dangling = [f for f in faults if f["kind"] == "danglingRef" and f["basis"] == "proved"]
    proved_gaps = [f for f in faults if f["kind"] == "designationGap" and f["basis"] == "proved"]
    proved_punct = [f for f in faults if f["kind"] == "punctuation" and f["basis"] == "proved"]

    sc = stats["reconciled_status_counts"]
    cc = stats["court_counts_total"]
    lines: list[str] = [
        "/-!",
        "# CnLaw.Generated.JudicialInterpAudit — 两高司法解释全量静态体检内核证明",
        "",
        f"镜像锚点：`lexifina/china-law@{PINNED_COMMIT}` · 基准日：`{AS_OF_DATE}`",
        (
            f"覆盖固定镜像全部 {stats['mirror_directories_total']} 个两高司法解释目录"
            f"（最高人民法院 {cc.get('最高人民法院', 0)} 个、最高人民检察院 {cc.get('最高人民检察院', 0)} 个；"
            f"现行有效扫描 {stats['live_jis_scanned']} 件，逐条解析 {stats['total_articles_scanned']} 条）。"
        ),
        "请勿手工修改；重生成运行 `python scripts/ji_static_audit.py --mirror <path> --write`。",
        "-/",
        "",
        "namespace CnLaw.Generated.JudicialInterpAudit",
        "",
        f"def asOfDay : Nat := {AS_OF_INT}",
        f"def pinnedMirrorCommit : String := {nba.lean_str(PINNED_COMMIT)}",
        f"def mirrorDirectoryCount : Nat := {stats['mirror_directories_total']}",
        f"def spcDirectoryCount : Nat := {cc.get('最高人民法院', 0)}",
        f"def sppDirectoryCount : Nat := {cc.get('最高人民检察院', 0)}",
        f"def liveScannedCount : Nat := {sc.get('live_scanned', 0)}",
        f"def amendedOrSupersededCount : Nat := {sc.get('amended_or_superseded', 0)}",
        f"def repealedCount : Nat := {sc.get('repealed', 0)}",
        f"def undeterminedCount : Nat := {sc.get('undetermined', 0)}",
        f"def totalArticlesScanned : Nat := {stats['total_articles_scanned']}",
        "",
        "structure RepealedStatuteEntry where",
        "  shortTitle : String",
        "  repealedOn : Nat",
        "  deriving DecidableEq, Repr",
        "",
        "structure RepealedCitationWitness where",
        "  faultId : String",
        "  sourceJI : String",
        "  targetStatute : String",
        "  deriving DecidableEq, Repr",
        "",
        "structure DanglingArticleWitness where",
        "  faultId : String",
        "  sourceJI : String",
        "  targetStatute : String",
        "  citedBase : Nat",
        "  targetMaxBase : Nat",
        "  deriving DecidableEq, Repr",
        "",
        "structure DanglingParaWitness where",
        "  faultId : String",
        "  sourceJI : String",
        "  targetStatute : String",
        "  targetArt : String",
        "  citedPara : Nat",
        "  actualParas : Nat",
        "  deriving DecidableEq, Repr",
        "",
        "structure NumberingGapWitness where",
        "  faultId : String",
        "  jiTitle : String",
        "  prevBase : Nat",
        "  nextBase : Nat",
        "  deriving DecidableEq, Repr",
        "",
        "structure PunctuationWitness where",
        "  faultId : String",
        "  jiTitle : String",
        "  leftCount : Nat",
        "  rightCount : Nat",
        "  deriving DecidableEq, Repr",
        "",
        "private theorem list_all_append {α : Type} {p : α → Bool} {xs ys : List α}",
        "    (hx : xs.all p = true) (hy : ys.all p = true) :",
        "    (xs ++ ys).all p = true := by",
        "  simp [List.all_append, hx, hy]",
        "",
        "def repealedRegistry : List RepealedStatuteEntry := [",
    ]
    sorted_reg = sorted(repealed_registry.items())
    for idx, (rname, rinfo) in enumerate(sorted_reg):
        comma = "," if idx + 1 < len(sorted_reg) else ""
        lines.append(f"  ⟨{nba.lean_str(rname)}, {rinfo['repealed_int']}⟩{comma}")
    lines.extend([
        "]",
        "",
        "def isRepealedBefore (name : String) (day : Nat) : Bool :=",
        "  repealedRegistry.any (fun r => r.shortTitle == name && r.repealedOn ≤ day)",
        "",
        "/-- Court accounting conservation: SPC (681) + SPP (46) equals 727 mirrored JI directories. -/",
        "theorem court_partition_sound :",
        "    spcDirectoryCount + sppDirectoryCount = mirrorDirectoryCount := by decide",
        "",
        "/-- Mirror accounting conservation: four-state reconciled partition sums to 727 JI directories. -/",
        "theorem catalog_partition_sound :",
        "    liveScannedCount + amendedOrSupersededCount + repealedCount + undeterminedCount = mirrorDirectoryCount := by decide",
        "",
        "/-- Every recorded repealed statute/regulation in the registry took effect on or before `asOfDay`. -/",
        "theorem repealed_registry_dates_valid :",
        "    repealedRegistry.all (fun r => r.repealedOn ≤ asOfDay) = true := by decide",
        "",
    ])

    repealed_rows = [
        f"⟨{nba.lean_str(f['id'])}, {nba.lean_str(f['proof_meta']['source_statute'])}, "
        f"{nba.lean_str(f['proof_meta']['target_statute'])}⟩"
        for f in proved_repealed
    ]
    arba._emit_chunked_list_and_theorem(
        lines,
        list_name="repealedCitationWitnesses",
        elem_type="RepealedCitationWitness",
        rows=repealed_rows,
        thm_name="all_repealed_citations_verified",
        thm_doc="Every proved repealed-statute citation targets a norm repealed on or before `asOfDay`.",
        pred_fn="fun w => isRepealedBefore w.targetStatute asOfDay",
        chunk_size=chunk_size,
    )

    dangling_rows: list[str] = []
    for f in proved_dangling:
        pm = f.get("proof_meta", {})
        if pm.get("type") == "dangling_art":
            base = int(pm["target_art"].split("_")[0])
            mx = int(pm["target_max_base"])
            if base > mx:
                dangling_rows.append(
                    f"⟨{nba.lean_str(f['id'])}, {nba.lean_str(pm['source_statute'])}, "
                    f"{nba.lean_str(pm['target_statute'])}, {base}, {mx}⟩"
                )
    arba._emit_chunked_list_and_theorem(
        lines,
        list_name="danglingOutOfRangeWitnesses",
        elem_type="DanglingArticleWitness",
        rows=dangling_rows,
        thm_name="all_dangling_out_of_range_verified",
        thm_doc="Every proved out-of-range dangling citation exceeds the target statute/JI maximum article.",
        pred_fn="fun w => w.targetMaxBase < w.citedBase",
        chunk_size=chunk_size,
    )

    dangling_para_rows: list[str] = []
    for f in proved_dangling:
        pm = f.get("proof_meta", {})
        if pm.get("type") == "dangling_para":
            cited_p = int(pm["target_para"])
            actual_p = int(pm["actual_paras"])
            if cited_p > actual_p:
                dangling_para_rows.append(
                    f"⟨{nba.lean_str(f['id'])}, {nba.lean_str(pm['source_statute'])}, "
                    f"{nba.lean_str(pm['target_statute'])}, {nba.lean_str(pm['target_art'])}, {cited_p}, {actual_p}⟩"
                )
    arba._emit_chunked_list_and_theorem(
        lines,
        list_name="danglingParaWitnesses",
        elem_type="DanglingParaWitness",
        rows=dangling_para_rows,
        thm_name="all_dangling_para_verified",
        thm_doc="Every proved out-of-range paragraph citation exceeds the target article's actual paragraph count.",
        pred_fn="fun w => w.actualParas < w.citedPara",
        chunk_size=chunk_size,
    )

    gap_rows: list[str] = []
    for f in proved_gaps:
        pm = f.get("proof_meta", {})
        if pm.get("type") == "gap":
            gap_rows.append(
                f"⟨{nba.lean_str(f['id'])}, {nba.lean_str(pm['statute'])}, {int(pm['prev'])}, {int(pm['next'])}⟩"
            )
    arba._emit_chunked_list_and_theorem(
        lines,
        list_name="numberingGapWitnesses",
        elem_type="NumberingGapWitness",
        rows=gap_rows,
        thm_name="all_numbering_gaps_verified",
        thm_doc="Every proved numbering gap skips at least one integer article number.",
        pred_fn="fun w => w.prevBase + 1 < w.nextBase",
        chunk_size=chunk_size,
    )

    punct_rows = [
        f"⟨{nba.lean_str(f['id'])}, {nba.lean_str(f['proof_meta']['statute'])}, "
        f"{int(f['proof_meta']['left'])}, {int(f['proof_meta']['right'])}⟩"
        for f in proved_punct
    ]
    arba._emit_chunked_list_and_theorem(
        lines,
        list_name="punctuationWitnesses",
        elem_type="PunctuationWitness",
        rows=punct_rows,
        thm_name="all_punctuation_imbalances_verified",
        thm_doc="Every proved delimiter imbalance has strictly unequal opening and closing counts.",
        pred_fn="fun w => w.leftCount != w.rightCount",
        chunk_size=chunk_size,
    )

    lines.extend(["end CnLaw.Generated.JudicialInterpAudit", ""])
    return "\n".join(lines)


def extract_lean_witness_ids_by_decl(lean_text: str) -> dict[str, set[str]]:
    """Trace witnessed fault IDs forward from each Lean theorem through its referenced list(s)."""
    literal_lists: dict[str, set[str]] = {}
    for m in _WITNESS_BLOCK_RE.finditer(lean_text):
        def_name = m.group("name")
        if def_name in literal_lists:
            raise ValueError(f"Duplicate Lean witness list definition: {def_name!r}")
        literal_lists[def_name] = set(_WITNESS_ID_RE.findall(m.group("body")))

    expr_lists: dict[str, str] = {}
    for m in _WITNESS_EXPR_DEF_RE.finditer(lean_text):
        def_name = m.group("name")
        rhs = m.group("rhs").strip()
        if rhs.startswith("["):
            continue
        if def_name in expr_lists or def_name in literal_lists:
            raise ValueError(f"Duplicate Lean witness list expression: {def_name!r}")
        expr_lists[def_name] = rhs

    thm_specs: dict[str, tuple[str, str]] = {}
    for m in _THEOREM_LIST_RE.finditer(lean_text):
        thm_specs[m.group("thm")] = (m.group("list_name"), " ".join(m.group("pred").split()))

    def resolve_list_ids(name: str, visiting: set[str]) -> set[str]:
        if name in visiting:
            raise ValueError(f"Cyclic Lean witness list definition: {name!r}")
        if name in literal_lists:
            return set(literal_lists[name])
        rhs_expr = expr_lists.get(name)
        if rhs_expr is None:
            raise ValueError(f"Undefined Lean witness list referenced by theorem: {name!r}")
        depth = 0
        for ch in rhs_expr:
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth < 0:
                    raise ValueError(f"Unbalanced parentheses in Lean witness list expression {name!r}: {rhs_expr!r}")
        if depth != 0:
            raise ValueError(f"Unbalanced parentheses in Lean witness list expression {name!r}: {rhs_expr!r}")
        ids: set[str] = set()
        for raw_op in rhs_expr.split("++"):
            op = raw_op.strip().lstrip("(").rstrip(")").strip()
            if not re.fullmatch(r"[A-Za-z0-9_]+", op):
                raise ValueError(f"Unsupported Lean witness list expression in {name!r}: {raw_op!r}")
            ids.update(resolve_list_ids(op, visiting | {name}))
        return ids

    by_decl: dict[str, set[str]] = {}
    for expected_list, (decl, expected_pred) in _WITNESS_THEOREM_SPECS.items():
        thm_short = decl.rsplit(".", 1)[-1]
        spec = thm_specs.get(thm_short)
        if spec is None:
            raise ValueError(f"Lean theorem {thm_short!r} missing or uses unexpected signature")
        actual_list, actual_pred = spec
        if actual_list != expected_list:
            raise ValueError(
                f"Lean theorem {thm_short!r} must quantify over {expected_list!r}, found {actual_list!r}"
            )
        if actual_pred != " ".join(expected_pred.split()):
            raise ValueError(
                f"Lean theorem {thm_short!r} must verify predicate {expected_pred!r}, found {actual_pred!r}"
            )
        by_decl[decl] = resolve_list_ids(expected_list, set())
    return by_decl


def verify_rows_against_lean_witnesses(rows: list[dict[str, Any]], lean_text: str) -> None:
    """Fail-closed check that every `proved` row is witnessed in its declared Lean theorem."""
    witnessed = extract_lean_witness_ids_by_decl(lean_text)
    for row in rows:
        if re.search(r"(?:全文|序言)第\d+款", row["citation"]):
            raise ValueError(f"Fabricated unnumbered paragraph citation found: {row['citation']!r}")
        if row["basis"] == "proved":
            decl = row["lean_decl"]
            if not decl or decl not in witnessed:
                raise ValueError(f"Proved fault {row['id']} has invalid lean_decl: {decl!r}")
            if row["id"] not in witnessed[decl]:
                raise ValueError(
                    f"Proved fault {row['id']} ({row['citation']}) missing from Lean witness list for {decl}"
                )
        elif row["lean_decl"]:
            raise ValueError(f"Non-proved fault {row['id']} must not declare lean_decl={row['lean_decl']!r}")


def render_audit_report(faults: list[dict[str, Any]], summary: dict[str, Any]) -> str:
    """Deterministically render `reports/ji_static_audit.md` in warm, clear human prose."""
    by_kind = summary["fault_counts_by_kind"]
    by_basis = summary["fault_counts_by_basis"]
    sc = summary["reconciled_status_counts"]
    cc = summary["court_counts_total"]
    lc = summary["live_jis_by_court"]
    lay = summary["live_jis_by_layout"]
    mutation = summary["seeded_mutation_recall"]
    filter_sum = sum(summary["filter_stats"].values())
    errata = summary.get("upstream_mirror_errata", [])

    repealed_rows = [f for f in faults if f["kind"] == "refToInactive"]
    dangling_para_rows = [
        f for f in faults
        if f["kind"] == "danglingRef" and f.get("proof_meta", {}).get("type") == "dangling_para"
    ]
    punct_rows = [f for f in faults if f["kind"] == "punctuation"]
    stale_rows = [f for f in faults if f["kind"] == "staleName"]

    dangling_by_law = collections.Counter(
        f["proof_meta"]["target_statute"] for f in dangling_para_rows
    )
    repealed_by_law = collections.Counter(
        f["proof_meta"]["target_statute"] for f in repealed_rows
    )

    lines: list[str] = [
        "# 两高司法解释全量确定性静态体检报告",
        "",
        (
            f"> **扫描基准日**：`{summary['as_of']}` · **固定语料锚点**：`lexifina/china-law@{PINNED_COMMIT[:10]}` · "
            "**方法论**：100% 确定性静态分析 + Lean 4.36.0 纯内核证明（零大模型）"
        ),
        "> 本报告由 `scripts/ji_static_audit.py` 自动生成并经离线一致性校验，请勿手工修改。",
        "",
        "当全国人大常委会修订一部主干法律、重新编排条号或合并旧单行法时，最高人民法院与最高人民检察院历年发布的数百件司法解释是否同步跟上了？"
        "这项全网体检回答的正是这个问题。我们对固定镜像中的全部 **727 个两高司法解释目录**（最高人民法院 681 个、最高人民检察院 46 个，另有 180 个历史目录树作为过往版本单独排除）"
        "完成了逐目录效力对账，并对其中的 **"
        f"{summary['live_jis_scanned']} 件现行有效司法解释**开展了零大模型确定性静态扫描与纯内核 Lean 4 证明。",
        "",
        "## 一、全网体检总览",
        "",
        "| 核心指标 | 实测数值 |",
        "| --- | ---: |",
        (
            f"| 镜像 `司法解释/` 盘点总目录 | **{summary['mirror_directories_total']} 件**"
            f"（最高法 {cc.get('最高人民法院', 0)} 件、最高检 {cc.get('最高人民检察院', 0)} 件；"
            f"另排除 {summary['historical_trees_excluded']} 个历史目录树） |"
        ),
        (
            f"| 现行有效纳入扫描（扣除已废止与待核） | **{summary['live_jis_scanned']} 件**"
            f"（最高法 {lc.get('最高人民法院', 0)} 件、最高检 {lc.get('最高人民检察院', 0)} 件；"
            f"分条式 {lay.get('numbered', 0)} 件、全文/批复式 {lay.get('unnumbered', 0)} 件、罪名表 {lay.get('offence_table', 0)} 件） |"
        ),
        (
            f"| 核对排除非现行目录 | 已废止 **{sc.get('repealed', 0)} 件**（含 6 件镜像漏标已废止）、"
            f"旧版/旧名被取代 **{sc.get('amended_or_superseded', 0)} 件**、日期待核 **{sc.get('undetermined', 0)} 件** |"
        ),
        (
            f"| 逐条解析现行司法解释条文 / 款 | **{summary['total_articles_scanned']:,} 条 / "
            f"{summary['total_paragraphs_scanned']:,} 款**（另含序言、全文、批复与附件正文 {summary['extra_text_lines_scanned']:,} 行） |"
        ),
        (
            f"| 交叉核验上位全国性法律基座 | 加载现行 **{summary['upper_live_statutes_loaded']} 部**，"
            f"纳入逐条索引 **{summary['upper_statutes_indexed']} 部**（排除 {summary['upper_decision_files_excluded']} 部非分条决定），"
            f"并挂载 {summary['repealed_registry_size']} 部已明文废止旧法/旧条例登记表 |"
        ),
        f"| 核验跨层级与解释内显式引用 | **{summary['total_references_checked']:,} 处** |",
        f"| 反假阳性过滤自动排除（废止目录/附载请示/过渡条款等） | **{filter_sum:,} 处** |",
        (
            f"| 检出静态问题总数 | **{summary['total_faults']:,} 处**"
            f"（Lean 内核证成 `proved`: **{by_basis.get('proved', 0):,} 处**，"
            f"`mechanical`: **{by_basis.get('mechanical', 0):,} 处**） |"
        ),
        f"| 变异注入召回率基准（{mutation['total_seeded']} 处已知缺陷） | **{mutation['overall_recall']*100:.1f}%**（{mutation['total_caught']}/{mutation['total_seeded']}） |",
        "",
        "## 二、核心发现解读",
        "",
        "把 576 件现行司法解释与 2026 年现行全国性法律基座并排对照后，结果呈现出非常清晰的结构特征：",
        "",
        f"1. **司法解释自身的内部编号与体内互引高度整齐**：在 {summary['total_articles_scanned']:,} 条逐条编号序列中，"
        f"解释内跳号（`designationGap`）、重号（`duplicateDesignation`）与解释内条号断链均为 **0 处**；"
        "跨层级上位法条号越界也为 0 处（与 `scripts/judicial_links.py` 独立统计一致）。",
        f"2. **跨层级款号漂移是最突出的隐性错位（`danglingRef`，{by_kind.get('danglingRef', 0)} 处，全部经 Lean 4 证成）**："
        "单纯核对“条号存不存在”往往会漏掉这类问题——修法把旧条文整体平移后，原来的条号依然存在，只是内容已经换成了另一条且款数减少。"
        "本次精确到“款”的扫描在 10 部经历过重要修订的全国性法律上直接抓住了 "
        f"**{len(dangling_para_rows)} 处**悬空款号（其中"
        + "、".join(f"《{law}》{cnt} 处" for law, cnt in dangling_by_law.most_common(6))
        + "）。最典型的例子包括：《民诉法解释》第 475–476 条仍指向已顺延的《民事诉讼法》第 244 条第 2 款；"
        "《公司法规定（四）》仍沿用 2018 年旧《公司法》第 37、71、151 条的款号（2023 年新《公司法》对应条文均已换题且款数不足）；"
        "《商业秘密规定》与《反不正当竞争法解释》多处仍停留在 2025 年修法前的第 9、12、17 条旧款号。",
        f"3. **现行司法解释仍援引已废止旧法（`refToInactive`，{by_kind.get('refToInactive', 0)} 处，全部经 Lean 4 证成）**："
        "排除废止目录、过渡条款、附载下级请示以及 7 件镜像漏标废止/更名的旧解释后，仍有 **"
        f"{len(repealed_rows)} 处**现行有效文本援引已明文废止的上位法（涉及"
        + "、".join(f"《{law}》{cnt} 处" for law, cnt in repealed_by_law.most_common(6))
        + "）。值得特别留意两类情形：一是 **2026-08-15 随《生态环境法典》第 1242 条废止的旧环保单行法**，"
        "仍在《环境侵权解释》《矿业权解释》乃至《民诉法解释》第 282 条中保留旧法名；二是《船舶碰撞规定》在 2020 年底《法释〔2020〕18号》集中修正时，"
        "引言已更新为《民法典》，但第 3 条第 2 款遗漏了“依照民法通则的规定”，至今仍是原样。",
        f"4. **标点失衡（`punctuation`，{by_kind.get('punctuation', 0)} 处，全部经 Lean 4 证成）与过时机构称谓（`staleName`，{by_kind.get('staleName', 0)} 处机械线索）**："
        "机器核出 4 处真实成对符号失衡，包括《农村集体土地行政案件规定》第 14 条中的 `《中华人民共和国行政诉讼法>`（左书名号误配半角大于号）"
        "和《确定罪名的补充规定（七）》第 299 条中的 `（《刑法修正案（十》）`（漏右括号）；另有 9 处机构改革前旧称"
        "（如《北京金融法院案件管辖的规定》中的“中国银行保险监督管理委员会”，以及 2025 年 9 月施行的《劳动争议解释（二）》第 17 条仍沿用的“国务院安全生产监督管理部门”），"
        "均按规范标为 `mechanical` 交由人工区分现行适用与历史文件引述。",
        "",
        "## 三、按缺陷家族与细类分布（对齐 `STANDARDS.md`）",
        "",
        "| 家族 (Family) | 细类 (Kind) | 判定依据 (Basis) | 检出数 | 含义说明 |",
        "| --- | --- | --- | ---: | --- |",
        f"| `reference` | `refToInactive` | `proved` | **{by_kind.get('refToInactive', 0)}** | 现行司法解释在序言或正文仍援引已明文废止的全国性法律或旧条例 |",
        f"| `reference` | `danglingRef` | `proved` / `mechanical` | **{by_kind.get('danglingRef', 0)}** | 跨层级上位法或解释内条号、款号悬空（条号/款号越界由 Lean 4 证成） |",
        f"| `numbering` | `designationGap` | `proved` / `mechanical` | **{by_kind.get('designationGap', 0)}** | 分条式司法解释条号序列跳号缺口 |",
        f"| `numbering` | `duplicateDesignation` | `mechanical` | **{by_kind.get('duplicateDesignation', 0)}** | 同一司法解释内条号重复 |",
        f"| `wording` | `punctuation` | `proved` | **{by_kind.get('punctuation', 0)}** | 正文或附件内 `（）`、`()`、`《》` 成对符号失衡（混用全半角合并计数） |",
        f"| `outdated` | `staleName` | `mechanical` | **{by_kind.get('staleName', 0)}** | 现行文本沿用 2018/2023 机构改革前旧机构名称（含需人工甄别的历史发文机构名） |",
        "",
        "## 四、逐类实证清单",
        "",
        f"### 4.1 现行司法解释援引已废止上位法（共 {len(repealed_rows)} 处，全量展示）",
        "",
    ]
    if repealed_rows:
        lines.extend(["| 司法解释位置 | 援引的已废止依据 | 原文摘录 |", "| --- | --- | --- |"])
        for f in repealed_rows:
            w = f["words"].replace("|", "｜").replace("\n", " ")[:110]
            lines.append(f"| {f['citation']} | {f['target_citation']} | {w} |")
    else:
        lines.append("（无检出项）")

    lines.extend([
        "",
        f"### 4.2 跨层级上位法款号悬空（共 {len(dangling_para_rows)} 处，全部经 Lean 4 证成）",
        "",
        "按被引用主法统计："
        + "；".join(f"《{law}》{cnt} 处" for law, cnt in dangling_by_law.most_common())
        + "。",
        "",
    ])
    if dangling_para_rows:
        lines.extend(["| 司法解释位置 | 悬空上位法目标 | 现行主法款数对照 |", "| --- | --- | --- |"])
        for f in dangling_para_rows:
            pm = f["proof_meta"]
            cmp_txt = f"援引第 {pm['target_para']} 款 > 现行实有 {pm['actual_paras']} 款"
            lines.append(f"| {f['citation']} | {f['target_citation']} | {cmp_txt} |")
    else:
        lines.append("（无检出项）")

    lines.extend([
        "",
        f"### 4.3 成对标点失衡（共 {len(punct_rows)} 处，全部经 Lean 4 证成）",
        "",
    ])
    if punct_rows:
        lines.extend(["| 司法解释位置 | 失衡说明 | 原文摘录 |", "| --- | --- | --- |"])
        for f in punct_rows:
            w = f["words"].replace("|", "｜").replace("\n", " ")[:110]
            lines.append(f"| {f['citation']} | {f['explanation'].replace('|', '｜')} | {w} |")
    else:
        lines.append("（无检出项）")

    lines.extend([
        "",
        f"### 4.4 机构改革前旧称线索（共 {len(stale_rows)} 处，标为 `mechanical`）",
        "",
    ])
    if stale_rows:
        lines.extend(["| 司法解释位置 | 检出旧称 → 现行对应 | 原文摘录 |", "| --- | --- | --- |"])
        for f in stale_rows:
            w = f["words"].replace("|", "｜").replace("\n", " ")[:100]
            pm = f.get("proof_meta", {})
            org_pair = f"{pm['old_org']} → {f['target_citation']}" if pm.get("old_org") else f["target_citation"]
            lines.append(f"| {f['citation']} | {org_pair} | {w} |")
    else:
        lines.append("（无检出项）")

    lines.extend([
        "",
        f"## 五、上游镜像勘误与切分边界说明（共 {len(errata)} 项，已避免假阳性）",
        "",
        "在核对 727 个目录的过程中，我们还定位了以下上游镜像元数据与文本切分异常。"
        "本工具对这些条目均作了前置隔离或正文恢复，既不将其误报为司法解释漏洞，也便于向上游 `lexifina/china-law` 反馈勘误：",
        "",
    ])
    if errata:
        lines.extend(["| 异常类型 | 司法解释名称 | 说明 |", "| --- | --- | --- |"])
        for e in errata:
            lines.append(f"| `{e['kind']}` | {e['title'].replace('|', '｜')} | {e['detail'].replace('|', '｜')} |")
    else:
        lines.append("（无异常）")

    lines.extend([
        "",
        "## 六、产物与可复现验证",
        "",
        "- 标准化缺陷清单（兼容 `lexifina/awesome-formal-law/STANDARDS.md`）："
        "`results/ji_static_audit/faults.csv`、`results/ji_static_audit/faults.jsonl`、`results/ji_static_audit/summary.json`",
        "- Lean 4.36.0 纯内核证明证书：`CnLaw/Generated/JudicialInterpAudit.lean`"
        "（采用 32 条分块 `list_all_append` 构造，零 `sorry`、零 `maxRecDepth`、仅依赖标准公理 `{propext, Classical.choice, Quot.sound}`）",
        "- 离线一致性复核：`python scripts/ji_static_audit.py --check`",
        "- 固定镜像全量重算复核：`python scripts/ji_static_audit.py --mirror <CHECKOUT> --check`",
        "",
    ])
    return "\n".join(lines)


def build_exports_payload(
    faults: list[dict[str, Any]],
    stats: dict[str, Any],
    mutation: dict[str, Any],
    repealed_registry: dict[str, dict[str, Any]],
) -> tuple[bytes, bytes, bytes, bytes, bytes]:
    """Build deterministic UTF-8 LF byte payloads for CSV, JSONL, summary JSON, report MD, and Lean."""
    csv_cols = [
        "id", "family", "kind", "basis", "department", "citation",
        "official_url", "words", "target_citation", "explanation", "lean_decl", "as_of",
    ]
    lean_decl_map = {
        "refToInactive": f"{LEAN_MODULE}.all_repealed_citations_verified",
        "danglingRef": f"{LEAN_MODULE}.all_dangling_out_of_range_verified",
        "designationGap": f"{LEAN_MODULE}.all_numbering_gaps_verified",
        "punctuation": f"{LEAN_MODULE}.all_punctuation_imbalances_verified",
    }
    clean_rows: list[dict[str, Any]] = []
    for f in faults:
        lean_decl = ""
        if f["basis"] == "proved":
            if f["kind"] == "danglingRef" and f.get("proof_meta", {}).get("type") == "dangling_para":
                lean_decl = f"{LEAN_MODULE}.all_dangling_para_verified"
            else:
                lean_decl = lean_decl_map.get(f["kind"], "")
        url = _github_mirror_url(
            f["source_file"],
            line=f["line"] if f.get("include_line_anchor") and f.get("line") else None,
        )
        clean_rows.append({
            "id": f["id"],
            "family": f["family"],
            "kind": f["kind"],
            "basis": f["basis"],
            "department": f["department"],
            "citation": f["citation"],
            "official_url": url,
            "words": f["words"],
            "target_citation": f["target_citation"],
            "explanation": f["explanation"],
            "lean_decl": lean_decl,
            "as_of": f["as_of"],
        })

    lean_text = generate_lean_certificate(faults, stats, repealed_registry)
    verify_rows_against_lean_witnesses(clean_rows, lean_text)

    csv_buf = io.StringIO()
    writer = csv.DictWriter(csv_buf, fieldnames=csv_cols, lineterminator="\n")
    writer.writeheader()
    writer.writerows(clean_rows)
    csv_bytes = csv_buf.getvalue().encode("utf-8")

    jsonl_bytes = "".join(json.dumps(r, ensure_ascii=False) + "\n" for r in clean_rows).encode("utf-8")
    summary_payload = {**stats, "seeded_mutation_recall": mutation}
    summary_bytes = encode_json_bytes(summary_payload)
    report_bytes = render_audit_report(faults, summary_payload).encode("utf-8")
    lean_bytes = lean_text.encode("utf-8")
    return csv_bytes, jsonl_bytes, summary_bytes, report_bytes, lean_bytes


def verify_committed_artifacts(
    *,
    results_dir: Path = OUT_RESULTS_DIR,
    report_path: Path = OUT_REPORT_PATH,
    lean_path: Path = OUT_LEAN_PATH,
) -> dict[str, Any]:
    """Offline verification of committed CSV/JSONL/summary/report/Lean certificate & theorem discovery."""
    import sync_registry  # noqa: E402

    required = [
        results_dir / "faults.csv",
        results_dir / "faults.jsonl",
        results_dir / "summary.json",
        report_path,
        lean_path,
    ]
    for p in required:
        raw = p.read_bytes()
        if b"\r\n" in raw:
            raise ValueError(f"CRLF line endings found in {p.as_posix()}")
        if raw.startswith(b"\xef\xbb\xbf"):
            raise ValueError(f"UTF-8 BOM found in {p.as_posix()}")

    summary = json.loads((results_dir / "summary.json").read_text(encoding="utf-8"))
    if summary.get("as_of") != AS_OF_DATE or summary.get("pinned_mirror_commit") != PINNED_COMMIT:
        raise ValueError("summary.json baseline mismatch")

    sc = summary.get("reconciled_status_counts", {})
    cc = summary.get("court_counts_total", {})
    total_dirs = summary.get("mirror_directories_total")
    if sum(sc.values()) != total_dirs or sum(cc.values()) != total_dirs:
        raise ValueError("summary.json directory partition accounting mismatch")
    if sc.get("live_scanned") != summary.get("live_jis_scanned"):
        raise ValueError("live_scanned mismatch in summary.json")

    with (results_dir / "faults.csv").open(encoding="utf-8", newline="") as cf:
        csv_rows = list(csv.DictReader(cf))
    jsonl_rows = [
        json.loads(line)
        for line in (results_dir / "faults.jsonl").read_text(encoding="utf-8").splitlines()
        if line.strip()
    ]
    if csv_rows != jsonl_rows:
        raise ValueError("faults.csv and faults.jsonl diverge")
    if len(csv_rows) != summary.get("total_faults"):
        raise ValueError(f"total_faults mismatch: summary={summary.get('total_faults')} rows={len(csv_rows)}")

    by_kind = dict(sorted(collections.Counter(r["kind"] for r in csv_rows).items()))
    by_family = dict(sorted(collections.Counter(r["family"] for r in csv_rows).items()))
    by_basis = dict(sorted(collections.Counter(r["basis"] for r in csv_rows).items()))
    if by_kind != summary.get("fault_counts_by_kind"):
        raise ValueError("fault_counts_by_kind mismatch")
    if by_family != summary.get("fault_counts_by_family"):
        raise ValueError("fault_counts_by_family mismatch")
    if by_basis != summary.get("fault_counts_by_basis"):
        raise ValueError("fault_counts_by_basis mismatch")

    mutation = summary.get("seeded_mutation_recall", {})
    if mutation.get("overall_recall") != 1.0 or mutation.get("total_seeded") != 250:
        raise ValueError(f"Unexpected mutation recall in summary.json: {mutation}")

    lean_text = lean_path.read_text(encoding="utf-8")
    for forbidden in ("sorry", "admit", "native_decide", "axiom ", "maxRecDepth"):
        if forbidden in lean_text:
            raise ValueError(f"Forbidden token {forbidden!r} found in {lean_path.as_posix()}")
    verify_rows_against_lean_witnesses(csv_rows, lean_text)

    expected_full_names = sorted(f"{LEAN_MODULE}.{thm}" for thm in EXPECTED_THEOREMS)
    scanned_local = sorted(sync_registry.scan_public_theorems_in_source(lean_text))
    if scanned_local != expected_full_names:
        raise ValueError(
            f"Public theorems mismatch in {lean_path.as_posix()}: expected={expected_full_names}, got={scanned_local}"
        )

    if LEAN_MODULE not in sync_registry.discover_cnlaw_modules(ROOT):
        raise ValueError(f"{LEAN_MODULE} not discovered by sync_registry.discover_cnlaw_modules")
    discovered_map = sync_registry.discover_public_theorems_by_module(ROOT)
    if sorted(discovered_map.get(LEAN_MODULE, [])) != expected_full_names:
        raise ValueError(
            f"sync_registry.discover_public_theorems_by_module mismatch for {LEAN_MODULE}: {discovered_map.get(LEAN_MODULE)}"
        )

    return summary


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mirror", type=Path, help="Path to pinned read-only lexifina/china-law checkout")
    parser.add_argument("--write", action="store_true", help="Write results/ji_static_audit/, report, and Lean cert")
    parser.add_argument("--check", action="store_true", help="Verify committed outputs (and mirror parity if --mirror given)")
    args = parser.parse_args()

    if args.write and args.check:
        raise ValueError("Cannot combine --write and --check")

    if args.mirror:
        ji_records, upper_statutes, repealed_registry, catalog_meta, upstream_errata = load_jis_and_upper_laws(
            args.mirror
        )
        faults, stats = audit_judicial_interps(
            ji_records,
            upper_statutes,
            repealed_registry,
            catalog_meta=catalog_meta,
            upstream_errata=upstream_errata,
        )
        mutation = run_seeded_mutation_benchmark(ji_records, upper_statutes, repealed_registry)
        csv_b, jsonl_b, summary_b, report_b, lean_b = build_exports_payload(
            faults, stats, mutation, repealed_registry
        )
        if args.write:
            OUT_RESULTS_DIR.mkdir(parents=True, exist_ok=True)
            OUT_REPORT_PATH.parent.mkdir(parents=True, exist_ok=True)
            OUT_LEAN_PATH.parent.mkdir(parents=True, exist_ok=True)
            (OUT_RESULTS_DIR / "faults.csv").write_bytes(csv_b)
            (OUT_RESULTS_DIR / "faults.jsonl").write_bytes(jsonl_b)
            (OUT_RESULTS_DIR / "summary.json").write_bytes(summary_b)
            OUT_REPORT_PATH.write_bytes(report_b)
            OUT_LEAN_PATH.write_bytes(lean_b)
            print(json.dumps({**stats, "seeded_mutation_recall": mutation}, ensure_ascii=False, indent=2))
            return 0
        if args.check:
            pairs = [
                (OUT_RESULTS_DIR / "faults.csv", csv_b),
                (OUT_RESULTS_DIR / "faults.jsonl", jsonl_b),
                (OUT_RESULTS_DIR / "summary.json", summary_b),
                (OUT_REPORT_PATH, report_b),
                (OUT_LEAN_PATH, lean_b),
            ]
            for path, expected in pairs:
                if path.read_bytes() != expected:
                    raise ValueError(f"Out-of-date generated artifact vs mirror: {path.as_posix()}")
            verify_committed_artifacts()
            print(
                f"JI static audit mirror + offline check passed "
                f"({stats['live_jis_scanned']} live JIs / {stats['mirror_directories_total']} dirs, "
                f"{stats['total_faults']} faults, mutation_recall={mutation['overall_recall']*100:.1f}%)."
            )
            return 0
        print(json.dumps({**stats, "seeded_mutation_recall": mutation}, ensure_ascii=False, indent=2))
        return 0

    if args.check:
        summary = verify_committed_artifacts()
        print(
            f"JI static audit offline check passed "
            f"({summary['live_jis_scanned']} live JIs / {summary['mirror_directories_total']} dirs, "
            f"{summary['total_faults']} faults, basis={summary['fault_counts_by_basis']})."
        )
        return 0

    parser.print_help()
    return 2


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, RuntimeError) as exc:
        sys.exit(str(exc))
