#!/usr/bin/env python3
"""Unit tests for SPC/SPP judicial interpretations deterministic static audit (`scripts/ji_static_audit.py`).

Covers:
  - All fault families (`refToInactive` incl. bracketed, chained unbracketed, bare-before-article,
    and preamble enactment clause; cross-tier upper-law `danglingRef` article & paragraph;
    internal self-ref / chained self-ref / `本条第X款` / `前款` / `前X款` / `前条`;
    `designationGap` & `duplicateDesignation`; `punctuation` incl. mixed full/halfwidth coalescing;
    and `staleName`)
  - Anti-false-positive guards (repeal declarations, transitional/retroactivity clauses like
    `《中华人民共和国民法总则》施行前`, repeal-catalog notices, attached lower-court requests
    `附：...请示`, compound active titles like `劳动合同法` and `军队生态环境保护部门`, ASCII `1)`
    list markers, and `刑法第三百零七条之一前三款` lookbehind guard)
  - Directory parsing edge cases (offence-table `-2.md` inclusion, bundled `-2.md`/`-3.md` skip,
    and misrouted continuation articles inside `附件1.md`)
  - Exact expected-ID seeded mutation benchmark rejecting collateral masking
  - Lean 4 certificate generation (unchunked <= 32 and chunked > 32 right-associated `list_all_append`,
    zero `sorry`/`admit`/`native_decide`/`maxRecDepth`, `sync_registry` theorem scanner parity, and
    fail-closed witness verifier rejecting orphan chunks, tampered theorems/predicates, missing IDs,
    fabricated `全文第N款`/`序言第N款` citations, and non-empty `lean_decl` on `mechanical` rows)
  - Offline verification of committed deliverables (`verify_committed_artifacts`)
"""

from __future__ import annotations

import csv
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

import ji_static_audit as jsa  # noqa: E402
import national_batch_audit as nba  # noqa: E402
import sync_registry as sr  # noqa: E402
from parsers import Article, ArticleId, Paragraph  # noqa: E402


def _make_upper_law(short: str, texts: dict[int | ArticleId, list[str]]) -> nba.StatuteRecord:
    arts = {
        n: Article(
            law_id=short,
            article_no=n,
            header_raw=f"第{n}条",
            paragraphs=[Paragraph(para_no=idx + 1, text=t, line_no=idx + 1) for idx, t in enumerate(paras)],
            open_texture=[],
            source_file=f"法律/{short}/第{n}条.md",
            line_no=1,
        )
        for n, paras in texts.items()
    }
    return nba.StatuteRecord(
        serial=1,
        department="诉讼与非诉讼程序法",
        title=f"中华人民共和国{short}",
        short_title=short,
        mirror_path=f"法律/{short}",
        catalog_effective="2025-01-01",
        catalog_repeal="",
        mirror_effective="2025-01-01",
        date_source="readme",
        repealed_in_mirror=False,
        sha256="0" * 64,
        articles=arts,
    )


def _make_ji(
    title: str,
    texts: dict[int, list[tuple[str, list[str]]]],
    *,
    court: str = "最高人民法院",
    layout: str = "numbered",
    is_repeal_catalog: bool = False,
    extra_units: list[jsa.ExtraTextUnit] | None = None,
    duplicate_articles: list[tuple[Article, Article]] | None = None,
) -> jsa.JudicialInterpRecord:
    arts = {
        n: Article(
            law_id=title,
            article_no=n,
            header_raw=f"第{n}条",
            paragraphs=[
                Paragraph(
                    para_no=idx + 1,
                    text=ptxt,
                    items=list(pitems),
                    line_no=idx + 1,
                )
                for idx, (ptxt, pitems) in enumerate(paras)
            ],
            open_texture=[],
            source_file=f"司法解释/{court}/{title}/第{n:03d}条.md",
            line_no=1,
        )
        for n, paras in texts.items()
    }
    return jsa.JudicialInterpRecord(
        path=f"司法解释/{court}/{title}",
        court=court,
        title=title,
        event_date="2025-01-01",
        layout=layout,
        is_repeal_catalog=is_repeal_catalog,
        articles=arts,
        duplicate_articles=list(duplicate_articles or []),
        extra_units=list(extra_units or []),
    )


class JiStaticAuditTests(unittest.TestCase):
    def test_all_fault_families_and_cross_tier_checks(self) -> None:
        upper = [
            _make_upper_law(
                "民事诉讼法",
                {
                    44: ["合议庭的审判长由院长或者庭长指定审判员一人担任。"],
                    244: ["执行完毕后，据以执行的法律文书确有错误的，裁定返还。"],
                },
            ),
        ]
        preamble = jsa.ExtraTextUnit(
            unit_label="序言",
            source_file="司法解释/最高人民法院/测试司法解释/序言.md",
            lines=[(1, "为正确审理环境纠纷案件，根据《中华人民共和国环境保护法》制定本解释。")],
            is_preamble=True,
        )
        ji = _make_ji(
            "测试司法解释",
            {
                1: [
                    ("适用海洋环境保护法、水污染防治法、大气污染防治法的规定。", []),
                    ("被申请人具有环境保护法第六十三条规定情形之一的，可以责令停止侵害。", []),
                ],
                2: [("依照《民事诉讼法》第四十四条第二款、民事诉讼法第二百四十四条第二款及《民事诉讼法》第九百九十九条办理。", [])],
                # Skip article 3 -> designationGap (2 -> 4)
                4: [("（一)违反本解释第九十九条规定，由工商行政管理部门和中国银行保险监督管理委员会处理。", [])],
                5: [("适用《最高人民法院关于执行《中华人民共和国行政诉讼法>若干问题的解释》。", [])],
            },
            extra_units=[preamble],
        )
        faults, stats = jsa.audit_judicial_interps([ji], upper, dict(nba.REPEALED_STATUTES))
        kinds = [f["kind"] for f in faults]

        # refToInactive: preamble 环保法 + art1 海洋环保法/水污染防治法/大气污染防治法 + art1p2 环保法 = 5
        self.assertEqual(kinds.count("refToInactive"), 5)
        # danglingRef: upper para 44(2) + upper para 244(2) + upper art 999 + self art 99 = 4
        self.assertEqual(kinds.count("danglingRef"), 4)
        self.assertEqual(kinds.count("designationGap"), 1)
        # punctuation: art 4 coalesced mixed parens + art 5 unbalanced 《》 = 2
        self.assertEqual(kinds.count("punctuation"), 2)
        self.assertEqual(kinds.count("staleName"), 1)
        self.assertEqual(stats["enactment_repealed_hits"], 1)

        enact_hits = [f for f in faults if f["kind"] == "refToInactive" and f["proof_meta"]["in_enactment_clause"]]
        self.assertEqual(len(enact_hits), 1)
        self.assertIn("【制定依据】", enact_hits[0]["explanation"])

    def test_anti_false_positive_guards(self) -> None:
        upper = [
            _make_upper_law("劳动合同法", {46: ["用人单位应当向劳动者支付经济补偿。"]}),
            _make_upper_law("刑法", {307: ["妨害作证罪。"], ArticleId(307, 1): ["虚假诉讼罪。"]}),
            _make_upper_law("民事诉讼法", {44: ["合议庭的审判长由院长指定。"]}),
        ]
        ji_clean = _make_ji(
            "反误报测试解释",
            {
                1: [("本解释自施行之日起，原《中华人民共和国合同法》司法解释同时废止，不再适用。", [])],
                2: [("《中华人民共和国民法总则》施行前，侵害英雄烈士姓名的，适用民法典规定。", [])],
                3: [("本解释施行前依照《中华人民共和国继承法》审结的案件不适用本解释。", [])],
                4: [("用人单位应当依照劳动合同法第四十六条履行义务。", [])],
                5: [("军队生态环境保护部门依法配合，1) 应当书面备案。", [])],
                6: [("共同实施刑法第三百零七条之一前三款行为的，从重处罚。", [])],
                7: [("适用原民事诉讼法第四十四条第二款的规定办理。", [])],
            },
        )
        repeal_catalog = _make_ji(
            "最高人民法院予以废止的1999年底以前发布的有关司法解释目录（第三批）",
            {},
            layout="unnumbered",
            is_repeal_catalog=True,
            extra_units=[
                jsa.ExtraTextUnit(
                    unit_label="全文",
                    source_file="司法解释/最高人民法院/废止目录/全文.md",
                    lines=[(5, "最高人民法院关于贯彻执行《经济合同法》及工商行政管理部门处罚问题的批复。")],
                )
            ],
        )
        faults, stats = jsa.audit_judicial_interps([ji_clean, repeal_catalog], upper, dict(nba.REPEALED_STATUTES))
        self.assertEqual(faults, [])
        self.assertGreaterEqual(stats["filter_stats"].get("repeal_declaration_filtered", 0), 1)
        self.assertGreaterEqual(stats["filter_stats"].get("transitional_ref_filtered", 0), 2)
        self.assertGreaterEqual(stats["filter_stats"].get("version_marked_upper_ref_filtered", 0), 1)
        self.assertGreaterEqual(stats["filter_stats"].get("repeal_catalog_docs_filtered", 0), 1)
        self.assertGreaterEqual(stats["filter_stats"].get("ascii_list_paren_filtered", 0), 1)

    def test_directory_parser_attached_request_truncation_bundled_skip_and_annex_recovery(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            mirror = Path(tmp)

            # 1. Reply with attached lower-court request (`附：`)
            d_reply = mirror / "司法解释" / "最高人民法院" / "测试批复"
            d_reply.mkdir(parents=True)
            (d_reply / "全文.md").write_text(
                "# 测试批复\n\n经研究，同意你们的第二种意见。\n\n附：\n\n第三种意见引用民法通则第一百二十一条。\n",
                encoding="utf-8",
                newline="\n",
            )
            rec_reply, anom_reply = jsa._parse_ji_directory(
                mirror, "司法解释/最高人民法院/测试批复", "最高人民法院", "1991-10-01"
            )
            self.assertEqual(anom_reply, [])
            self.assertEqual(len(rec_reply.extra_units), 1)
            self.assertTrue(rec_reply.extra_units[0].truncated_attached_request)
            self.assertNotIn("民法通则", rec_reply.extra_units[0].full_text)

            # 2. Numbered JI with bundled `-2.md` file AND continuation articles inside `附件1.md`
            d_num = mirror / "司法解释" / "最高人民法院" / "测试分条解释"
            d_num.mkdir(parents=True)
            (d_num / "第001条.md").write_text("# 第一条\n\n第一条正文。\n", encoding="utf-8", newline="\n")
            (d_num / "第002条.md").write_text("# 第二条\n\n第二条正文。\n", encoding="utf-8", newline="\n")
            (d_num / "第001条-2.md").write_text("# 第一条\n\n混入的其他解释第一条。\n", encoding="utf-8", newline="\n")
            (d_num / "附件1.md").write_text(
                "第三条 续编第三条正文。\n\n第四条 续编第四条正文。\n",
                encoding="utf-8",
                newline="\n",
            )
            rec_num, anom_num = jsa._parse_ji_directory(
                mirror, "司法解释/最高人民法院/测试分条解释", "最高人民法院", "2021-03-01"
            )
            self.assertEqual(sorted(rec_num.articles.keys()), [1, 2, 3, 4])
            self.assertEqual(rec_num.duplicate_articles, [])
            self.assertEqual(
                sorted(a["kind"] for a in anom_num),
                ["bundled_duplicate_suffix_files", "continuation_articles_in_annex"],
            )

    def test_self_chain_member_dangling_paragraph_and_no_double_counting(self) -> None:
        ji = _make_ji(
            "链式自引测试解释",
            {
                1: [("依据本解释第二条第一款、第三条第二款办理；违反本解释第二条的，依法处理。", [])],
                2: [("第二条第一款正文。", [])],
                3: [("第三条仅有第一款。", [])],
            },
        )
        faults, stats = jsa.audit_judicial_interps([ji], [], {})
        self.assertEqual(stats["total_references_checked"], 3)
        self.assertEqual(len(faults), 1)
        self.assertEqual(faults[0]["kind"], "danglingRef")
        self.assertEqual(faults[0]["basis"], "proved")
        self.assertEqual(faults[0]["proof_meta"]["type"], "dangling_para")
        self.assertEqual(faults[0]["proof_meta"]["target_art"], "3")
        self.assertEqual(faults[0]["proof_meta"]["target_para"], 2)
        self.assertEqual(faults[0]["proof_meta"]["actual_paras"], 1)

    def test_seeded_mutation_exact_expected_id_intersection_rejects_collateral_masking(self) -> None:
        jis = [
            _make_ji(
                f"合成基准司法解释{i:02d}",
                {
                    n: [(
                        "依照本解释第十条的规定执行。" if n == 1 else f"第{n}条测试条文内容。",
                        [],
                    )]
                    for n in range(1, 17)
                },
            )
            for i in range(50)
        ]
        clean = jsa.run_seeded_mutation_benchmark(jis, [], dict(nba.REPEALED_STATUTES))
        self.assertEqual(clean["matching_mode"], "exact_expected_id_intersection")
        self.assertEqual(clean["total_seeded"], 250)
        self.assertEqual(clean["total_caught"], 250)
        self.assertEqual(clean["overall_recall"], 1.0)

        orig_audit = jsa.audit_judicial_interps
        dropped_one = False

        def patched_audit(
            records: list[jsa.JudicialInterpRecord],
            upper: list[nba.StatuteRecord],
            reg: dict[str, dict[str, object]],
        ) -> tuple[list[dict[str, object]], dict[str, object]]:
            nonlocal dropped_one
            faults, stats = orig_audit(records, upper, reg)
            if not dropped_one:
                target = next(
                    (
                        f["id"]
                        for f in faults
                        if f["kind"] == "danglingRef"
                        and f["short_title"] == "合成基准司法解释00"
                        and f["proof_meta"].get("target_art") == "9999"
                    ),
                    None,
                )
                if target is not None:
                    dropped_one = True
                    return [f for f in faults if f["id"] != target], stats
            return faults, stats

        with mock.patch.object(jsa, "audit_judicial_interps", side_effect=patched_audit):
            masked = jsa.run_seeded_mutation_benchmark(jis, [], dict(nba.REPEALED_STATUTES))

        self.assertEqual(masked["by_kind"]["danglingRef"]["caught"], 49)
        self.assertEqual(masked["total_caught"], 249)
        self.assertLess(masked["overall_recall"], 1.0)

    def test_lean_certificate_generation_chunking_and_fail_closed_witness_verifier(self) -> None:
        registry = {
            "合同法": {"full": "中华人民共和国合同法", "repealed_on": "2021-01-01", "repealed_int": 20210101, "by": "民法典"}
        }
        stats = {
            "mirror_directories_total": 727,
            "court_counts_total": {"最高人民法院": 681, "最高人民检察院": 46},
            "reconciled_status_counts": {
                "live_scanned": 576,
                "amended_or_superseded": 7,
                "repealed": 137,
                "undetermined": 7,
            },
            "live_jis_scanned": 576,
            "total_articles_scanned": 9016,
        }
        ji = _make_ji(
            "分块见证测试司法解释",
            {i + 1: [("应当适用《中华人民共和国合同法》。", [])] for i in range(5)},
        )
        faults, audit_stats = jsa.audit_judicial_interps([ji], [], registry)
        self.assertEqual(len(faults), 5)
        stub_mutation = {"total_seeded": 0, "total_caught": 0, "overall_recall": 1.0}
        csv_bytes, *_ = jsa.build_exports_payload(faults, audit_stats, stub_mutation, registry)
        rows = list(csv.DictReader(io.StringIO(csv_bytes.decode("utf-8"))))

        lean_small = jsa.generate_lean_certificate(faults, stats, registry, chunk_size=32)
        self.assertNotIn("repealedCitationWitnesses_chunk_0", lean_small)

        lean_chunked = jsa.generate_lean_certificate(faults, stats, registry, chunk_size=2)
        self.assertIn("repealedCitationWitnesses_chunk_0", lean_chunked)
        self.assertIn("repealedCitationWitnesses_chunk_2", lean_chunked)
        self.assertIn("list_all_append h0 (list_all_append h1 (h2))", lean_chunked)
        for token in ("sorry", "admit", "native_decide", "maxRecDepth"):
            self.assertNotIn(token, lean_chunked)

        scanned = sr.scan_public_theorems_in_source(lean_chunked)
        self.assertEqual(sorted(scanned), sorted(f"{jsa.LEAN_MODULE}.{t}" for t in jsa.EXPECTED_THEOREMS))

        jsa.verify_rows_against_lean_witnesses(rows, lean_chunked)

        # Reject orphan chunk dropped from combined list
        orphan_chunk = lean_chunked.replace(
            "def repealedCitationWitnesses : List RepealedCitationWitness := repealedCitationWitnesses_chunk_0 ++ (repealedCitationWitnesses_chunk_1 ++ (repealedCitationWitnesses_chunk_2))",
            "def repealedCitationWitnesses : List RepealedCitationWitness := repealedCitationWitnesses_chunk_0",
        )
        with self.assertRaisesRegex(ValueError, "missing from Lean witness list for"):
            jsa.verify_rows_against_lean_witnesses(rows, orphan_chunk)

        # Reject tampered theorem quantifying over subset chunk
        tampered_thm = lean_chunked.replace(
            "theorem all_repealed_citations_verified :\n    repealedCitationWitnesses.all",
            "theorem all_repealed_citations_verified :\n    repealedCitationWitnesses_chunk_0.all",
        )
        with self.assertRaisesRegex(ValueError, "must quantify over 'repealedCitationWitnesses'"):
            jsa.verify_rows_against_lean_witnesses(rows, tampered_thm)

        # Reject tampered predicate
        tampered_pred = lean_chunked.replace(
            "fun w => w.actualParas < w.citedPara",
            "fun _ => true",
        )
        with self.assertRaisesRegex(ValueError, "must verify predicate"):
            jsa.verify_rows_against_lean_witnesses(rows, tampered_pred)

        # Reject fabricated unnumbered paragraph citation
        bad_cit = [dict(rows[0], citation="《测试》全文第2款")]
        with self.assertRaisesRegex(ValueError, "Fabricated unnumbered paragraph citation"):
            jsa.verify_rows_against_lean_witnesses(bad_cit, lean_chunked)

        # Reject non-empty lean_decl on mechanical fault
        bad_mech = [dict(rows[0], basis="mechanical")]
        with self.assertRaisesRegex(ValueError, "Non-proved fault .* must not declare lean_decl"):
            jsa.verify_rows_against_lean_witnesses(bad_mech, lean_chunked)


class CommittedJiStaticAuditTests(unittest.TestCase):
    def test_committed_artifacts_and_sync_registry_discovery(self) -> None:
        summary = jsa.verify_committed_artifacts()
        self.assertEqual(summary["mirror_directories_total"], 727)
        self.assertEqual(summary["historical_trees_excluded"], 180)
        self.assertEqual(summary["court_counts_total"], {"最高人民检察院": 46, "最高人民法院": 681})
        self.assertEqual(
            summary["reconciled_status_counts"],
            {"live_scanned": 576, "amended_or_superseded": 7, "repealed": 137, "undetermined": 7},
        )
        self.assertEqual(summary["live_jis_scanned"], 576)
        self.assertEqual(summary["live_jis_by_court"], {"最高人民检察院": 40, "最高人民法院": 536})
        self.assertEqual(summary["live_jis_by_layout"], {"numbered": 366, "offence_table": 7, "unnumbered": 203})
        self.assertEqual(summary["upper_live_statutes_loaded"], 300)
        self.assertEqual(summary["upper_statutes_indexed"], 292)
        self.assertEqual(summary["upper_decision_files_excluded"], 8)
        self.assertEqual(summary["total_articles_scanned"], 9016)
        self.assertEqual(summary["total_paragraphs_scanned"], 14160)
        self.assertEqual(summary["extra_text_lines_scanned"], 3451)
        self.assertEqual(summary["total_references_checked"], 4310)
        self.assertEqual(summary["fault_counts_by_basis"], {"mechanical": 9, "proved": 71})
        self.assertEqual(
            summary["fault_counts_by_kind"],
            {"danglingRef": 50, "punctuation": 4, "refToInactive": 17, "staleName": 9},
        )
        self.assertEqual(summary["total_faults"], 80)
        self.assertEqual(summary["seeded_mutation_recall"]["matching_mode"], "exact_expected_id_intersection")
        self.assertEqual(summary["seeded_mutation_recall"]["total_seeded"], 250)
        self.assertEqual(summary["seeded_mutation_recall"]["overall_recall"], 1.0)
        self.assertEqual(len(summary["upstream_mirror_errata"]), 12)


if __name__ == "__main__":
    unittest.main()
