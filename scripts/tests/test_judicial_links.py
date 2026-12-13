"""Round-trip tests for national article links from the two courts' mirror trees."""

from collections import Counter
from pathlib import Path
import re
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import judicial_links as jl


class JudicialParserTests(unittest.TestCase):
    def setUp(self):
        self.index = jl.CitationIndex({"样例法": "example", "样例合同法": "contract"},
                                     {"example": {(1, 0), (1, 1), (2, 0), (3, 0)}, "contract": {(5, 0)}})

    def hits(self, text):
        return list(self.index.find(text))

    def test_qualifications_series_and_scope(self):
        line = "依据样例法第一条之一第三款、第二条第（一）项和第四条。另见第五条。"
        hits = self.hits(line)
        self.assertEqual([(h["article"], h["subarticle"], h["target_exists"]) for h in hits],
                         [(1, 1, True), (2, 0, True), (4, 0, False)])
        self.assertTrue(all(h["quote"] in line for h in hits))
        self.assertEqual(self.hits("原样例法第一条")[0]["kind"], "version_marked")

    def test_bracketed_names_and_suffix_collisions(self):
        hits = self.hits("《样例合同法》第五条，依照样例合同法第五条。")
        self.assertEqual([h["target"] for h in hits], ["contract", "contract"])
        self.assertEqual(self.hits("《样例法解释》第二条；某行业样例法第一条。"), [])
        self.assertEqual(self.hits("《样例法》另有规定。")[0]["kind"], "named_only")
        self.assertEqual(self.hits("《合同法》")[0]["kind"], "retired_title")

    def test_ranges_preserve_insertions(self):
        hits = self.hits("《样例法》第一条至第三条")
        self.assertEqual([h["kind"] for h in hits], ["explicit", "range", "range", "explicit"])
        self.assertEqual(hits[1]["subarticle"], 1)
        for text in ("第三条至第一条", "第一条至第五条", "第一条第二款至第三条"):
            hits = self.hits("样例法" + text)
            self.assertEqual([h["kind"] for h in hits], ["unresolved_range", "unresolved_range"])

    def test_file_positions_and_exact_duplicates(self):
        rows = self.index.scan([{"全文.md": "oid"}],
                               {"oid": "# 样例法第一条\n\n样例法第二条，样例法第二条\n样例法第二条"})
        self.assertEqual([h["line"] for h in rows], [3, 4])

    def test_new_contexts_and_alternatives(self):
        hits = self.hits("除样例法第一条或者第二条或第三条。履行了样例法第一条。")
        self.assertEqual([h["article"] for h in hits], [1, 2, 3, 1])
        idx = jl.CitationIndex({"仲裁法": "arbitration"}, {"arbitration": {(1, 0)}})
        self.assertEqual(list(idx.find("根据调解仲裁法第一条")), [])

    def test_contextual_verbs(self):
        for prefix in ("结合", "告知", "执行", "未尽", "落入", "主张", "因", "确定"):
            self.assertEqual(self.hits(prefix + "样例法第一条")[0]["article"], 1)

    def test_table_needs_both_document_and_header(self):
        idx = jl.CitationIndex({"刑法": "criminal"}, {"criminal": {(37, 1)}})
        doc = "司法解释/最高人民法院/最高人民法院、最高人民检察院关于执行《中华人民共和国刑法》确定罪名的补充规定"
        files = [{"序言.md": "preface", "第037条之一.md": "body"}]
        blobs = {"preface": "刑 法 条 文\n\n罪 名", "body": "# 第三十七条之一\n\n（《修正案》第2条）"}
        hits = idx.scan(files, blobs, [{"path": doc}])
        self.assertEqual([(x["article"], x["subarticle"], x["kind"]) for x in hits],
                         [(37, 1, "offence_table")])
        self.assertEqual(idx.scan(files, blobs, [{"path": "其他规定"}]), [])
        self.assertEqual(idx.scan(files, {**blobs, "preface": "序言"}, [{"path": doc}]), [])

    def test_shallow_history_rejected(self):
        with patch.object(jl, "git", return_value="true\n"):
            with self.assertRaisesRegex(ValueError, "full judicial"):
                list(jl.snapshots(Path("mirror")))


class JudicialArtifactsTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.sources = jl.read_rows(jl.SOURCES)
        cls.citations = jl.read_rows(jl.CITATIONS)
        cls.rows = jl.read_rows(jl.LINKS)
        aliases, statutes = jl.laws()
        cls.index = jl.CitationIndex(aliases, jl.article_sets(statutes))

    def test_artifacts_replay(self):
        for path, content in jl.artifacts().items():
            self.assertEqual(path.read_bytes(), content.encode("utf-8"), str(path))

    def test_pinned_coverage(self):
        summary = jl.counts(self.sources, self.citations, self.rows)
        self.assertEqual(summary["directories"], 727)
        self.assertEqual(summary["status"]["repeal_notice"], 7)
        self.assertEqual(summary["status"]["historical"], 180)
        self.assertEqual(summary["snapshot_files"], 11188)
        table = [h for h in self.citations if h["kind"] == "offence_table"]
        self.assertEqual((len(table), len({h["source"] for h in table})), (127, 7))
        self.assertTrue(any(h["file"] == "序言.md" and h["article"] == 114 for h in table))
        self.assertTrue(any(h["article"] == 244 and h["subarticle"] == 1 for h in table))
        self.assertEqual(len({r["id"] for r in self.rows}), 393)
        self.assertEqual(Counter(r["queue"] for r in self.rows),
                         {"direct": 24, "other": 14, "no_article_link": 355})
        evidence = jl.candidate_evidence("7530a1da3564", self.rows, self.sources, self.citations)
        self.assertTrue(any("物权编的解释" in r["source_title"] and r["article"] == 220
                            for r in evidence["direct"]))

    def test_all_priority_links_have_date_and_number_support(self):
        for row in self.rows:
            for i in row["direct"]:
                h = self.citations[i]
                source = self.sources[h["source"]]
                self.assertIn((h["article"], h["subarticle"]), jl.candidate_articles(row))
                self.assertFalse(row["edition_mismatch"])
                self.assertEqual(h["target"], row["law_id"])
                self.assertEqual(h["kind"], "explicit")
                self.assertEqual(source["status"], "mirror_active")
                self.assertGreaterEqual(source["event_date"], row["law_edition"])
        evidence = jl.candidate_evidence("18e8d539d02d", self.rows, self.sources, self.citations)
        self.assertEqual(evidence["direct"], [])
        self.assertTrue(any("第351条.md" in r["source_path"] for r in evidence["other"]))

    def test_insertions_and_disputed_dates(self):
        raw = next(r for r in jl.read_rows(jl.CANDIDATES) if r["id"] == "7787f7ed5987")
        item = jl.candidate_evidence(raw["id"], self.rows, self.sources, self.citations)
        self.assertEqual(jl.candidate_articles(raw), [(37, 1)])
        self.assertEqual(jl.candidate_articles(item), [(37, 1)])
        self.assertTrue(item["other"])
        self.assertEqual({(h["article"], h["subarticle"]) for h in item["other"]}, {(37, 1)})
        with self.assertRaisesRegex(ValueError, "evidence"):
            jl.candidate_articles({**raw, "quote": ""})
        self.assertEqual({r["id"] for r in self.rows if r["edition_mismatch"]},
                         {"352165f06786", "d60755110c4a", "e422be1afdcd"})

    def test_triage_offsets_in_both_languages(self):
        direct = {r["id"]: r["direct"] for r in self.rows if r["direct"]}
        tables = []
        for folder in (jl.ROOT / "docs", jl.ROOT / "docs/en"):
            text = (folder / "judicial-triage.md").read_text(encoding="utf-8")
            rows = re.findall(r"^\| `([a-f0-9]{12})` <br> ([0-9, ]+) \|", text, re.M)
            self.assertEqual(len(rows), len(direct))
            self.assertEqual(set(dict(rows)), set(direct))
            for ident, offsets in rows:
                self.assertLessEqual(set(map(int, offsets.split(","))), set(direct[ident]))
            tables.append(dict(rows))
        self.assertEqual(*tables)

    def test_pinned_contexts_and_law_level_mentions(self):
        for law, title, file, ids in [
            ("民法典", "婚姻家庭编", "第038条.md", {1066}),
            ("反垄断法", "垄断", "第025条.md", {18, 19}),
            ("保险法", "保险法", "第011条.md", {17}),
        ]:
            numbers = {h["article"] for h in jl.references_for(law)
                       if title in h["source_title"] and h["source_path"].endswith(file)}
            self.assertTrue(ids <= numbers)
        hit = next(h for h in self.citations if h["kind"] == "named_only")
        link = jl.expand(hit, self.sources[hit["source"]])
        for key in ("article", "subarticle", "target_exists"):
            self.assertIsNone(link[key])

    def test_law_lookup_only_returns_pinned_trees(self):
        refs = jl.references_for("民事诉讼法")
        self.assertTrue(refs)
        self.assertTrue(all(r["law_id"] == "cn_09_003" and r["commit"] == jl.PINNED_COMMIT for r in refs))
        self.assertEqual(refs, jl.references_for("中华人民共和国民事诉讼法"))
        self.assertEqual(jl.references_for("无此法"), [])

    def test_drift_rejected(self):
        h = next(h for h in self.citations if "article" in h)
        for changes in ({"source": -1}, {"article": True}, {"subarticle": 77},
                        {"line": 0}, {"quote": "删改"}, {"file": "../序言.md"}):
            with self.assertRaises(ValueError):
                jl.validate(self.sources, [{**h, **changes}], self.index)
        with self.assertRaisesRegex(ValueError, "duplicate citation"):
            jl.validate(self.sources, [h, h], self.index)
        with self.assertRaisesRegex(ValueError, "duplicate judicial source"):
            jl.validate(self.sources + [self.sources[0]], [], self.index)
