from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import edition_links as ed


class EditionLinkTests(unittest.TestCase):
    def test_window_overlap_and_endpoints(self):
        early = ("2017-07-01", "2023-12-31", "a")
        later = ("2022-01-01", "2023-12-31", "b")
        self.assertEqual(ed.resolve_window([later, early], "2017-07-01"), early)
        self.assertEqual(ed.resolve_window([later, early], "2023-12-31"), later)
        self.assertEqual(ed.resolve_window([early, later], "2022-01-01"), later)
        self.assertIsNone(ed.resolve_window([early, later], "2024-01-01"))
        self.assertIsNone(ed.resolve_window([early, ("2021-01-01", "2024-01-01", "c")], "2022-01-01"))

    def test_whitespace_but_not_punctuation(self):
        old = ed.body_fingerprint("# 第十条\n\n甲乙丙丁戊己庚辛。")
        new = ed.body_fingerprint("# 第十二条之一\n甲乙丙丁　戊己庚辛。\n")
        other = ed.body_fingerprint("# 第十二条之一\n甲乙，丙丁戊己庚辛。")
        self.assertIsNotNone(old)
        self.assertEqual(old, new)
        self.assertNotEqual(old, other)
        self.assertIsNone(ed.body_fingerprint("# 第八条\n（删去）"))
        self.assertEqual(ed.compare(old, 1, {2: new}), ("renumbered", 2))
        self.assertEqual(ed.compare(old, 1, {1: new}), ("same_number", 1))
        self.assertEqual(ed.compare(old, 1, {1: new, 2: new}), ("ambiguous", None))
        self.assertEqual(ed.compare(old, 1, {1: other}), ("text_changed", None))
        self.assertEqual(ed.compare(None, 1, {1: None}), ("missing_text", None))

    def test_tree_preserves_legacy_padding_and_inserted_articles(self):
        # Synthetic ls-tree output checks the shared filename parser, not a mirror rebuild.
        for names in (("art-044.md", "art-177-1.md"), ("第044条.md", "第177条之一.md"),
                      ("第四十四条.md", "第一百七十七条之一.md")):
            expected = {(44, 0): (names[0], "a" * 40), (177, 1): (names[1], "b" * 40)}
            listing = "".join(f"100644 blob {oid}\t{name}\0" for name, oid in expected.values())
            listing += f"100644 blob {'c' * 40}\t说明.md\0"
            with self.subTest(names=names), patch.object(ed.jl, "git", return_value=listing):
                self.assertEqual(ed.tree(Path("mirror"), "commit", "path"), expected)

    def test_candidate_uses_entire_identity(self):
        mapping = {4: {"law_id": "a", "original": [1, 1], "current": [2, 0], "outcome": "renumbered"}}
        out = ed.candidate_changes(mapping, [{"id": "x", "law_id": "a", "articles": [1, 2]}])
        self.assertEqual(out, [("x", 4, False, True)])

    def test_replay_and_civil_procedure_shift(self):
        rows = ed.jl.read_rows(ed.OUT)
        self.assertEqual(ed.report(rows).encode(), ed.REPORT.read_bytes())
        self.assertTrue(any(r.get("old_path") == "xingshisusongfa" and r["original"] == [96, 0]
                            and r["current"] == [98, 0] and r["outcome"] == "renumbered" for r in rows))
        refs = ed.references_for("民事诉讼法")
        found = [r for r in refs if r["article"] == 201 and r["source_path"].endswith("/第351条.md")]
        self.assertTrue(any(r["aligned_article"] == "205" and r["edition_status"] == "renumbered"
                            for r in found))
        self.assertEqual(ed.references_for("虚构的未入库法名"), [])
        with self.assertRaises(ValueError):
            ed.report(rows[:-1])


class EditionEvidenceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = ed.jl.read_rows(ed.OUT)
        cls.hits = ed.jl.read_rows(ed.jl.CITATIONS)
        cls.sources = ed.jl.read_rows(ed.jl.SOURCES)
        cls.no_window = next(r for r in cls.rows if r["law_id"] == "cn_09_001"
                             and r["original"] == [149, 0] and r["outcome"] == "no_window")
        cls.same = next(r for r in cls.rows if r["outcome"] == "same_number")
        cls.shift = next(r for r in cls.rows if r["law_id"] == "cn_09_003"
                         and r["original"] == [201, 0] and r.get("current") == [205, 0])
        cls.changed = next(r for r in cls.rows if r["outcome"] == "text_changed")

    def replaced(self, row, **changes):
        return [dict(r, **changes) if r is row else r for r in self.rows]

    def assert_invalid(self, row, **changes):
        with self.assertRaises(ValueError):
            ed.citation_map(self.replaced(row, **changes), self.hits, self.sources)

    def test_real_no_window_keeps_printed_number_and_source(self):
        refs = ed.references_for("刑事诉讼法")
        for i in self.no_window["citations"]:
            hit = self.hits[i]
            expected = ed.jl.expand(hit, self.sources[hit["source"]])
            self.assertIn(dict(expected, edition_status="no_window", aligned_article=None), refs)
        self.assertEqual(self.no_window["original"], [149, 0])

    def test_no_window_rejects_targets_and_evidence(self):
        for key in ("current", "new_file", "start", "stop", "commit", "old_path", "old_file", "body_sha256"):
            with self.subTest(key=key):
                self.assert_invalid(self.no_window, **{key: self.shift[key]})
        self.assert_invalid(self.no_window, current=[])

    def test_matched_evidence_must_identify_the_articles(self):
        for row in (self.same, self.shift):
            for changes in ({"commit": None}, {"commit": "fabricated"}, {"old_path": None},
                            {"old_path": ""}, {"old_path": "法律/其他法"},
                            {"old_file": None}, {"old_file": "art-999.md"},
                            {"new_file": None}, {"new_file": "第999条.md"},
                            {"body_sha256": None}, {"body_sha256": "fabricated"},
                            {"body_sha256": "g" * 64}):
                with self.subTest(outcome=row["outcome"], changes=changes):
                    self.assert_invalid(row, **changes)
        self.assert_invalid(self.same, outcome="renumbered")
        self.assert_invalid(self.shift, outcome="same_number")

    def test_target_identity_includes_types_and_suffix(self):
        for current in (None, [], [205], [205, 0, 0], [205.0, 0], [205, False],
                        [True, 0], [0, 0], [-1, 0], [205, -1], "205"):
            with self.subTest(current=current):
                self.assert_invalid(self.shift, current=current)
        inserted = next(r for r in self.rows if r["original"] == [177, 1])
        self.assertEqual(inserted["old_file"], "art-177-1.md")
        self.assertEqual(inserted["new_file"], "第177条之一.md")
        self.assert_invalid(inserted, old_file="art-177.md")
        self.assert_invalid(inserted, new_file="第177条.md")
        self.assert_invalid(inserted, current=[177, True])
        self.assert_invalid(inserted, original=[177, True])

    def test_unmatched_evidence_states(self):
        # missing_text and ambiguous are synthetic controls; neither occurs in the committed rows.
        for outcome, old_file, digest in (
            ("text_changed", self.changed["old_file"], self.changed["body_sha256"]),
            ("ambiguous", self.changed["old_file"], self.changed["body_sha256"]),
            ("missing_text", self.changed["old_file"], None),
            ("missing_text", None, None),
        ):
            changes = dict(outcome=outcome, old_file=old_file, body_sha256=digest)
            with self.subTest(outcome=outcome, old_file=old_file):
                rows = self.replaced(self.changed, **changes)
                mapping = ed.citation_map(rows, self.hits, self.sources)
                self.assertIsNone(mapping[self.changed["citations"][0]]["current"])
                self.assert_invalid(self.changed, **changes, current=[205, 0])
                self.assert_invalid(self.changed, **changes, new_file="第205条.md")
        for outcome in ("text_changed", "ambiguous"):
            with self.subTest(outcome=outcome):
                self.assert_invalid(self.changed, outcome=outcome, body_sha256=None)
                self.assert_invalid(self.changed, outcome=outcome, old_file=None)
        self.assert_invalid(self.changed, outcome="missing_text")

    def test_window_dates_and_every_citation(self):
        for changes in ({"start": "0000-99-99", "stop": "9999-99-99"},
                        {"start": "2022-02-29"}, {"start": "20220101"},
                        {"start": None}, {"stop": "2021-12-31"}):
            with self.subTest(changes=changes):
                self.assert_invalid(self.shift, **changes)
        hit = self.hits[self.shift["citations"][0]]
        source = self.sources[hit["source"]]
        row = dict(self.shift, citations=[0, 1])
        hits = [dict(hit, source=0), dict(hit, source=1)]
        # Synthetic dates on the real group exercise both inclusive endpoints and a later bad member.
        sources = [dict(source, event_date=row["start"]), dict(source, event_date=row["stop"])]
        self.assertEqual(set(ed.citation_map([row], hits, sources)), {0, 1})
        row = dict(row, start=source["event_date"], stop=source["event_date"])
        self.assertEqual(set(ed.citation_map([row], hits, [source, source])), {0, 1})
        for day in ("2022-04-09", "2022-04-11"):
            with self.subTest(day=day), self.assertRaisesRegex(ValueError, "outside historical window"):
                ed.citation_map([row], hits, [source, dict(source, event_date=day)])

    def test_unknown_status_and_citation_drift_are_rejected(self):
        for changes in ({"outcome": "not_compared"}, {"citations": []},
                        {"citations": [True]}, {"original": [149, 1]},
                        {"original": [149.0, 0]}, {"law_id": "cn_09_003"},
                        {"law_id": "unknown"},
                        {"citations": self.no_window["citations"] * 2}):
            with self.subTest(changes=changes):
                self.assert_invalid(self.no_window, **changes)
        with self.assertRaises(ValueError):
            ed.citation_map(self.rows + [self.no_window], self.hits, self.sources)
        with self.assertRaises(ValueError):
            ed.citation_map(self.rows[:-1], self.hits, self.sources)

    def test_offline_command_rejects_normalized_forged_evidence(self):
        # Run the actual CLI against isolated copies; the committed report is never rewritten.
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            shutil.copytree(ed.jl.ROOT / "scripts", root / "scripts",
                            ignore=shutil.ignore_patterns("__pycache__", "tests", "judgments"))
            for path in (ed.OUT, ed.REPORT, ed.jl.SKELETON, ed.jl.SOURCES, ed.jl.CITATIONS, ed.jl.LINKS):
                target = root / path.relative_to(ed.jl.ROOT)
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(path, target)
            out = root / ed.OUT.relative_to(ed.jl.ROOT)
            report = root / ed.REPORT.relative_to(ed.jl.ROOT)
            command = [sys.executable, "scripts/edition_links.py", "--check"]
            result = subprocess.run(command, cwd=root, capture_output=True, text=True, timeout=30)
            self.assertEqual(result.returncode, 0, result.stderr)
            for row, changes in ((self.no_window, {"current": [205, 0]}),
                                 (self.same, {"new_file": "第999条.md"}),
                                 (self.changed, {"body_sha256": None})):
                with self.subTest(outcome=row["outcome"], changes=changes):
                    out.write_bytes(ed.jl.jsonl(self.replaced(row, **changes)).encode("utf-8"))
                    self.assertEqual(report.read_bytes(), ed.REPORT.read_bytes())
                    result = subprocess.run(command, cwd=root, capture_output=True, text=True, timeout=30)
                    self.assertNotEqual(result.returncode, 0, result.stdout)
                    self.assertIn("ValueError", result.stderr)
                    self.assertNotIn("edition alignment drift", result.stderr)
                    with patch.object(ed, "OUT", out), self.assertRaises(ValueError):
                        ed.references_for(row["law_id"])
