from pathlib import Path
import sys
import unittest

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
        self.assertEqual(ed.compare(old, 1, {1: new, 2: new}), ("ambiguous", None))
        self.assertEqual(ed.compare(old, 1, {1: other}), ("text_changed", None))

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
