"""Offline checks for the administrative regulation version comparison."""

from collections import Counter
from copy import deepcopy
from importlib.util import find_spec
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import admin_version_regression as reg


def artifact():
    return json.loads(reg.RESULTS.read_bytes())


def series():
    return reg.timelines(json.loads(reg.LOCK.read_bytes()))


def compare(before, after):
    counts = Counter()
    changes = reg.compare_groups(reg.index({"第001条.md": before}),
                                 reg.index({"第009条.md": after}), counts)
    return changes, counts


class TestHistory(unittest.TestCase):
    def test_corpus_and_rendering(self):
        data = artifact()
        self.assertEqual((len(series()), data["versions"], len(data["pairs"])), (716, 1301, 585))
        self.assertEqual(data["stats"]["body_files"], 53804)
        self.assertEqual(data["stats"]["equivalent_spellings"], 162)
        self.assertEqual(len(data["changes"]), 27)
        self.assertEqual(len(data["reversed_bounds"]), 1)
        self.assertEqual(reg.LEAN.read_bytes(), reg.render_lean(data).encode())
        self.assertEqual(reg.REPORT.read_bytes(), reg.render_report(data, series()).encode())

    def test_repeal_is_not_a_zero_version(self):
        lock = json.loads(reg.LOCK.read_bytes())
        item = next(i for i in lock["instruments"] if i["versions"][-1]["kind"] == "repeal")
        self.assertEqual(len(series()[item["path"]]), item["version_count"] - 1)
        item["versions"].reverse()
        with self.assertRaisesRegex(ValueError, "nonterminal"):
            reg.timelines(lock)

    def test_reject_unordered_or_truncated_history(self):
        lock = json.loads(reg.LOCK.read_bytes())
        item = next(i for i in lock["instruments"] if i["version_count"] >= 3)
        item["versions"][1]["in_force"] = item["versions"][0]["in_force"]
        with self.assertRaisesRegex(ValueError, "unordered"):
            reg.timelines(lock)
        item["versions"].pop(1)
        with self.assertRaisesRegex(ValueError, "missing"):
            reg.timelines(lock)

    def test_unit_guards_and_negation(self):
        for phrase in ("不超过3万元以上", "不得低于10人", "第10日内", "1.5万元以下",
                       "八点五万元以下", "1,000元以上", "百分之五十元以下", "2020年1月1日内"):
            self.assertEqual(reg.atoms(phrase), [], phrase)
        self.assertEqual([(p.op, p.value, p.unit) for p in reg.atoms(
            "不得超过5万元，不满十四岁，不少于2人，超过四亿元，15个工作日内")],
            [("le", 5000000, "分"), ("lt", 14, "岁"), ("ge", 2, "人"),
             ("gt", 40000000000, "分"), ("le", 15, "个工作日")])

    def test_ambiguous_or_changed_context(self):
        self.assertEqual(compare("甲限3日内。甲限4日内。", "甲限5日内。")[1]["ambiguous_keys"], 1)
        for after in ("乙限5日内", "甲限5个工作日内", "甲限5日以上"):
            self.assertEqual(compare("甲限3日内", after)[1]["unmatched_keys"], 2)

    def test_independent_merger_constants(self):
        data = artifact()
        a, b = reg.merger_values(data)
        self.assertEqual(a, [1000000000000, 200000000000, 40000000000])
        self.assertEqual(b, [1200000000000, 400000000000, 80000000000])


@unittest.skipUnless(find_spec("z3"), "install scripts/search-requirements.txt")
class TestSolver(unittest.TestCase):
    def test_exhaustive_small_domain(self):
        for op, predicate in reg.OPS.items():
            for a in range(4):
                for b in range(4):
                    band = reg.solve(op, a, b)
                    actual = [x for x in range(6) if predicate(x, a) != predicate(x, b)]
                    self.assertEqual([] if band is None else list(range(band["first"], band["stop"])), actual)

    def test_unknown_never_skips_a_change(self):
        z3 = reg.require_z3()
        with patch.object(z3.Optimize, "check", return_value=z3.unknown):
            with self.assertRaisesRegex(ValueError, "unknown"):
                reg.solve("ge", 1, 2)

    def test_renumbering_rewrite_and_two_bounds(self):
        rows, counts = compare("处以50000元以上、10万元以下的罚款。", "处以5万元以上、20万元以下的罚款。")
        self.assertEqual(counts["equivalent_spellings"], 1)
        self.assertEqual(len(rows), 1)
        self.assertEqual((rows[0]["atom"], rows[0]["first"], rows[0]["stop"]), (1, 10000001, 20000001))
        self.assertNotEqual(rows[0]["old"]["file"], rows[0]["new"]["file"])

    def test_range_checks_are_local(self):
        for text, expected in [("50%以上10%以下", [(50, 10)]), ("5%以上10%以下", []),
                               ("50元以上10人以下", []), ("50%以上，另有10%以下", [])]:
            self.assertEqual(reg.reversed_ranges(text, reg.atoms(text)), expected)

    def test_replay_rejects_drift(self):
        original = artifact()
        locked = series()
        reg.validate(original, locked)
        for key, value in (("before", 7), ("first", 1), ("new_result", 1), ("atom", -1)):
            data = deepcopy(original)
            data["changes"][0][key] = value
            with self.assertRaises(ValueError):
                reg.validate(data, locked)
        original["pairs"].pop()
        with self.assertRaises(ValueError):
            reg.validate(original, locked)
