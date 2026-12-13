"""Offline regression tests for the numeric catalog, including every source row."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

from normalize_numeric_catalog import CATALOG, normalize, parse_amount, read_catalog


class NumericCatalogTests(unittest.TestCase):
    def test_money(self):
        for literal, fen in (("0元", 0), ("0.01元", 1), ("1.23万元", 1230000),
                             ("一亿零三万元", 10003000000), ("两千零五元", 200500)):
            with self.subTest(literal=literal):
                point = {"value": fen, "closed": True}
                self.assertEqual(parse_amount(literal), {"unit": "fen", "lower": point, "upper": point})
        interval = parse_amount("一万元以上不满十万元")
        self.assertEqual(interval["lower"], {"value": 1000000, "closed": True})
        self.assertEqual(interval["upper"], {"value": 10000000, "closed": False})
        self.assertEqual(parse_amount("一万元以上十万元以下的罚款")["upper"],
                         {"value": 10000000, "closed": True})

    def test_exact_fractions(self):
        for text, n, d in (("百分之零点五", 1, 200), ("12.5%", 1, 8), ("千分之三", 3, 1000), ("三分之二", 2, 3),
                           ("万分之五", 1, 2000), ("0.1‰", 1, 10000)):
            interval = parse_amount(text)
            self.assertEqual(interval["unit"], "ratio")
            self.assertEqual(interval["lower"], {"numerator": n, "denominator": d, "closed": True})
        interval = parse_amount("违法所得1.5倍以上五倍以下罚款")
        self.assertEqual(interval, {"unit": "multiple", "base": "违法所得",
                                    "lower": {"numerator": 3, "denominator": 2, "closed": True},
                                    "upper": {"numerator": 5, "denominator": 1, "closed": True}})

    def test_one_sided_limits_and_periods(self):
        for unit in ("个工作日", "日", "天", "年", "个月", "月", "小时"):
            interval = parse_amount("超过十" + unit)
            self.assertEqual(interval, {"unit": unit, "lower": {"value": 10, "closed": False}, "upper": None})
        self.assertEqual(parse_amount("超过一元且低于两元"),
                         {"unit": "fen", "lower": {"value": 100, "closed": False},
                          "upper": {"value": 200, "closed": False}})
        self.assertEqual(parse_amount("不足三日"), {"unit": "日", "lower": None,
                                                   "upper": {"value": 3, "closed": False}})
        self.assertEqual(parse_amount("一年至五年")["upper"], {"value": 5, "closed": True})
        self.assertIsNone(parse_amount("三十日内")["lower"])
        self.assertTrue(parse_amount("不得超过百分之十")["upper"]["closed"])

    def test_count_and_age(self):
        def bound(value, closed=True):
            return {"value": value, "closed": closed}

        for unit in ("人", "名", "周岁"):
            a, b = "一" + unit, "五" + unit
            for literal, low, high in (
                (a, bound(1), bound(1)),
                ("零" + unit, bound(0), bound(0)),
                ("十" + unit, bound(10), bound(10)),
                ("一万" + unit, bound(10000), bound(10000)),
                ("1.2万" + unit, bound(12000), bound(12000)),
                (a + "以上", bound(1), None),
                ("超过" + a, bound(1, False), None),
                (b + "以下", None, bound(5)),
                ("不满" + b, None, bound(5, False)),
                (a + "至" + b, bound(1), bound(5)),
                (a + "以上不满" + b, bound(1), bound(5, False)),
                ("超过" + a + "且低于" + b, bound(1, False), bound(5, False)),
                (a + "以上" + a + "以下", bound(1), bound(1)),
            ):
                with self.subTest(literal=literal):
                    self.assertEqual(parse_amount(literal),
                                     {"unit": unit, "lower": low, "upper": high})
            for literal in ("1.5" + unit, "一点五" + unit, "一万二" + unit,
                            "一至" + b, b + "至" + a, a + "以上不满" + a,
                            a + "或" + b, a + "以上且须批准", a + "罚款",
                            a + "的罚金", "违法所得" + a):
                with self.subTest(literal=literal):
                    self.assertIsNone(parse_amount(literal))
        for literal in ("一人至二名", "一名至二人", "一周至二周岁",
                        "一周岁至二年", "一人至二元", "一人一票", "一名代表"):
            with self.subTest(literal=literal):
                self.assertIsNone(parse_amount(literal))
        for unit in ("周", "年"):
            self.assertEqual(parse_amount("十" + unit),
                             {"unit": unit, "lower": bound(10), "upper": bound(10)})

    def test_no_partial_matches(self):
        for text in ("", "十", "一至五万元", "五元以上三元以下", "五元以上不满五元",
                     "超过一万元以上",
                     "0.001元", "一万二元", "三十十元", "零分之一", "五元或十元", "1e2元",
                     "一倍以上十万元以下", "三分之一至一倍", "三个月至一年", "五日罚款",
                     "违法所得或者货值金额五倍以下", "五倍；不足一万元的按一万元", "三倍以上以下"):
            with self.subTest(text=text):
                self.assertIsNone(parse_amount(text))

    def test_review_is_independent_of_parsing(self):
        with CATALOG.open(encoding="utf-8") as stream:
            source = json.loads(next(stream))
        row = dict(source, amt="一倍", cond=[], exc=[], when="")
        self.assertEqual(normalize(row, 5)["review_reasons"], ["base_required"])
        row.update(amt="十元", cond=[" 甲 ", "甲"], exc=["乙"], when="丙")
        result = normalize(row, 6)
        self.assertEqual(result["review_reasons"], ["cond", "exc", "when"])
        self.assertEqual(result["source"]["cond"], [" 甲 ", "甲"])
        self.assertEqual(result["source"]["exc"], ["乙"])
        for key, invalid in (("cond", None), ("exc", "甲"), ("cond", [1]), ("amt", 3), ("para", True)):
            with self.assertRaisesRegex(ValueError, "line 7"):
                normalize(dict(row, **{key: invalid}), 7)

    def test_duplicate_truncated_and_broken_input(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "rows.jsonl"
            with CATALOG.open(encoding="utf-8") as stream:
                raw = next(stream)
            path.write_text(raw * 2, encoding="utf-8")
            self.assertEqual([x["line"] for x in read_catalog(path, 2)], [1, 2])
            with self.assertRaises(ValueError):
                read_catalog(path, 3)
            for broken in ("\n", "[]", "{", '{"cond":["甲"], "cond":[]}'):
                path.write_text(raw + broken, encoding="utf-8")
                with self.assertRaisesRegex(ValueError, "line 2"):
                    read_catalog(path, 2)

    def test_full_export(self):
        command = [sys.executable, str(ROOT / "scripts/normalize_numeric_catalog.py")]
        data = subprocess.check_output(command)
        self.assertEqual(data, subprocess.check_output(command))
        results = list(map(json.loads, data.splitlines()))
        with CATALOG.open(encoding="utf-8") as stream:
            rows = list(map(json.loads, stream))
        report = json.loads((ROOT / "reports/national_300_norm_coverage.json").read_bytes())
        self.assertEqual(len(rows), report["totals"]["numeric_penalty_rules"])
        self.assertEqual(len(results), len(rows))
        for line, (row, result) in enumerate(zip(rows, results), 1):
            self.assertEqual(result["line"], line)
            self.assertEqual(result["source"], row)
            self.assertTrue(result["review_reasons"])
        def locate(law, article, para, amount_prefix):
            hits = [i for i, row in enumerate(rows)
                    if (row["law_id"], row["article"], row["para"]) == (law, article, para)
                    and row["amt"].startswith(amount_prefix)]
            self.assertEqual(len(hits), 1, (law, article, para, amount_prefix))
            return hits[0]

        # Identical literal periods have opposite qualifiers in the source.
        for para, qualifier in ((1, "累计满"), (2, "累计不满")):
            index = locate("cn_05_002", "1", para, "一百八十三天")
            self.assertIn(qualifier, rows[index]["quote"])
            self.assertEqual(results[index]["interval"]["lower"]["value"], 183)
            self.assertIn("source_context_unverified", results[index]["review_reasons"])
        self.assertEqual(results[locate("cn_03_002", "63", 1, "一倍以上五倍以下")]["interval"]["unit"], "multiple")
        for prefix in ("违法经营额五万元以上的", "没有违法经营额或者违法经营额不足五万元的"):
            index = locate("cn_03_002", "51", 1, prefix)
            self.assertIsNone(results[index]["interval"])
        def bound(value, closed=True):
            return {"value": value, "closed": closed}

        for law, article, para, literal, unit, low, high, reasons in (
            ("cn_01_001", "34", 1, "十八周岁", "周岁", bound(18), bound(18), ["cond", "exc", "when"]),
            ("cn_02_001", "26", 2, "十人以上", "人", bound(10), None, ["cond"]),
            ("cn_04_059", "32", 2, "二名", "名", bound(2), bound(2), ["cond"]),
            ("cn_04_032", "2", 2, "十八周岁至五十五周岁", "周岁", bound(18), bound(55), ["cond"]),
            ("cn_03_001", "20", 1, "不满八周岁", "周岁", None, bound(8, False), ["source_context_unverified"]),
        ):
            index = locate(law, article, para, literal)
            self.assertEqual(rows[index]["amt"], literal)
            self.assertEqual(results[index]["interval"], {"unit": unit, "lower": low, "upper": high})
            self.assertEqual(results[index]["review_reasons"], reasons)
        index = locate("cn_02_007", "13", 1, "二至五人")
        self.assertIsNone(results[index]["interval"])
        self.assertIn("unsupported_or_compound", results[index]["review_reasons"])
        summary = json.loads(subprocess.check_output(command + ["--check"]))
        self.assertEqual(sum(summary["units"].values()), len(rows))
        self.assertEqual(summary["review_reasons"]["missing_amt"], sum(not r["amt"] for r in rows))


if __name__ == "__main__":
    unittest.main()
