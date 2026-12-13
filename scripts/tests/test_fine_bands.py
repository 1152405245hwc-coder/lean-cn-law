"""Regression checks independent of the emitted Lean examples."""
import csv
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import build_fine_bands as rules


class FineBandTests(unittest.TestCase):
    def test_regenerate_all(self):
        for path, text in rules.render():
            with self.subTest(path=path):
                self.assertEqual(path.read_bytes(), text.encode("utf-8"))

    def test_water_order_is_pinned_and_both_readings_are_required(self):
        with rules.TABLE.open(encoding="utf-8", newline="") as data:
            rows = {r["topic"]: r for r in csv.DictReader(data)}
        water = rows["WaterOutlet"]
        with self.assertRaisesRegex(ValueError, "Missing removal"):
            list(rules.readings(water, {}))
        order = "在饮用水水源保护区内设置排污口的，由县级以上地方人民政府责令限期拆除、恢复原状"
        catalog = {("cn_07_007", "67", "1", rules.sha256(order.encode()).hexdigest()): {}}
        both, either = rules.readings(water, catalog)
        common = "protectedWater outletInstalled orderedBoth overdue "
        self.assertEqual(both["required_facts"], common + "notRemoved notRestored")
        self.assertEqual(either["required_facts"], common + "notRemoved|notRestored")
        with self.assertRaisesRegex(ValueError, "common facts"):
            list(rules.readings(dict(water, required_facts="overdue"), catalog))
        grain = rows["GrainInfrastructure"]
        self.assertEqual(list(rules.readings(grain, {})), [grain])
        self.assertTrue(grain["required_facts"].endswith("overdue noRestoration noRemedy"))

    def test_fine_bands_write_only_models_and_mapping(self):
        for path, _ in rules.render():
            self.assertIn(path.relative_to(rules.ROOT).parts[0], ("CnLaw", "docs"))

    def test_discretion_and_order(self):
        example = "可以处二万元以上十万元以下的罚款；情节严重的，处十万元以上五十万元以下的罚款。"
        lower = rules.Band(True, 20000, 100000)
        higher = rules.Band(False, 100000, 500000)
        rules.check_bands(example, [lower, higher], "serious")
        for bad in ([higher, lower], [rules.Band(False, 20000, 100000), higher],
                    [rules.Band(True, 20000, 100001), higher], [lower]):
            with self.assertRaises(ValueError):
                rules.check_bands(example, bad, "serious")

    def test_person_before_entity_in_model(self):
        example = "对单位处一万元以上三万元以下罚款，对个人处一百元以上五百元以下罚款"
        person = rules.Band(False, 100, 500)
        entity = rules.Band(False, 10000, 30000)
        rules.check_bands(example, [person, entity], "entity")
        with self.assertRaises(ValueError):
            rules.check_bands(example, [entity, person], "entity")

    def test_ceiling_only_does_not_allow_omission_by_default(self):
        amount = rules.Band.parse("must:0-50000")
        self.assertEqual(amount.spec(), "(1 ≤ n ∧ n ≤ 5000000)")
        with self.assertRaises(ValueError):
            rules.Band.parse("may:50000-49999")

    def test_independent_fact_pins(self):
        with rules.TABLE.open(encoding="utf-8", newline="") as data:
            rows = {r["topic"]: r for r in csv.DictReader(data)}
        self.assertEqual(rows["FireProducts"]["required_facts"].split(),
                         ["crowdedSite", "fireProductUsed", "defective|nationallyObsolete", "overdue"])
        self.assertEqual(rows["WomenEmployment"]["required_facts"].split()[-1], "refusal|serious")
        self.assertEqual(rows["RoadObstruction"]["required_facts"].split()[-4:],
                         ["lightsSignalsOrSignsBlocked", "sightImpaired", "removalOrdered", "refusal"])
        self.assertEqual(rules.expression("a b|c !d"), "(a) && (b || c) && (!d)")
        with self.assertRaises(ValueError):
            rules.expression("a | b")
