"""Selection checks belong to the advisory bridge, not the shared parser."""

import pathlib
import sys
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1]))

from legal_numeric_parse import parse_at
from norm_verify_advisory import anchor, parse_diagnostic_span


class NormVerifyAdvisoryTest(unittest.TestCase):
    def test_negation_boundaries(self):
        cases = [
            ("不", "满十日", "lt", "ge"),
            ("未", "满十日", "lt", "ge"),
            ("未", "达到十日", "lt", "ge"),
            ("不得", "超过十日", "le", "gt"),
            ("不", "少于十日", "ge", "lt"),
        ]
        for neg, positive, neg_op, pos_op in cases:
            with self.subTest(neg=neg, positive=positive):
                text = f"期限{neg}{positive}。"
                end = len(text) - 1
                clipped = 2 + len(neg)
                full = parse_diagnostic_span(text, 2, end)
                self.assertIsNotNone(full)
                self.assertEqual((full.op, full.span), (neg_op, (2, end)))
                self.assertIsNone(parse_diagnostic_span(text, clipped, end))
                self.assertEqual(parse_at(text, clipped, end).op, pos_op)
                with self.assertRaises(AssertionError):
                    anchor(text, positive)
                independent = f"期限：{positive}。"
                self.assertEqual(anchor(independent, positive).op, pos_op)
