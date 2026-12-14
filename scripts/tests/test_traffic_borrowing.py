"""Replay the ordinary-segment Art. 70(2) pair without editing global registries."""
import hashlib
from pathlib import Path
import unittest

import z3

ROOT = Path(__file__).resolve().parents[2]


class TrafficBorrowingTest(unittest.TestCase):
    def test_encounter_boundary(self):
        for name, expected in {
            "road_traffic_safety_law": "11e91bdb5e06c449a1ba092e9b855503cda0551fdc3b146b4f1ec05993e65d0d",
            "road_traffic_safety_law_impl": "a5d54cbc2fcf44e0c3050cc645a048188090b53f78dacdfe08258e9c1b4fd17d",
        }.items():
            self.assertEqual(hashlib.sha256((ROOT / "corpus" / (name + ".md")).read_bytes()).hexdigest(), expected)
        facts = z3.Bools("occupiedAndBlocked within adjacent borrowed encounter")
        permission = z3.And(*facts[:3])
        duty = z3.And(permission, facts[3], facts[4])
        solver = z3.Solver()
        solver.add(permission, facts[3], z3.Not(duty))
        self.assertEqual(solver.check(), z3.sat)
        values = [z3.is_true(solver.model().eval(f)) for f in facts]
        self.assertEqual(values, [True, True, True, True, False])
        control = z3.Solver()
        control.add(*facts, z3.Not(duty))
        self.assertEqual(control.check(), z3.unsat)
        src = (ROOT / "CnLaw/Semantics/Administrative/RoadTraffic/Borrowing.lean").read_text()
        pair = src.split("theorem road_traffic_encounter_boundary :", 1)[1].split(":= by decide", 1)[0]
        self.assertIn("⟨.ordinarySegment, .blockedByOccupation, .withinAffectedPart, .yes, .yes, .no⟩",
                      " ".join(pair.split()))
        self.assertIn("{ notEncountered with motorEncountersThisBorrowing := .yes }", pair)
        self.assertIn("assess notEncountered .slowAndYield = .triggerAbsent", pair)
        self.assertIn("assess encountered .slowAndYield = .applies", pair)
