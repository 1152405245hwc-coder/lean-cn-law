"""Fail-closed survivor replay, independent of regenerated global reports."""
from contextlib import ExitStack
from dataclasses import asdict, replace
from pathlib import Path
import shutil
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import semantic_survivor_feedback as feedback
from semantic_survivor_cases import Probe


SOURCE = """import Init
namespace Boundary
def cap (n : Nat) : Nat := if n < 3 then 0 else 1
example : cap 2 = 0 := by decide
end Boundary
"""
PATH = "CnLaw/Semantics/Social/LaborContract/Basic.lean"


def fixture():
    _, edits = feedback.engine.generate_mutants_for_source(SOURCE, PATH)
    edit, = [e for e in edits if e.original == "<"]
    return feedback.Case("social-01", "Boundary", SOURCE, edit, Probe("cap 3", "1", "0"))


class ReplayTests(unittest.TestCase):
    def setUp(self):
        self.case = fixture()
        self.mutant = feedback.engine.apply_mutant(SOURCE, self.case.edit)
        anchored = feedback.with_probe(self.case, self.mutant)
        self.rejection = (1, f"<stdin>:{len(anchored.splitlines())}:20: error: rejected")
        self.ok = (0, "")

    def run_steps(self, *steps, case=None):
        with patch.object(feedback, "compile_lean", side_effect=steps) as execute:
            row = feedback.replay(case or self.case)
        self.assertEqual(execute.call_count, len(steps))
        return row

    def test_rejection_alone_is_insufficient(self):
        for failure in ((124, "timeout"), (1, "type mismatch"), (0, "warning")):
            with self.subTest(failure=failure):
                row = self.run_steps(self.ok, self.ok, self.rejection, failure)
                self.assertEqual(row["verdict"], "inconclusive")
                self.assertEqual(row["stage"], "counterexample")
                self.assertNotIn("observed", row)
        row = self.run_steps(self.ok, self.ok, self.rejection, self.ok)
        self.assertEqual((row["verdict"], row["expected"], row["observed"]), ("changed", "1", "0"))
        self.assertIn("cap 3 ≠ 1", row["counterexample"])

    def test_invalid_baseline_existing_failure_and_wrong_error_location(self):
        for steps, stage in (
            ([(1, "unknown constant")], "baseline"),
            ([self.ok, (124, "timeout")], "existing"),
            ([self.ok, (1, "<stdin>:4:10: error: rejected")], "existing"),
            ([self.ok, self.ok, (1, "<stdin>:1:1: error: import failure")], "anchor"),
            ([self.ok, self.ok, (124, "timeout")], "anchor"),
        ):
            with self.subTest(stage=stage):
                row = self.run_steps(*steps)
                self.assertEqual((row["verdict"], row["stage"]), ("inconclusive", stage))

    def test_no_witness_does_not_imply_equivalence(self):
        for scope in ("model", "all_nat"):
            probe = Probe("cap 2", "0", "0", scope, "example : cap 1 = 0 := by decide")
            row = self.run_steps(self.ok, self.ok, self.ok, case=replace(self.case, probe=probe))
            self.assertEqual(row["verdict"], "inconclusive")

    def test_synthetic_control_never_increases_benchmark_totals(self):
        rows = [dict(scope=scope, existing="SURVIVED", verdict=verdict)
                for scope, verdict in (("synthetic", "changed"), ("model", "changed"),
                                       ("outside_valid", "outside_valid_only"), ("all_nat", "equivalent"))]
        pin = (feedback.engine.ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
        with patch.object(feedback.subprocess, "check_output", return_value=f"Lean (version {pin}, test)"), \
                patch.object(feedback, "replay", side_effect=rows):
            data = feedback.report([self.case] * len(rows), 1, b"fixture")
        self.assertEqual(data["benchmark_selected"], 3)
        self.assertEqual(data["existing_survived"], 3)
        self.assertEqual(data["confirmed_differences"], 2)
        self.assertEqual(data["verdicts"], {"changed": 1, "outside_valid_only": 1, "equivalent": 1})

    @unittest.skipUnless(shutil.which("lake"), "Lean toolchain required")
    def test_real_lean_distinguishes_changed_output_from_bad_oracle(self):
        row = feedback.replay(self.case)
        self.assertEqual(row["verdict"], "changed", row)
        self.assertEqual(row["anchor"], "rejected")
        wrong = replace(self.case, probe=Probe("cap 3", "2", "0"))
        self.assertEqual(feedback.replay(wrong)["stage"], "baseline")


class BindingTests(unittest.TestCase):
    def setUp(self):
        case = fixture()
        self.row = dict(asdict(case.edit), status="SURVIVED", mutant_id=case.name)
        self.module = dict(module_rel=PATH, dept_slug="social", module_sha256=feedback.digest(SOURCE),
                           mutants=[self.row])
        self.data = dict(selection_policy={"max_mutants_per_module": 24}, modules=[self.module])
        # Isolate source-to-edit binding from the separate eight-department schema check.
        stack = ExitStack()
        self.addCleanup(stack.close)
        stack.enter_context(patch.object(feedback.engine, "validate_benchmark_payload", return_value=[]))
        self.read = stack.enter_context(patch.object(Path, "read_bytes", return_value=SOURCE.encode()))
        stack.enter_context(patch.dict(feedback.PROBES, {case.edit.fingerprint: case.probe}, clear=True))

    def test_matching_edit_and_changed_source(self):
        case, = feedback.benchmark_cases(self.data)
        self.assertEqual(case.edit.original, "<")
        self.module["module_sha256"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "Source drift"):
            feedback.benchmark_cases(self.data)

    def test_changed_or_missing_fingerprint_and_untrusted_snippet(self):
        for change in ({"fingerprint": "x"}, {"mutant_id": "social-02"}, {"replacement": "arbitrary"},
                       {"decl_name": "other"}, {"line": 7}, {"status": "KILLED"}):
            with self.subTest(change=change), patch.dict(self.row, change), self.assertRaises(ValueError):
                feedback.benchmark_cases(self.data)
        self.module["mutants"].append(self.row)
        with self.assertRaisesRegex(ValueError, "duplicate"):
            feedback.benchmark_cases(self.data)

    def test_reject_unknown_module_before_reading_source(self):
        self.module["module_rel"] = "../elsewhere.lean"
        with self.assertRaisesRegex(ValueError, "Unexpected module"):
            feedback.benchmark_cases(self.data)
        self.read.assert_not_called()

    def test_selected_replay_ignores_unrelated_source_drift(self):
        self.module["module_sha256"] = "0" * 64
        self.assertEqual(feedback.benchmark_cases(self.data, {"property-control"}), [])
        self.read.assert_not_called()
        with self.assertRaisesRegex(ValueError, "Source drift"):
            feedback.benchmark_cases(self.data, {"social-01"})
