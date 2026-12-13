"""Offline selection/runner contracts; mocks do not certify Lean proofs."""

from contextlib import redirect_stderr, redirect_stdout
from dataclasses import replace
import io
import json
import os
import re
from pathlib import Path
import subprocess
import shutil
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import norm_verify_advisory as advisory
import norm_verify_cases as cases


ARTICLE = """第一百九十四条 test
（五）其他导致权利人不能行使请求权的障碍。
自中止时效的原因消除之日起满六个月，诉讼时效期间届满。
第一百九十五条 test
"""


class CaseRunnerTest(unittest.TestCase):
    def setUp(self):
        self.commands = []
        self.snippets = []
        self.files = []
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        root = Path(directory.name)
        (root / "corpus").mkdir()
        (root / "corpus/civil_code_general.md").write_text(ARTICLE, encoding="utf-8")
        root_patch = patch.object(cases, "ROOT", root)
        root_patch.start()
        self.addCleanup(root_patch.stop)
        run_patch = patch.object(cases.subprocess, "run", side_effect=self._run)
        self.run = run_patch.start()
        self.addCleanup(run_patch.stop)

    def _run(self, command, **kwargs):
        self.commands.append(command)
        self.assertEqual(kwargs["cwd"], cases.ROOT)
        self.assertTrue(kwargs["check"])
        if command[:3] == ["lake", "env", "lean"]:
            path = Path(command[-1])
            self.assertTrue(path.is_absolute(), "source-only checks cannot certify a case")
            self.files.append(path)
            self.snippets.append(path.read_text(encoding="utf-8"))
        return subprocess.CompletedProcess(command, 0, stdout="")

    def test_listing_empty_and_invalid_do_not_run(self):
        ids = cases.list_cases()
        self.assertEqual(len(ids), len(set(ids)))
        ids.clear()
        self.assertTrue(cases.list_cases())
        self.assertEqual(cases.run_cases([]), [])
        for bad in (["unknown"], ["synthetic-boundary", "unknown"],
                    ["synthetic-boundary", "synthetic-boundary"]):
            with self.assertRaises(ValueError):
                cases.run_cases(bad)
        self.run.assert_not_called()

    def test_select_and_batch(self):
        ids = ["labor-19-probation", "synthetic-boundary"]
        rows = cases.run_cases(ids)
        self.assertEqual([r["case_id"] for r in rows], ids)
        self.assertEqual([r["status"] for r in rows], ["unpaired", "difference"])
        self.assertEqual(self.commands[0], ["lake", "build", cases.LABOR, cases.SHARED])
        self.assertEqual(len(self.commands), 3)
        self.assertIn("probation_cliff_at_36_months", self.snippets[0])
        self.assertNotIn("Bound.disagreesAt", self.snippets[0])
        self.assertIn("Bound.disagreesAt ⟨.lt, 10, .calendarDay", self.snippets[1])
        self.assertNotIn("probation_cliff", self.snippets[1])
        self.assertTrue(all(not p.exists() for p in self.files))

    def test_all_rows_have_targeted_propositions(self):
        ids = cases.list_cases()
        rows = cases.run_cases(ids)
        self.assertEqual([r["case_id"] for r in rows], ids)
        fields = {"case_id", "law", "edition", "position", "theorem", "witness", "status"}
        for row in rows:
            self.assertEqual(set(row), fields)
            self.assertTrue(all(isinstance(v, str) and v for v in row.values()))
            self.assertIn(row["status"], {"unpaired", "partial", "review", "aligned", "difference"})
        self.assertEqual(len(self.snippets), len(ids))
        self.assertEqual(len(self.commands), 1 + len(ids))
        self.assertNotIn("legislation-105-authority", ids)
        self.assertNotIn("constitution-67-89-authority", ids)
        snippets = dict(zip(ids, self.snippets))
        for row in rows:
            self.assertIn("example :", snippets[row["case_id"]])
        self.assertIn(".ge, 6, .calendarMonth", snippets["civil-194-legacy"])
        self.assertIn("some (1000 + 180) :=", snippets["civil-194-legacy"])
        self.assertIn("some false :=", snippets["civil-194-exact"])
        self.assertIn("assessArt194Obstacle", snippets["civil-194-residual"])
        self.assertIn('r.cond.contains "因不可抗力等障碍不能行使请求权"',
                      snippets["civil-194-residual"])
        # All listed named theorems must supply proof terms. The exact
        # bound extraction and comparison are independently proved.
        for case_id in ("labor-19-probation", "civil-194-legacy", "civil-194-exact",
                        "civil-192-defense", "civil-188-195-demand"):
            row = next(r for r in rows if r["case_id"] == case_id)
            snippet = snippets[case_id]
            for theorem in row["theorem"].split("; "):
                name = theorem
                self.assertIn(name, snippet)
                if case_id != "labor-19-probation":
                    self.assertRegex(snippet, r":=\s+" + re.escape(name) + r"\b")
        self.assertIn("ordinaryClaimDeadline checkedCalendar 0 1 (some 8) = some 20 :=",
                      snippets["civil-188-195-demand"])
        exact = snippets["civil-194-exact"]
        exact_row = next(r for r in rows if r["case_id"] == "civil-194-exact")
        self.assertIn("independent proof", exact_row["witness"])
        self.assertNotIn("art194p2_exact_bound_unit_aligned", exact_row["theorem"])
        self.assertNotIn("art194p2_exact_bound_unit_aligned", exact)
        self.assertIn("checkedNormBound.bind", exact)
        self.assertIn("checkedNormBound = some ⟨.ge, 6, .calendarMonth, checkedExactBasis⟩ := by\n"
                      "  dsimp only [checkedNormBound, lookup, art194p2, civilCode]\n"
                      "  simp only [CnLawNational.N.CivilCommercial.S001.items, List.filter_append]\n"
                      "  rfl", exact)
        self.assertIn("= some false := by\n  rw [checkedNormBound_extracted]\n  decide", exact)
        self.assertNotIn("maxRecDepth", exact)

    def test_wrong_target_failure_after_successful_build(self):
        case_id = "civil-188-195-demand"
        original = cases._CASES[case_id]
        wrong = replace(original, proof=lambda: original.proof().replace(
            "timely_demand_respects_original_ceiling", "missing_target"))

        def reject(command, **kwargs):
            result = self._run(command, **kwargs)
            if command[:3] == ["lake", "env", "lean"]:
                self.assertIn("ordinaryClaimDeadline checkedCalendar 0 1 (some 8) = some 20 :=",
                              self.snippets[-1])
                self.assertIn("NormSemanticsPilot.CrossProvision.missing_target", self.snippets[-1])
                raise subprocess.CalledProcessError(1, command, output="unknown constant")
            return result

        with patch.dict(cases._CASES, {case_id: wrong}), patch.object(cases.subprocess, "run", side_effect=reject):
            with self.assertRaises(subprocess.CalledProcessError):
                cases.run_cases([case_id])
        self.assertEqual(len(self.commands), 2)
        self.assertTrue(all(not p.exists() for p in self.files))

    def test_empty_proof_rejected_before_build(self):
        case_id = "civil-188-195-demand"
        with patch.dict(cases._CASES, {case_id: replace(cases._CASES[case_id], proof=lambda: "")}):
            with self.assertRaises(ValueError):
                cases.run_cases([case_id])
        self.run.assert_not_called()

    def test_corpus_anchor_failure_before_lean(self):
        with patch.object(cases, "_article194", return_value="（五）其他未确认条件。"):
            with self.assertRaises(AssertionError):
                cases.run_cases(["civil-194-residual"])
        self.run.assert_not_called()

    def test_wrong_parsed_deadline_cannot_emit_fixed_witness(self):
        token = cases.Token("ge", 7, "calendarMonth", (0, 4), "满六个月")
        with patch.object(cases, "anchor", return_value=token):
            with self.assertRaises(AssertionError):
                cases.run_cases(["civil-194-legacy"])
        self.run.assert_not_called()

    def test_failed_build_or_check_never_returns_rows(self):
        for fail_at in (1, 2, 3):
            self.commands.clear()
            self.files.clear()

            def fail(command, **kwargs):
                result = self._run(command, **kwargs)
                if len(self.commands) == fail_at:
                    raise subprocess.CalledProcessError(1, command, output="proof failed")
                return result

            with self.subTest(fail_at=fail_at), patch.object(cases.subprocess, "run", side_effect=fail):
                with self.assertRaises(subprocess.CalledProcessError):
                    cases.run_cases(["synthetic-boundary", "labor-19-probation"])
                self.assertEqual(len(self.commands), fail_at)
                self.assertTrue(all(not p.exists() for p in self.files))


@unittest.skipUnless(os.environ.get("NORM_VERIFY_LEAN_TESTS") == "1" and shutil.which("lake"),
                     "opt-in real Lean regression (NORM_VERIFY_LEAN_TESTS=1)")
class RealLeanTargetTest(unittest.TestCase):
    def test_missing_or_wrong_typed_target(self):
        # First establish that the real witness works. Mutate only the temporary
        # generated program, never the tracked Lean module or its declarations.
        case_id = "civil-188-195-demand"
        original = cases._CASES[case_id]
        rows = cases.run_cases(cases.list_cases())
        self.assertEqual([r["case_id"] for r in rows], cases.list_cases())
        target = "NormSemanticsPilot.CrossProvision.timely_demand_respects_original_ceiling"
        for replacement in ("NormSemanticsPilot.CrossProvision.missing_target",
                            "NormSemanticsPilot.baselineDefense_certified"):
            with self.subTest(replacement=replacement):
                wrong = replace(original, proof=lambda: original.proof().replace(target, replacement))
                with patch.dict(cases._CASES, {case_id: wrong}):
                    with self.assertRaises(subprocess.CalledProcessError) as err:
                        cases.run_cases([case_id])
                    self.assertEqual(err.exception.cmd[:3], ["lake", "env", "lean"])


    def test_exact_wrong_extraction_or_comparison(self):
        case_id = "civil-194-exact"
        original = cases._CASES[case_id]
        self.assertEqual(cases.run_cases([case_id])[0]["status"], "aligned")
        for before, after in (
            ('r.quote == "自中止时效的原因消除之日起满六个月，诉讼时效期间届满。"',
             'r.quote == "wrong quote"'),
            ("= some false := by\n  rw [checkedNormBound_extracted]",
             "= some true := by\n  rw [checkedNormBound_extracted]"),
        ):
            with self.subTest(before=before):
                def mutated_proof():
                    proof = original.proof()
                    self.assertEqual(proof.count(before), 1)
                    return proof.replace(before, after)

                wrong = replace(original, proof=mutated_proof)
                with patch.dict(cases._CASES, {case_id: wrong}):
                    with self.assertRaises(subprocess.CalledProcessError) as err:
                        cases.run_cases([case_id])
                    self.assertEqual(err.exception.cmd[:3], ["lake", "env", "lean"])


class AdvisoryCliTest(unittest.TestCase):
    def test_list_does_not_run(self):
        with patch.object(advisory, "run_cases") as run, redirect_stdout(io.StringIO()) as out:
            advisory.main(["--list"])
        run.assert_not_called()
        self.assertEqual(out.getvalue().splitlines(), cases.list_cases())

    def test_explicit_json_and_difference_nonblocking(self):
        ids = ["synthetic-boundary", "civil-194-residual"]
        rows = [{"case_id": i, "status": s} for i, s in zip(ids, ("difference", "review"))]
        with patch.object(advisory, "run_cases", return_value=rows) as run, redirect_stdout(io.StringIO()) as out:
            advisory.main(["--case", ids[0], "--case", ids[1]])
        run.assert_called_once_with(ids)
        self.assertEqual(json.loads(out.getvalue()), rows)

    def test_all_and_default(self):
        rows = [{"case_id": i} for i in cases.list_cases()]
        with patch.object(advisory, "run_cases", return_value=rows) as run, redirect_stdout(io.StringIO()) as out:
            advisory.main(["--all"])
        run.assert_called_once_with(cases.list_cases())
        self.assertEqual(json.loads(out.getvalue()), rows)
        rows = [{"case_id": i} for i in cases.DEFAULT_CASES]
        with patch.object(advisory, "check_generated_registry") as check, \
                patch.object(advisory, "run_cases", return_value=rows) as run, redirect_stdout(io.StringIO()) as out:
            advisory.main([])
        check.assert_called_once_with()
        run.assert_called_once_with(list(cases.DEFAULT_CASES))
        self.assertEqual(out.getvalue().splitlines(), [
            "WARNING [synthetic, Lean witness] <10 calendar days vs ≤10: day 10.",
            "WARNING [Civil Code 194(2), legacy 180-day model] 6 calendar months vs 180 days: units differ; no automatic conversion.",
            "ALIGNED [Civil Code 194(2), StatutoryTimePeriodBridge] exact 6 calendar months (181–184 days, e.g. 2024-03-11 → 2024-09-11 = 184 days) + Art. 194(1)(5) residual preserved.",
            f"REVIEW [Civil Code 194(1), item 5] explicit residual, not automatically adjudicated: {cases.RESIDUAL}",
            "All checks are informational; no PR/CI gate was changed.",
        ])

    def test_error_no_success_output(self):
        for error, code in ((ValueError("unknown"), 2),
                            (subprocess.CalledProcessError(1, "lean", output="bad witness"), 1)):
            with patch.object(advisory, "run_cases", side_effect=error), redirect_stdout(io.StringIO()) as out, redirect_stderr(io.StringIO()):
                with self.assertRaises(SystemExit) as exc:
                    advisory.main(["--case", "unknown"])
                self.assertEqual(exc.exception.code, code)
                self.assertEqual(out.getvalue(), "")


if __name__ == "__main__":
    unittest.main()
