"""Offline contract tests for the registered-case coverage report."""

import io
import pathlib
import sys
import types
import unittest
from contextlib import redirect_stdout
from unittest.mock import Mock, patch

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1]))

from norm_verify_coverage import coverage_report, main


def result(case_id, status="aligned", **overrides):
    return dict(case_id=case_id, law="fixture law", edition="2021",
                position="1(2)", theorem="Fixture.theorem", witness="fixture witness",
                status=status) | overrides


class NormVerifyCoverageTest(unittest.TestCase):
    def test_all_groups_and_order(self):
        registered = ["z", "b", "a", "c", "d", "e", "f", "g"]
        rows = [result("g", "difference"), result("f", "aligned"),
                result("e", "review"), result("d", "partial"),
                result("c", "unpaired", theorem="", witness=""),
                result("b"), result("a")]
        runner = Mock(return_value=rows)
        report = coverage_report(registered, runner)
        runner.assert_called_once_with(sorted(registered))
        self.assertIn("registered=8 requested=8 reported=7/8", report)
        self.assertEqual([line for line in report.splitlines() if line.startswith("[")], [
            "[not_run] 1/8", "[unpaired] 1/8", "[partial] 1/8",
            "[review] 1/8", "[aligned] 3/8", "[difference] 1/8",
        ])
        self.assertIn('[not_run] 1/8\n  case_id="z"\n', report)
        self.assertIn('theorem="" witness=""', report)
        self.assertIn('law="fixture law" edition="2021" position="1(2)" '
                      'theorem="Fixture.theorem" witness="fixture witness"', report)
        self.assertLess(report.index('case_id="a"'), report.index('case_id="b"'))
        self.assertEqual(report, coverage_report(registered[::-1], Mock(return_value=rows[::-1])))

    def test_selected_subset_and_missing_result(self):
        runner = Mock(return_value=[result("c", "difference")])
        report = coverage_report(["c", "b", "a"], runner, ["c", "b"])
        runner.assert_called_once_with(["b", "c"])
        self.assertIn("registered=3 requested=2 reported=1/3", report)
        self.assertIn('[not_run] 2/3\n  case_id="a"\n  case_id="b"\n', report)
        self.assertIn("[aligned] 0/3", report)
        self.assertIn("[difference] 1/3", report)

    def test_empty_registry_selection_and_results(self):
        runner = Mock(return_value=[])
        report = coverage_report([], runner)
        self.assertIn("registered=0 requested=0 reported=0/0", report)
        self.assertEqual(sum(line.endswith("0/0") for line in report.splitlines()
                             if line.startswith("[")), 6)
        self.assertIn("[not_run] 1/1", coverage_report(["a"], runner, []))
        runner.assert_not_called()
        report = coverage_report(["a"], runner)
        runner.assert_called_once_with(["a"])
        self.assertIn("reported=0/1", report)
        self.assertIn("[not_run] 1/1", report)

    def test_bad_registry_or_selection_never_runs(self):
        runner = Mock()
        for registered, ids, message in [
            (["a", "a"], None, "duplicate registered"),
            (["a"], ["a", "a"], "duplicate requested"),
            (["a"], ["b"], "unknown requested"),
            ([""], None, "invalid registered"),
            ("a", None, "must be a list"),
            (["a"], [1], "invalid requested"),
        ]:
            with self.subTest(registered=registered, ids=ids):
                with self.assertRaisesRegex(ValueError, message):
                    coverage_report(registered, runner, ids)
        runner.assert_not_called()

    def test_bad_result_rejected(self):
        for rows, message in [
            ([result("a"), result("a", "difference")], "duplicate result"),
            ([result("x")], "unknown result"),
            ([result("b")], "unrequested result"),
            ([result("a", "not_run")], "invalid result status"),
            ([result("a", "compiled")], "invalid result status"),
            ([result("a", witness=None)], "seven string fields"),
            ([{"case_id": "a"}], "seven string fields"),
            (["a"], "seven string fields"),
            ({}, "results must be a list"),
            (None, "results must be a list"),
        ]:
            with self.subTest(rows=rows):
                with self.assertRaisesRegex(ValueError, message):
                    coverage_report(["a", "b"], Mock(return_value=rows), ["a"])

    def test_runner_failure_is_not_a_coverage_result(self):
        with self.assertRaisesRegex(RuntimeError, "runner failed"):
            coverage_report(["a"], Mock(side_effect=RuntimeError("runner failed")))

    def test_multiline_values_cannot_create_fake_groups(self):
        report = coverage_report(["a"], Mock(return_value=[
            result("a", "review", witness="证据\n[aligned] 1/1")]))
        self.assertIn('witness="证据\\n[aligned] 1/1"', report)
        self.assertIn("\n[aligned] 0/1\n", report)
        self.assertNotIn("\n[aligned] 1/1\n", report)

    def test_cli_uses_dependency_and_defaults_to_all(self):
        cases = types.ModuleType("norm_verify_cases")
        cases.list_cases = Mock(return_value=["b", "a"])
        cases.run_cases = Mock(return_value=[result("a", "partial")])
        with patch.dict(sys.modules, {"norm_verify_cases": cases}):
            for argv, expected in [([], ["a", "b"]), (["a"], ["a"])]:
                with self.subTest(argv=argv), redirect_stdout(io.StringIO()) as out:
                    main(argv)
                    self.assertIn("[partial] 1/2", out.getvalue())
                    cases.run_cases.assert_called_with(expected)
        self.assertEqual(cases.list_cases.call_count, 2)


if __name__ == "__main__":
    unittest.main()
