"""No endpoint, model, API key, or prebuilt project modules required."""
from copy import deepcopy
import json
from pathlib import Path
import shutil
import subprocess
import sys
import unittest
from unittest.mock import Mock, patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import semantic_llm_repair as agent

WINDOW, RATE, _ = agent.DEV
GOOD = {"a": 2, "b": 0, "c": 3}
BAD = {"a": 1, "b": 0, "c": 2}


def answer(*objects):
    return Mock(side_effect=[json.dumps(obj) for obj in objects])


def audit(name):
    return f"'{name}' does not depend on any axioms"


class PolicyTests(unittest.TestCase):
    def test_only_bounded_natural_numbers_can_enter_goals(self):
        for item in (None, {}, [], dict(GOOD, tactic="trivial"), dict(GOOD, a=0), dict(GOOD, c=0),
                     dict(GOOD, b=3), dict(GOOD, a=1_000_001), dict(GOOD, a=-1), dict(GOOD, a=True),
                     dict(GOOD, a=2.0), dict(GOOD, a="1\n#eval 7")):
            with self.subTest(item=item), self.assertRaises(ValueError):
                agent.predicate(RATE, "x", "y", item)
        for lo, hi in [(0, None), (4, 2), (False, 3), (None, None), (1, "null")]:
            with self.assertRaises(ValueError):
                agent.validate(WINDOW, dict(lower=lo, upper=hi))
        self.assertIn("3 ≤ x", agent.predicate(WINDOW, "x", "y", dict(lower=3, upper=None)))
        with self.assertRaises(ValueError):
            agent.strict_json('{"a": 2, "a": 1}')

    def test_failed_search_is_not_a_proof_or_refutation(self):
        with patch.object(agent, "lean", side_effect=[(1, "omega could not prove the goal"), (0, "[]")]):
            self.assertEqual(agent.verify(RATE, BAD)["status"], "unresolved")

    def test_uncertified_counterexample_is_discarded(self):
        for output in [(1, "wrong"), (0, ""), (0, "'discrepancy' depends on axioms: [bad]")]:
            with patch.object(agent, "lean", side_effect=[(0, "[[1,1,0]]"), output]), \
                    self.assertRaises(agent.Failure):
                agent.refute(RATE, BAD)
        with patch.object(agent, "lean", side_effect=[(0, "[[1,1,0]]"), (0, audit("discrepancy")),
                                                      (1, "stale")]), self.assertRaises(agent.Failure):
            agent.refute(RATE, BAD)

    def test_fixture_budget_and_summary(self):
        for suffix, suite, count in [("dev", agent.DEV, 3), ("eval", agent.EVAL, 2),
                                     ("recovery", agent.EVAL, 5)]:
            path = Path(__file__).parent / "fixtures" / f"semantic_llm_{suffix}.json"
            data = agent.strict_json(path.read_bytes())
            self.assertEqual([p.name for p in suite], [r["case"] for r in data["cases"]])
            self.assertEqual(data["summary"], agent.summarize(data["cases"]))
            self.assertEqual(data["summary"]["proved"], count)
            for row in data["cases"]:
                self.assertLessEqual(len(row["attempts"]), data["rounds"])

    def test_stale_import_missing_audit_and_unrelated_errors_fail_closed(self):
        for results in [[(0, "")], [(1, "type mismatch")],
                        [(0, audit("inverse_subsidy")), (1, "stale module")],
                        [(0, audit("inverse_subsidy")), (0, audit("wrong"))]]:
            with patch.object(agent, "lean", side_effect=results), self.assertRaises(agent.Failure):
                agent.verify(RATE, GOOD)

    def test_timeout_has_no_certificate(self):
        with patch.object(subprocess, "run", side_effect=subprocess.TimeoutExpired("lean", 60)):
            row = agent.solve(RATE, answer(GOOD), 1)
        self.assertEqual(row["status"], "inconclusive")
        self.assertFalse(row["attempts"])

    def test_observation_shape_and_nonvacuity(self):
        for log in ("[0]", "[true]", json.dumps([10] * len(WINDOW.samples))):
            with patch.object(agent, "lean", return_value=(0, log)), self.assertRaises(agent.Failure):
                agent.sample(WINDOW)

    def test_duplicates_spend_budget_without_rerunning_lean(self):
        model = answer(BAD, BAD, BAD)
        with patch.object(agent, "sample", return_value=[[1, 0]]), \
                patch.object(agent, "verify", return_value={"status": "unresolved", "feedback": "unknown"}) as check:
            row = agent.solve(RATE, model, 3)
        self.assertEqual(row["status"], "exhausted")
        self.assertEqual(model.call_count, 3)
        check.assert_called_once()
        self.assertEqual(row["attempts"][-1]["status"], "duplicate")

    def test_protocol_errors_dont_count_as_kernel_repairs(self):
        with patch.object(agent, "sample", return_value=[[1, 0]]), \
                patch.object(agent, "verify", return_value={"status": "proved"}) as check:
            row = agent.solve(RATE, answer({"a": "#eval 7"}, GOOD), 2)
        check.assert_called_once_with(RATE, GOOD)
        self.assertNotIn("#eval", json.dumps(row))
        stats = agent.summarize([row])
        self.assertEqual((stats["first_pass"], stats["proved"], stats["repaired_after_refutation"]), (0, 1, 0))

    def test_feedback_and_budget_recovery(self):
        examples = [[1, 0], [200, 10], [300, 15]]
        trace = [{"status": "refuted", "feedback": {"x": 119, "should_be_inside": False}}]
        self.assertNotIn("creditedMonths", agent.messages(WINDOW, examples, [])[1]["content"])
        self.assertIn("120 <= lower", agent.messages(WINDOW, examples, trace)[1]["content"])
        self.assertIn("creditedMonths", agent.messages(WINDOW, examples, trace * 4)[1]["content"])

    def test_replay_uses_only_proposals_and_rechecks_every_claim(self):
        with patch.object(agent, "sample", return_value=[[1, 0]]), \
                patch.object(agent, "verify", return_value={"status": "proved", "lean": "safe"}) as check:
            row = agent.solve(RATE, answer(None, GOOD), 2)
            self.assertEqual(agent.replay(RATE, row, 2), row)
            tampered = deepcopy(row)
            tampered["attempts"][-1]["lean"] = "#eval 123"
            with self.assertRaises(ValueError):
                agent.replay(RATE, tampered, 2)
            self.assertEqual(check.call_count, 3)
            check.assert_called_with(RATE, GOOD)
            with self.assertRaises(ValueError):
                agent.replay(RATE, row, 1)


class TransportTests(unittest.TestCase):
    @patch.object(agent.http.client, "HTTPConnection")
    def test_local_only_and_token_budget(self, connection):
        response = connection.return_value.getresponse.return_value
        response.status = 200
        response.read.return_value = b'{"choices":[{"finish_reason":"stop","message":{"content":"{}"}}]}'
        self.assertEqual(agent.LocalModel(8123, "test")([]), "{}")
        connection.assert_called_once_with("127.0.0.1", 8123, timeout=45)
        method, path, body, headers = connection.return_value.request.call_args.args
        self.assertEqual((method, path), ("POST", "/v1/chat/completions"))
        self.assertEqual(json.loads(body)["max_tokens"], agent.OUTPUT_TOKENS)
        self.assertNotIn("Authorization", headers)
        connection.return_value.close.assert_called_once()

    @patch.object(agent.http.client, "HTTPConnection")
    def test_redirects_truncation_and_provider_failures(self, connection):
        response = connection.return_value.getresponse.return_value
        for status, body in [(302, b""), (500, b""), (200, b"x" * (agent.MAX_BYTES + 1)),
                             (200, b'{"choices":[{"finish_reason":"length","message":{"content":"{}"}}]}'),
                             (200, b"{}"), (200, b"invalid")]:
            response.status, response.read.return_value = status, body
            with self.assertRaises(agent.Failure):
                agent.LocalModel(8123, "test")([])
        connection.return_value.getresponse.side_effect = TimeoutError("private data")
        with self.assertRaisesRegex(agent.Failure, "^invalid or unavailable model endpoint$"):
            agent.LocalModel(8123, "test")([])


@unittest.skipUnless(shutil.which("lake"), "Lean toolchain required")
class RealLeanTests(unittest.TestCase):
    def test_bad_law_counterexample_then_corrected_law(self):
        # Self-contained fixture, no import cache or network dependency.
        source = "import Init\nnamespace Toy\ndef amount (x : Nat) : Nat := 5 * x / 7\nend Toy\n"

        class Toy(agent.Problem):
            scope = "open Toy\n"
            header = source + scope
            path = Mock(read_text=Mock(return_value=source))

        problem = Toy("toy", "Toy", "Toy.amount", (1, 3, 7))
        model = answer(BAD, {"a": 5, "b": 0, "c": 7})
        row = agent.solve(problem, model, 2)
        self.assertEqual(row["status"], "proved", row)
        self.assertEqual(row["attempts"][0]["status"], "refuted")
        self.assertIn("should_hold", model.call_args.args[0][1]["content"])
        self.assertIn("inverse_toy", row["attempts"][1]["audit"])
        self.assertEqual(agent.summarize([row])["repaired_after_refutation"], 1)
