"""Exhaustive selection and required-check contract for parallel regression CI."""
import importlib.util
import os
import shutil
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
spec = importlib.util.spec_from_file_location(
    "run_regressions", ROOT / "scripts/verification/run_regressions.py"
)
runner = importlib.util.module_from_spec(spec)
spec.loader.exec_module(runner)


class RegressionShardTests(unittest.TestCase):
    def test_partition_is_exhaustive_disjoint_and_keeps_order(self):
        tests = [unittest.FunctionTestCase(lambda: None, description=str(i)) for i in range(12)]
        # Give deterministic distinct test IDs, as in unittest discovery.
        for i, case in enumerate(tests):
            case.id = lambda i=i: f"test_{i:02}"
        selected = [runner.partition(tests, i, 3) for i in range(3)]
        self.assertEqual(sorted(t.id() for shard in selected for t in shard),
                         sorted(t.id() for t in tests))
        self.assertTrue(all(shard == [t for t in tests if t in shard] for shard in selected))
        self.assertEqual([len(s) for s in selected], [4, 4, 4])
        with self.assertRaisesRegex(ValueError, "duplicate"):
            runner.partition([tests[0], tests[0]], 0, 3)
        with self.assertRaisesRegex(ValueError, "empty"):
            runner.partition(tests[:1], 1, 3)
        with self.assertRaisesRegex(ValueError, "index"):
            runner.partition(tests, 3, 3)

    def test_required_aggregate_never_accepts_non_success(self):
        workflow = (ROOT / ".github/workflows/ci.yml").read_text()
        aggregate = workflow.split("\n  verify:\n", 1)[1].split("\n  verify-national:\n", 1)[0]
        self.assertIn("needs: [verify-core, verify-regressions, verify-advisory]", aggregate)
        self.assertIn("if: always()", aggregate)
        self.assertIn("CORE: ${{ needs.verify-core.result }}", aggregate)
        self.assertIn("REGRESSIONS: ${{ needs.verify-regressions.result }}", aggregate)
        self.assertIn("ADVISORY: ${{ needs.verify-advisory.result }}", aggregate)
        self.assertIn("EVENT: ${{ github.event_name }}", aggregate)
        gate = "\n".join(line.strip() for line in aggregate.split("run: |", 1)[1].splitlines())
        self.assertIn('if [ "$CORE" != success ] || [ "$REGRESSIONS" != success ]; then exit 1; fi', gate)
        self.assertIn('pull_request) test "$ADVISORY" = success ;;', gate)
        self.assertIn('push|workflow_dispatch) test "$ADVISORY" = skipped ;;', gate)
        self.assertIn("needs: [verify, verify-national]", workflow)
        self.assertIn("SHARD: ${{ strategy.job-index }}", workflow)
        self.assertIn("SHARD_COUNT: ${{ strategy.job-total }}", workflow)
        self.assertIn('--index "$SHARD" --count "$SHARD_COUNT"', workflow)
        advisory = workflow.split("\n  verify-advisory:\n", 1)[1].split("\n  # Retain", 1)[0]
        self.assertIn("if: github.event_name == 'pull_request'", advisory)
        self.assertEqual(advisory.count("continue-on-error: true"), 2)
        self.assertIn("check_semantics_conformance.py --inventory", advisory)
        self.assertIn("build_norm_verify.py --check", advisory)
        self.assertIn("lake build CnLaw.Generated.NormVerify CnLawNormVerify", advisory)
        shell = shutil.which("sh")
        if not shell:
            return  # CI is POSIX; retain the structural assertions on native Windows.
        statuses = ("success", "failure", "cancelled", "skipped")
        for event in ("pull_request", "push", "workflow_dispatch"):
            for core in statuses:
                for regressions in statuses:
                    for advisory_result in statuses:
                        expected_advisory = "success" if event == "pull_request" else "skipped"
                        result = subprocess.run([shell, "-c", gate], stdout=subprocess.DEVNULL,
                            env={**os.environ, "CORE": core, "REGRESSIONS": regressions,
                                 "ADVISORY": advisory_result, "EVENT": event}, check=False)
                        self.assertEqual(result.returncode == 0,
                            core == regressions == "success" and advisory_result == expected_advisory)


if __name__ == "__main__":
    unittest.main()
