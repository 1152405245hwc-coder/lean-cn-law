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
        self.assertIn("needs: [verify-core, verify-regressions]", aggregate)
        self.assertIn("if: always()", aggregate)
        self.assertIn("CORE: ${{ needs.verify-core.result }}", aggregate)
        self.assertIn("REGRESSIONS: ${{ needs.verify-regressions.result }}", aggregate)
        gate = next(line.strip() for line in aggregate.splitlines()
                    if line.strip().startswith('test "$CORE"'))
        self.assertEqual(gate, 'test "$CORE" = success && test "$REGRESSIONS" = success')
        self.assertIn("needs: [verify, verify-national]", workflow)
        self.assertIn("SHARD: ${{ strategy.job-index }}", workflow)
        self.assertIn("SHARD_COUNT: ${{ strategy.job-total }}", workflow)
        self.assertIn('--index "$SHARD" --count "$SHARD_COUNT"', workflow)
        shell = shutil.which("sh")
        if not shell:
            return  # CI is POSIX; retain the structural assertion on native Windows.
        for core in ("success", "failure", "cancelled", "skipped"):
            for regressions in ("success", "failure", "cancelled", "skipped"):
                result = subprocess.run([shell, "-c", gate],
                    env={**os.environ, "CORE": core, "REGRESSIONS": regressions}, check=False)
                self.assertEqual(result.returncode == 0, core == regressions == "success")


if __name__ == "__main__":
    unittest.main()
