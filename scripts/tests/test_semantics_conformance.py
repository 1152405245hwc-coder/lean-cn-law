"""Regression probes for the compiled architecture audit, using isolated fixture modules."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
MODULE = "CnLaw.Semantics.Shared.ArchitectureTestFixture"


class ConformanceTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        subprocess.run(["lake", "build", "CnLaw.Kernel.LegalModel.Attributes"], cwd=ROOT, check=True)

    def audit(self, body):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = root / (MODULE.replace(".", "/") + ".lean")
            source.parent.mkdir(parents=True)
            for entry in (ROOT / ".lake/build/lib/lean/CnLaw").iterdir():
                if entry.name != "Semantics":
                    (root / "CnLaw" / entry.name).symlink_to(entry)
            source.write_text("import CnLaw.Kernel.LegalModel.Attributes\nopen CnLaw\n" + body)
            subprocess.run(["lake", "env", "lean", "--root=" + tmp, "-o", str(source.with_suffix(".olean")), str(source)],
                           cwd=ROOT, check=True, capture_output=True, text=True)
            driver = root / "Audit.lean"
            driver.write_text("import " + MODULE + "\n" +
                              (ROOT / "scripts/check_semantics_conformance.lean").read_text() +
                              f'\n#eval auditSemantics ["{MODULE}"] "{tmp}"\n')
            env = os.environ.copy()
            env["LEAN_PATH"] = tmp + os.pathsep + subprocess.check_output(
                ["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True).strip()
            return subprocess.run(["lean", str(driver)], cwd=ROOT, env=env,
                                  capture_output=True, text=True)

    def test_shared_requires_classification_and_bound_models(self):
        result = self.audit('''
namespace Probe
def unbound : Nat := 3
@[legal_auxiliary "pure arithmetic"] def helper (x : Nat) := x + 1
@[legal_model] def markedButUnbound : Nat := 7
private def privateUnbound : Nat := 8
end Probe
''')
        self.assertNotEqual(result.returncode, 0)
        for message in ("Probe.unbound: unclassified", "Probe.markedButUnbound: no complete",
                        "privateUnbound: unclassified", "REVIEW auxiliary Probe.helper"):
            self.assertIn(message, result.stdout)

    def test_pending_source_and_pure_helper(self):
        result = self.audit('''
namespace Probe
@[legal_auxiliary "pure arithmetic"] def helper (x : Nat) := x + 1
@[legal_source] def pendingSource : LawSource.SourceText :=
  ⟨⟨.pending "fixture" "Fixture only", "2020-01-01", ⟨1,0⟩, "1"⟩, "Synthetic text"⟩
end Probe
''')
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_complete_model_and_missing_reading(self):
        body = """
namespace Probe
@[legal_model] def threshold : Nat := 3
@[legal_model] def binding : LegalModel Nat :=
  ⟨{ source := ⟨⟨.pending "fixture" "Fixture only", "2020-01-01", ⟨1,0⟩, "1"⟩, "Synthetic text"⟩
     methods := [.literal]
     conclusion := "Synthetic threshold"
     scopeNote := "Synthetic scope" }, threshold⟩
end Probe
"""
        good = self.audit(body)
        self.assertEqual(good.returncode, 0, good.stdout + good.stderr)
        bad = self.audit(body.replace('conclusion := "Synthetic threshold"', 'conclusion := ""'))
        self.assertNotEqual(bad.returncode, 0)
        self.assertIn("incomplete interpretation/source", bad.stdout)

    def test_incomplete_source(self):
        result = self.audit('''
@[legal_source] def badSource : LawSource.SourceText :=
  ⟨⟨.pending "fixture" "Fixture only", "", ⟨1,0⟩, "1"⟩, "Synthetic text"⟩
''')
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("incomplete source anchor", result.stdout)


if __name__ == "__main__":
    unittest.main()
