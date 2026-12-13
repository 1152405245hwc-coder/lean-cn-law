"""Exercise the shared Lean lookup diagnostics against real norm data.

Run explicitly: python3 scripts/tests/norm_verify_lookup_e2e.py
This test is opt-in because it builds Lean dependencies, potentially including
large national modules; default unittest discovery must not trigger that build.
"""

from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[2]
LEAN = r'''
import CnLawNormVerify.Pairing

open CnLaw CnLaw.LawSource NormSemanticsPilot

private def atPosition (p : Provision) (i : Item) : Bool :=
  i.loc.sec.articleId == p.article && i.loc.path == p.paragraph

private def emit (label : String) (p : Provision) (s : Snapshot) : IO Unit :=
  IO.println (label ++ "=" ++ pairingReason (lookup p s))

def main : IO Unit := do
  IO.println ("baseline=" ++ pairingReason (lookup art192p1 civilCode))
  let [first] := civilCode.items.filter (atPosition art192p1)
    | throw (IO.userError "expected exactly one real Art. 192(1) item")
  let [second] := civilCode.items.filter (atPosition art192p2)
    | throw (IO.userError "expected exactly one real Art. 192(2) item")
  let unread := { first with read := false }
  let empty := { first with rules := [] }
  let invalid := { first with loc := { first.loc with idx := none } }
  let foreignSec := { first.loc.sec with lawId := "fixture-other-law" }
  let foreignItem := { first with loc := { first.loc with sec := foreignSec } }
  let otherSec := { first.loc.sec with articleSuffix := 1 }
  let otherArticle := { first with loc := { first.loc with sec := otherSec } }
  let decoys := [second, invalid, foreignItem, otherArticle]
  let missing := { civilCode with items := decoys }
  let unique := { civilCode with items := first :: decoys }
  let duplicate := { civilCode with items := [first, first] }
  let mixed := { civilCode with items := [first, unread] }

  emit "wrongEdition" art192p1 { civilCode with edition := "fixture-other-edition" }
  emit "wrongLaw" { art192p1 with law := .registered "fixture-other-law" } civilCode
  emit "unregisteredLaw" { art192p1 with law := .pending civilCode.law "中华人民共和国民法典" } civilCode
  emit "missing" art192p1 missing
  emit "missingReversed" art192p1 { missing with items := missing.items.reverse }
  emit "duplicate" art192p1 duplicate
  emit "unread" art192p1 { civilCode with items := [unread] }
  emit "empty" art192p1 { civilCode with items := [empty] }
  emit "unreadEmpty" art192p1 { civilCode with items := [{ empty with read := false }] }
  emit "unique" art192p1 unique
  emit "uniqueReversed" art192p1 { unique with items := unique.items.reverse }
  emit "fullReversed" art192p1 { civilCode with items := civilCode.items.reverse }
  emit "mixed" art192p1 mixed
  emit "mixedReversed" art192p1 { mixed with items := mixed.items.reverse }
  emit "wrongEditionDuplicate" art192p1 { duplicate with edition := "fixture-other-edition" }
'''


class NormVerifyLookupE2ETests(unittest.TestCase):
    @unittest.skipUnless(shutil.which("lake"), "Lake is required for Lean lookup E2E")
    def test_pairing_reason(self):
        # Pairing need not be imported by the library's root module.
        self.run_lake("build", "CnLawNormVerify.Pairing", timeout=600)
        with tempfile.TemporaryDirectory(prefix="norm-lookup-") as tmp:
            source = Path(tmp) / "LookupRegression.lean"
            source.write_text(LEAN, encoding="utf-8", newline="\n")
            stdout = self.run_lake("env", "lean", "--run", str(source), timeout=120)

        self.assertEqual(stdout.splitlines(), [
            "baseline=candidates",
            "wrongEdition=unavailableEdition",
            "wrongLaw=unavailableEdition",
            "unregisteredLaw=unregisteredLaw",
            "missing=missingPosition",
            "missingReversed=missingPosition",
            "duplicate=ambiguousPosition",
            "unread=unreadPosition",
            "empty=emptyRules",
            "unreadEmpty=unreadPosition",
            "unique=candidates",
            "uniqueReversed=candidates",
            "fullReversed=candidates",
            "mixed=ambiguousPosition",
            "mixedReversed=ambiguousPosition",
            "wrongEditionDuplicate=unavailableEdition",
        ])

    def run_lake(self, *args, timeout):
        result = subprocess.run(
            ["lake", *args], cwd=ROOT, capture_output=True,
            encoding="utf-8", timeout=timeout,
        )
        self.assertEqual(result.returncode, 0, (
            f"lake {args!r} failed ({result.returncode})\n"
            f"stdout:\n{result.stdout}\nstderr:\n{result.stderr}"
        ))
        return result.stdout


if __name__ == "__main__":
    unittest.main()
