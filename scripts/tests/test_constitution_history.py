import hashlib
import json
import subprocess
import sys
import unittest
from pathlib import Path


HISTORY = Path(__file__).resolve().parents[2] / "corpus" / "constitution-history"


class ConstitutionHistoryTests(unittest.TestCase):
    def test_pinned_texts(self):
        records = json.loads((HISTORY / "sources.json").read_text(encoding="utf-8"))
        self.assertCountEqual((row["file"] for row in records),
                              (path.name for path in HISTORY.glob("*.txt")))
        for row in records:
            with self.subTest(file=row["file"]):
                digest = hashlib.sha256((HISTORY / row["file"]).read_bytes()).hexdigest()
                self.assertEqual(digest, row["body_sha256"])

    def test_lean_version_pins_match_independent_source_files(self):
        root = HISTORY.parents[1]
        subprocess.run(["lake", "build", "CnLaw.Semantics.Constitution.Editions"],
                       cwd=root, check=True, capture_output=True, text=True)
        code = """import CnLaw.Semantics.Constitution.Editions
open CnLaw.Semantics.Constitution
#eval IO.println (edition2004.corpusId ++ " " ++ edition2004.sha256)
#eval IO.println (edition2018.corpusId ++ " " ++ edition2018.sha256)
"""
        result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=root, input=code,
                                check=True, capture_output=True, text=True)
        lines = result.stdout.splitlines()
        self.assertEqual(len(lines), 2)
        for line, year in zip(lines, (2004, 2018)):
            name, sha = line.split()
            self.assertEqual(name, f"constitution-history/edition-{year}.txt")
            self.assertEqual(sha, hashlib.sha256((HISTORY / f"edition-{year}.txt").read_bytes()).hexdigest())

    def test_edition_replay(self):
        subprocess.run([sys.executable, "test_reconstruct.py"], cwd=HISTORY, check=True)
