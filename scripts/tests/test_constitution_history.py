import hashlib
import json
import subprocess
import re
import unicodedata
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

    def test_version_identity_keys_match_pinned_adoption_headers(self):
        # Amendment decisions identify the resulting edition, not a reconstructed
        # full edition or an automatically inferred commencement date.
        paths = ["edition-1954.txt", "edition-1975.txt", "edition-1978.txt",
                 "amendment-1979.txt", "amendment-1980.txt", "edition-1982.txt",
                 "amendment-1988.txt", "amendment-1993.txt", "amendment-1999.txt",
                 "amendment-2004.txt", "amendment-2018.txt"]
        pins = {row["file"]: row["body_sha256"] for row in
                json.loads((HISTORY / "sources.json").read_text(encoding="utf-8"))}
        expected = []
        for name in paths:
            raw = (HISTORY / name).read_bytes()
            self.assertEqual(hashlib.sha256(raw).hexdigest(), pins[name])
            header = unicodedata.normalize("NFKC", "\n".join(raw.decode("utf-8").splitlines()[:2]))
            match = re.search(r"(\d{4})年(\d{1,2})月(\d{1,2})日", header)
            self.assertIsNotNone(match, name)
            y, m, d = map(int, match.groups())
            expected.append(f"{y:04d}-{m:02d}-{d:02d}")
        root = HISTORY.parents[1]
        subprocess.run(["lake", "build", "CnLaw.Semantics.Constitution.Editions"],
                       cwd=root, check=True, capture_output=True, text=True)
        code = """import CnLaw.Semantics.Constitution.Editions
open CnLaw.Semantics.Constitution
#eval IO.println (String.intercalate "\\n" constitutionFamily.keys)
"""
        result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=root,
                                input=code, check=True, capture_output=True, text=True)
        self.assertEqual(result.stdout.splitlines(), expected)

    def test_edition_replay(self):
        subprocess.run([sys.executable, "test_reconstruct.py"], cwd=HISTORY, check=True)
