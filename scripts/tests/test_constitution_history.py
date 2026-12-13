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

    def test_edition_replay(self):
        subprocess.run([sys.executable, "test_reconstruct.py"], cwd=HISTORY, check=True)
