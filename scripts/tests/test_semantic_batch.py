"""Review feedback measures changes to registrations, independent of shard layout."""

from io import BytesIO
import json
from pathlib import Path
import sys
import tarfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from semantic_batch import base_records, summarize


def row(number: int, article: str = "1") -> dict[str, str]:
    return {"law_id": f"cn_02_{number:03}", "article": article}


class SemanticBatchTests(unittest.TestCase):
    def test_existing_articles_and_new_laws_are_separate(self):
        prior = [row(1), row(2)]
        current = [row(1), row(1, "2"), row(1, "2"), row(3), row(3, "2")]
        report = summarize(prior, current, 4)
        self.assertIn("2 → 2 / 4", report)
        self.assertIn("First registrations **1**", report)
        self.assertIn("Additional articles in existing laws **1**", report)
        self.assertIn("lost registrations **1**", report)
        self.assertIn("Laws needed for a majority **1**", report)

    def test_first_majority_and_shard_moves(self):
        after = [row(i) for i in range(151)]
        report = summarize(after[::-1], after, 300)
        self.assertNotIn("Laws needed for a majority", report)
        self.assertNotIn("距过半", report)
        self.assertIn("Current coverage **50.3%**", report)
        self.assertIn("First registrations **0**", report)
        self.assertIn("Additional articles in existing laws **0**", report)
        self.assertNotIn("lost registrations", report)

    def test_base_without_shards(self):
        with patch("semantic_batch.subprocess.check_output", side_effect=[b"abc", b""]):
            self.assertEqual(base_records("HEAD"), [])

    def test_reads_only_root_json_shards_from_base_tree(self):
        buf = BytesIO()
        with tarfile.open(fileobj=buf, mode="w") as archive:
            for key, name in enumerate(["intro.md", "a.json", "b.json", "extra/c.json"]):
                content = json.dumps([row(key)]).encode()
                entry = tarfile.TarInfo(name)
                entry.size = len(content)
                archive.addfile(entry, BytesIO(content))
        with patch("semantic_batch.subprocess.check_output", side_effect=[b"abc", b"tree", buf.getvalue()]):
            self.assertEqual(base_records("HEAD"), [row(1), row(2)])
