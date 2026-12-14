"""Practice evidence must never promote or reclassify a review question."""
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import practice_portal as portal


class PracticePortalTests(unittest.TestCase):
    def test_strict_identity_and_missing(self):
        record = {"id": "audit:key", "slug": "failed"}
        ledger = {"items": [{"id": prefix + ":key", "primary_id": "key"}
                            for prefix in ("audit", "other")]}
        output = portal.summary(ledger, {"key": record}, True)
        self.assertIn("1 / 2", output)
        self.assertIn('practice=failed"><strong>1</strong>', output)
        self.assertIn('practice=missing"><strong>1</strong>', output)
        self.assertIn('practice=insufficient"><strong>0</strong>', output)

    def test_report_and_invalid_rows(self):
        root = Path(__file__).resolve().parents[2]
        rows = portal.read_verdicts(root)
        self.assertEqual(rows["7656e5a94321"]["slug"], "failed")
        self.assertNotIn("review_bucket", rows["7656e5a94321"])
        first = json.loads((root / portal.REPORT).read_text(encoding="utf-8").splitlines()[0])
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / portal.REPORT
            path.parent.mkdir(parents=True)
            for batch in ([first, first], [dict(first, status="confirmed")],
                          [dict(first, public_sources=["javascript:alert(1)"])]):
                path.write_text("\n".join(map(json.dumps, batch)), encoding="utf-8")
                with self.assertRaises(ValueError):
                    portal.read_verdicts(Path(tmp))
