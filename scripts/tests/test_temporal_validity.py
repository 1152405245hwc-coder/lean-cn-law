"""Generator tests use existing reviewed data, never a second list of laws/dates."""
from pathlib import Path
import json
import hashlib
import copy
from datetime import date, timedelta
import shutil
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from generation.temporal_validity import render_validity_events, exact_commencement_date
from parsers import parse_single_markdown, extract_refs_for_corpus


class TemporalValidityGeneratorTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        manifest = json.loads((ROOT / "corpus/manifest.json").read_text(encoding="utf-8"))
        cls.editions = manifest["corpora"] + manifest.get("historical_editions", [])
        needed = {r["id"] for r in cls.editions if r.get("commencement_provisions")}
        needed |= {repeal["authority_id"] for row in cls.editions
                   for repeal in row.get("repealed_paragraphs", []) if repeal.get("authority_evidence")}
        needed |= {r["id"] for r in cls.editions if r.get("repealed_paragraphs")}
        cls.parsed = {r["id"]: parse_single_markdown(r["id"], ROOT / r["local_file"], r["local_file"])
                      for r in cls.editions if r["id"] in needed or r.get("format", "single_md") == "single_md"}
        cls.refs = [r for r in extract_refs_for_corpus({cid: {a.article_no: a for a in arts} for cid, arts in cls.parsed.items()})
                    if not r.is_external and r.resolved]
        cls.digests = {r["id"]: hashlib.sha256((ROOT / r["local_file"]).read_bytes()).hexdigest()
                       for r in cls.editions if r["id"] in needed}

    def test_registered_generation_is_reproducible(self):
        self.assertEqual(render_validity_events(ROOT, self.editions, self.parsed, self.refs, self.digests),
                         (ROOT / "CnLaw/Generated/ValidityEvents.lean").read_text(encoding="utf-8"))

    def test_unregistered_exact_commencement_is_found_without_model_quote(self):
        rendered = render_validity_events(ROOT, self.editions, self.parsed, self.refs, self.digests)
        row = next(r for r in self.editions if r["id"] == "annual_leave_regulation")
        self.assertFalse(row.get("commencement_provisions"))
        self.assertIn("review_annual_leave_regulation_2007_12_14_10_1", rendered)
        self.assertIn("本条例自2008年1月1日起施行。", rendered)
        self.assertIn("exact clause and version commencement metadata disagree", rendered)
        # Ordinary deadlines, other instruments and compound clauses are not
        # automatically classified by a date or a substring.
        for text in ("当事人应当自2026年7月1日起十日内申请。",
                     "该法自2026年7月1日起施行。",
                     "本法自2026年7月1日起施行。原规定同时废止。"):
            self.assertIsNone(exact_commencement_date(text), text)
        self.assertEqual(exact_commencement_date("本法自2026年7月1日起施行。"), "2026-07-01")

    def test_independent_date_and_blob_evidence_reject_mutations(self):
        for field in ("edition", "quotation", "mirror_blob", "article"):
            with self.subTest(field=field), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                shutil.copytree(ROOT / "corpus/catalog", root / "corpus/catalog")
                (root / "reports").mkdir()
                shutil.copy2(ROOT / "reports/national_300_skeleton_index.json", root / "reports/national_300_skeleton_index.json")
                p = root / "corpus/catalog/sources.json"
                data = json.loads(p.read_text(encoding="utf-8"))
                anchor = data["commencement_provisions"][0]
                if field == "edition":
                    index = json.loads((root / "reports/national_300_skeleton_index.json").read_text(encoding="utf-8"))
                    anchor[field] = next(r["effective_date"] for r in index["statutes"] if r["law_id"] == anchor["law_id"])
                elif field == "quotation":
                    anchor[field] += "?"
                elif field == "mirror_blob":
                    anchor[field] = "0" * 40
                else:
                    anchor[field] -= 1
                p.write_text(json.dumps(data, ensure_ascii=False), encoding="utf-8")
                with self.assertRaises(ValueError):
                    render_validity_events(root, self.editions, self.parsed, self.refs, self.digests, source_root=ROOT)

    def test_simultaneous_repeal_cannot_be_shifted(self):
        editions = copy.deepcopy(self.editions)
        rows = [r for law in editions for r in law.get("repealed_paragraphs", [])
                if r.get("authority_evidence", {}).get("timing") == "simultaneous_commencement"]
        self.assertTrue(rows)
        for row in rows:
            old = row["effective_date"]
            row["effective_date"] = (date.fromisoformat(old) + timedelta(days=1)).isoformat()
            with self.assertRaisesRegex(ValueError, "Simultaneous repeal"):
                render_validity_events(ROOT, editions, self.parsed, self.refs, self.digests)
            row["effective_date"] = old
            timing = row["authority_evidence"].pop("timing")
            with self.assertRaisesRegex(ValueError, "Simultaneous repeal"):
                render_validity_events(ROOT, editions, self.parsed, self.refs, self.digests)
            row["authority_evidence"]["timing"] = timing

    def test_partial_repeal_requires_exact_target_and_reason(self):
        for field in ("paragraph", "end_reason"):
            with self.subTest(field=field):
                editions = copy.deepcopy(self.editions)
                row = next(r for law in editions for r in law.get("repealed_paragraphs", []) if r.get("authority_evidence"))
                if field == "paragraph":
                    row["paragraph"] += 1
                    row["path"] = [row["paragraph"]]
                else:
                    row["end_reason"] = "expired"
                with self.assertRaisesRegex(ValueError, "Unverified partial repeal authority/target"):
                    render_validity_events(ROOT, editions, self.parsed, self.refs, self.digests)

    def test_catalog_date_conflict_cannot_silently_become_commencement(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            shutil.copytree(ROOT / "corpus/catalog", root / "corpus/catalog")
            (root / "reports").mkdir()
            p = root / "reports/national_300_skeleton_index.json"
            data = json.loads((ROOT / "reports/national_300_skeleton_index.json").read_text(encoding="utf-8"))
            anchor = json.loads((root / "corpus/catalog/sources.json").read_text(encoding="utf-8"))["commencement_provisions"][0]
            next(r for r in data["statutes"] if r["law_id"] == anchor["law_id"])["effective_date"] = anchor["edition"]
            p.write_text(json.dumps(data, ensure_ascii=False), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "Unresolved national date/source claim"):
                render_validity_events(root, self.editions, self.parsed, self.refs, self.digests, source_root=ROOT)


if __name__ == "__main__":
    unittest.main()
