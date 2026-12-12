"""Integration checks for the national legal-review pages."""
from collections import Counter
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import build_review as review


class ReviewTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = review.collect()

    def test_every_endpoint_and_sample(self):
        pairs = self.data["groups"][1]
        self.assertEqual(len(pairs), 2079)
        self.assertTrue(all(len(s["matches"]) == 1 for r in pairs for s in r["sides"]))
        self.assertTrue(all(s["url"].startswith(review.MIRROR + self.data["edition"] + "/")
                            for r in pairs for s in r["sides"]))
        pilot = self.data["pilot"]
        self.assertEqual(pilot, review.sample(reversed(pairs)))
        self.assertEqual(len(set(x["id"] for x in pilot)), 80)
        self.assertEqual(set(Counter((r["dep"], r["band"]) for r in pilot).values()), {5})

    def test_distinct_evidence(self):
        semantic, _, numeric, static = self.data["groups"]
        self.assertEqual((len(semantic), len(numeric), len(static)), (393, 36, 671))
        self.assertTrue(all(r["proof"] or r["related"] for r in numeric))
        self.assertTrue(all(r["proof"] for r in semantic if r["high"]))
        company = next(x for x in semantic if x["id"] == "5656a4ef844e")
        self.assertEqual(company["number"], 8)
        self.assertEqual(company["issue"], 443)
        self.assertTrue(company["line"])
        self.assertTrue(any(x["kind"] == "opinion" for x in company["links"]))
        self.assertFalse(any("reviewStatus" in x for x in numeric))

    def test_review_is_explicit_versioned_and_reopenable(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d, "docs/review/links/test.jsonl")
            path.parent.mkdir(parents=True)
            def run(*kinds, edition="v1"):
                path.write_text("\n".join(json.dumps(dict(ids=["id"], edition=edition, kind=kind,
                    reviewer="person", reason="source", source="issues/443")) for kind in kinds),
                    encoding="utf-8")
                row = dict(id="id", proof="exists", edition="v1")
                review.evidence(Path(d), [row])
                return row.get("status")

            self.assertIsNone(run("work", "opinion", "self"))
            self.assertEqual(run("independent", "adopted"), "adopted")
            self.assertEqual(run("independent", "adopted", "reopened"), "reopened")
            with self.assertRaises(ValueError):
                run("independent", edition="v0")
            with self.assertRaises(ValueError):
                run("adopted")

    def test_bilingual_html_and_safe_content(self):
        data = dict(self.data, pilot=[dict(self.data["pilot"][0], actor="</script><b>")])
        for lang in ("en", "zh"):
            html = review.render(review.ROOT, data, lang, True)
            self.assertIn(r"\u003c/script>", html)
            self.assertNotIn("</script><b>", html)
            self.assertIn("assets/review.js", html)
            self.assertIn('class="lang-switch"', html)
            self.assertIn("themeToggle", html)
