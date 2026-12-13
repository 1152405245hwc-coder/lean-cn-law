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
        self.assertGreaterEqual(len(pairs), 2079)
        self.assertTrue(all(len(s["matches"]) == 1 for r in pairs for s in r["sides"]))
        self.assertTrue(all(s["url"].startswith(review.MIRROR + self.data["edition"] + "/")
                            for r in pairs for s in r["sides"]))
        pilot = self.data["pilot"]
        self.assertEqual(pilot, review.sample(reversed(pairs)))
        available = Counter((r["dep"], r["band"]) for r in pairs if review.is_open(r))
        self.assertTrue(all(review.is_open(r) for r in pilot))
        self.assertEqual(Counter((r["dep"], r["band"]) for r in pilot),
                         {k: min(n, 5) for k, n in available.items()})
        self.assertEqual(review.sample([dict(r, status="independent") for r in pilot]), [])
        if pilot:
            subset = [dict(r, status="independent") if r == pilot[0] else r for r in pairs]
            self.assertNotIn(pilot[0]["id"], {r["id"] for r in review.sample(subset)})

    def test_distinct_evidence(self):
        semantic, _, numeric, static = self.data["groups"]
        ledger = json.loads(review.read(review.ROOT / "results/unified_defects_ledger.json"))
        merged = [r for r in semantic + numeric + static if r["dep"] != "行政法规"]
        self.assertEqual({r["id"] for r in merged}, {r["primary_id"] for r in ledger["items"]})
        self.assertEqual({i for r in merged for i in [r["id"], *r["aliases"]]},
                         {x["id"] for item in ledger["items"] for x in item["source_ids"]})
        self.assertTrue(all(not review.is_open(r) for r in merged if r.get("status") == "confirmed"))
        company = next(r for r in merged if "5656a4ef844e" in r["aliases"])
        self.assertFalse(review.is_open(company))
        self.assertIn("80a33f200367", company["aliases"])
        excerpt = next(x for x in company["other"] if x["id"] == "5656a4ef844e")
        self.assertEqual(excerpt["number"], 8)
        self.assertEqual(company["issue"], 443)
        self.assertTrue(excerpt["line"])
        self.assertTrue(any(x["kind"] == "opinion" for x in company["links"]))
        self.assertFalse(any("reviewStatus" in x for x in numeric))

    def test_month_boundary_scope_matches_live_ledger(self):
        from build_defect_ledger import build_ledger

        cid = "896a74238945"
        item = next(r for r in build_ledger()["items"] if r["primary_id"] == cid)
        record = next(r for group in self.data["groups"] for r in group if r["id"] == cid)
        self.assertEqual(record["headline"], item["title_zh"])
        self.assertEqual(record["summary"], item["summary_zh"])
        self.assertIn("窗口末月为2007年12月", record["summary"])
        self.assertIn("满一年节点恰在2008年1月", record["summary"])
        self.assertIn("2005年1月1日", record["example"])
        self.assertCountEqual(record["theorems"], item["lean_theorems"])
        self.assertIn("laborContract_art97_month_boundary", record["theorems"][0])
        self.assertTrue(any(t.endswith("art97_legacy_employee_sanction_vacuum") for t in record["theorems"]))
        line = review.read(review.ROOT / record["proof"]).splitlines()[record["line"] - 1]
        self.assertIn("theorem laborContract_art97_month_boundary", line)

    def test_review_is_explicit_versioned_and_reopenable(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d, "docs/review/links/test.jsonl")
            path.parent.mkdir(parents=True)
            def run(*kinds, edition="v1"):
                path.write_text("\n".join(json.dumps(dict(ids=["id"], edition=edition, kind=kind,
                    reviewer="person", reason="source", source="issues/443")) for kind in kinds),
                    encoding="utf-8")
                row = dict(id="merged", aliases=["id"], proof="exists", edition="v1")
                review.evidence(Path(d), [row])
                return row.get("status")

            self.assertIsNone(run("work", "opinion", "self"))
            self.assertEqual(run("independent", "adopted"), "adopted")
            self.assertEqual(run("independent", "adopted", "reopened"), "reopened")
            with self.assertRaises(ValueError):
                run("independent", edition="v0")
            with self.assertRaises(ValueError):
                run("adopted")

    def test_shared_claim_and_decision_follow_alias(self):
        row = dict(id="new")
        event = dict(issue=443, comment=123, note="note", kind="claim")
        review.attach_events({"old": row}, {"old": [event]})
        self.assertTrue(row["claimed"])
        self.assertTrue(review.is_open(row))
        review.attach_events({"old": row}, {"old": [dict(event, kind="decision", pr=123)]})
        self.assertFalse(review.is_open(row))
        self.assertEqual(row["links"][1]["source"], "issues/443#issuecomment-123")

    def test_bilingual_html_and_safe_content(self):
        data = dict(self.data, groups=[[dict(self.data["groups"][1][0], actor="</script><b>")]])
        for lang in ("en", "zh"):
            html = review.render(review.ROOT, data, lang, True)
            self.assertIn(r"\u003c/script>", html)
            self.assertNotIn("</script><b>", html)
            self.assertIn("assets/review.js", html)
            self.assertIn('class="lang-switch"', html)
            self.assertIn("themeToggle", html)

    def test_editorial_callout_and_scope_clarification(self):
        import build_site
        import sync_registry

        data = build_site._load_dashboard_data(review.ROOT)
        for lang in ("zh", "en"):
            defects_html = build_site.render_defects_center_page(lang, review.ROOT, data=data)
            self.assertIn('class="review-callout"', defects_html)
            self.assertIn('href="../pilot.html"', defects_html)
            self.assertIn('href="../review.html"', defects_html)
            self.assertNotIn('<p><a class="action-primary" href="../review.html">', defects_html)

            progress_html = sync_registry.render_portal_progress_html(data["metrics"], lang=lang)
            self.assertIn('class="review-callout"', progress_html)
            self.assertIn('href="pilot.html"', progress_html)
            self.assertIn('href="review.html"', progress_html)
            self.assertNotIn('<p><a class="action-secondary" href="review.html">', progress_html)

        review_js = review.read(review.ROOT / "site/assets/review.js")
        self.assertIn("rv-scope-note", review_js)
        self.assertIn("supplementary provision pairs, including pairs within one article", review_js)
        self.assertIn("补充的规范配对核对任务（含同条不同款）", review_js)
        self.assertIn("esc(data.reviewCenter)", review_js)
        for lang, prefix in (("zh", ""), ("en", "en/")):
            for portable in (False, True):
                html = review.render(review.ROOT, self.data, lang, False, portable=portable)
                data = json.loads(html.split('id="review-data">', 1)[1].split("</script>", 1)[0])
                base = "https://lean-cn-law.com/" + prefix if portable else ""
                self.assertEqual(data["reviewCenter"], base + "defects/index.html")
