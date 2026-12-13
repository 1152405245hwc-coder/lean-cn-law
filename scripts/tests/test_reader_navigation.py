"""Check the paths readers can follow in each language without JavaScript."""
from html.parser import HTMLParser
from pathlib import Path
import sys
import tempfile
import unittest
from urllib.parse import urlsplit
from xml.etree import ElementTree


sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import build_review

SITE = Path(__file__).resolve().parents[2] / "site"
ORDER = ["index.html", "docs/about-lean.html", "public/index.html", "research/index.html",
         "docs/roadmap.html", "docs/dashboard.html", "defects/index.html", "docs/contributing.html"]


class Links(HTMLParser):
    def __init__(self, path):
        super().__init__()
        self.nav = []
        self.active = []
        self.in_nav = False
        self.local = []
        self.lang = None
        self.feed(path.read_text(encoding="utf-8"))

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        if tag == "nav":
            self.in_nav = attrs.get("class") == "header-nav"
        if tag != "a" or "href" not in attrs:
            return
        link = urlsplit(attrs["href"])
        if link.scheme or not link.path:
            return
        self.local.append(link)
        if attrs.get("class") == "lang-switch":
            self.lang = link.path
        elif self.in_nav:
            self.nav.append(link.path)
            if attrs.get("aria-current") == "page":
                self.active.append(link.path)

    def handle_endtag(self, tag):
        if tag == "nav":
            self.in_nav = False


class ReaderNavigationTests(unittest.TestCase):
    def test_dashboard_comparisons_and_mobile_labels(self):
        for root in (SITE, SITE / "en"):
            page = (root / "docs/dashboard.html").read_text(encoding="utf-8")
            tables = {}
            for block in page.split('<div class="dashboard-table ')[1:]:
                name, markup = block.split('">', 1)
                table = ElementTree.fromstring(markup.split("</div>", 1)[0])
                headings = [h.text for h in table.findall("thead/tr/th")]
                rows = table.findall("tbody/tr")
                for row in rows:
                    self.assertIsNotNone(row.find('th[@scope="row"]'))
                    labels = [s.text for s in row.findall('td/span[@class="cell-label"]')]
                    self.assertEqual(labels, headings[1:])
                tables[name] = rows
            self.assertEqual(set(tables), {"layers", "coverage", "reviews", "channels", "audit"})
            self.assertEqual([r.findtext("th") for r in tables["coverage"]],
                             [r.findtext("th") for r in tables["reviews"]])
            for row in tables["reviews"][:-1]:
                review, discussion = row.findall(".//a")
                self.assertIn("defects/index.html?dept=", review.get("href"))
                self.assertIn("/issues/", discussion.get("href"))

    def test_shared_navigation_and_language_switch(self):
        # Deployment builds the review pages. Check a fresh copy even if a local build exists.
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        generated = Path(temporary.name)
        build_review.build(destination=generated)
        for root, other in [(SITE, SITE / "en"), (SITE / "en", SITE)]:
            for name in ORDER + ["docs/developer-guide.html", "docs/maintainer-playbook.html",
                                 "docs/audit-log.html", "research/phase-3.html"]:
                with self.subTest(root=root, page=name):
                    page = root / name
                    links = Links(page)
                    destinations = [(page.parent / href).resolve() for href in links.nav]
                    self.assertEqual(destinations, [root / target for target in ORDER])
                    self.assertEqual((page.parent / links.lang).resolve(), other / name)
                    if name in ORDER:
                        self.assertEqual([(page.parent / a).resolve() for a in links.active], [page])
                    if name in ORDER[:4] + ["docs/contributing.html"]:
                        for link in links.local:
                            dest = (page.parent / link.path).resolve()
                            if dest in (root / "review.html", root / "pilot.html"):
                                dest = generated / dest.relative_to(SITE)
                                self.assertIn('id="review-data"', dest.read_text(encoding="utf-8"))
                            self.assertTrue(dest.is_file(), dest)
                            if link.fragment:
                                self.assertIn(f'id="{link.fragment}"', dest.read_text(encoding="utf-8"))

    def test_home_and_participation_guide(self):
        for root in (SITE, SITE / "en"):
            home = (root / "index.html").read_text(encoding="utf-8")
            sections = ["public-reports", "research-reports", "progress", "project"]
            positions = [home.index(f'id="{s}"') for s in sections]
            self.assertEqual(positions, sorted(positions))
            hero = home.split('<section class="portal-hero">')[1].split("</section>")[0]
            title = ("中国法律体系形式化建模与立法验证" if root == SITE else
                     "Formal Modeling and Legislative Verification of Chinese Law")
            self.assertIn(f"<h1>{title}</h1>", hero)
            self.assertIn('class="action-primary" href="docs/about-lean.html"', hero)
            self.assertLess(hero.index("public/phase-2.html"), hero.index("docs/dashboard.html"))
            self.assertLess(hero.index("docs/dashboard.html"), hero.index("defects/index.html"))
            guide = (root / "docs/contributing.html").read_text(encoding="utf-8")
            for template in ("defect_lead", "legal_review", "statute_track"):
                self.assertIn(f"issues/new?template={template}.yml", guide)
            self.assertIn(".agents/skills/lean-cn-law-start/SKILL.md", guide)
            self.assertIn("AGENTS.md", guide)
            self.assertNotIn("repo-only:", guide)
