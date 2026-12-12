"""Check the paths readers can follow in each language without JavaScript."""
from html.parser import HTMLParser
from pathlib import Path
import unittest
from urllib.parse import urlsplit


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
    def test_shared_navigation_and_language_switch(self):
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
            self.assertNotIn("SKILL.md", guide)
            self.assertNotIn(".agents/", guide)
