"""Check bilingual reader navigation with and without JavaScript."""
from html import escape
from html.parser import HTMLParser
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from urllib.parse import urlsplit
from xml.etree import ElementTree


sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import build_review
import build_site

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
    def test_rendered_dashboard_progress(self):
        # The shared dashboard snapshots may stay at the base revision until the next sync.
        data = build_site._load_dashboard_data()
        for lang in ("zh", "en"):
            page = build_site.render_dashboard_page(lang, data=data)
            overview = page.split('<section id="overview">')[1].split("</section>")[0]
            facts, details = overview.split('<details class="reading-stats">')
            self.assertIn('class="dashboard-facts"', facts)
            self.assertIn('class="progress-ledger"', details)
            self.assertIn('href="../defects/index.html?bucket=candidate_to_review"', page)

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

    def test_responsive_navigation_in_browser(self):
        """Exercise the shared assets with real headers, including the frozen report links."""
        browser = shutil.which("google-chrome") or shutil.which("chromium") or shutil.which("chrome")
        if not browser:
            self.skipTest("Chrome or Chromium not on PATH")
        css = (SITE / "assets/style.css").read_text(encoding="utf-8")
        js = (SITE / "assets/app.js").read_text(encoding="utf-8")
        frames = []
        for name in ("index.html", "en/docs/dashboard.html", "research/phase-1.html", "wechat/index.html"):
            page = SITE / name
            source = page.read_text(encoding="utf-8")
            header = source[source.index('<header class="site-header">'):source.index("</header>") + 9]
            lang = "en" if name.startswith("en/") else "zh-CN"
            # srcdoc keeps all frames same-origin and permits real 320px viewports in headless Chrome.
            fixture = (f'<!doctype html><html lang="{lang}"><base href="{page.as_uri()}">'
                       f'<style>{css}</style>{header}<script>'
                       'const destinations = () => [...document.querySelectorAll("header a")].map(a => a.href).sort().join("|");'
                       'window.original = destinations(); window.destinations = destinations;'
                       f'</script><script>{js}</script></html>')
            for width in (320, 1024):
                frames.append(f'<iframe title="{name}" width="{width}" height="520" srcdoc="{escape(fixture)}"></iframe>')
        probe = """
        window.addEventListener("load", () => {
          for (const frame of document.querySelectorAll("iframe")) {
            const doc = frame.contentDocument, win = frame.contentWindow;
            function check(ok, reason) {
              if (!ok) throw Error(frame.title + " " + frame.width + " " + reason);
            }
            check(win.original === win.destinations(), "changed or duplicate link");
            const nav = doc.querySelector(".header-nav");
            const menu = doc.querySelector(".menu-toggle");
            const theme = doc.querySelector("#themeToggle");
            check(menu && theme && doc.querySelectorAll(".theme-toggle").length === 1, "missing controls");
            const labels = doc.documentElement.lang === "en" ? ["Pneuma", "Ousia"] : ["芒", "荒"];
            for (let i = 0; i < 2; i++) {
              const dark = doc.documentElement.dataset.theme === "ousia";
              const label = labels[Number(dark)];
              check(theme.innerText.trim() === label && theme.getAttribute("aria-label").includes(label),
                    "current reading theme");
              check(theme.querySelector(".arkhe-dot").offsetWidth, "visible theme marker");
              theme.click();
              check((doc.documentElement.dataset.theme === "ousia") !== dark, "theme changed");
            }
            if (frame.width === "320") {
              check(!nav.offsetWidth && menu.offsetWidth, "menu initially closed");
              menu.click();
              check(nav.offsetWidth && menu.getAttribute("aria-expanded") === "true", "open menu");
              check([...nav.querySelectorAll("a")].every(a => a.offsetHeight >= 44), "tap targets");
              nav.querySelector("a").focus();
              doc.activeElement.dispatchEvent(new KeyboardEvent("keydown", {key:"Escape", bubbles:true}));
              check(!nav.offsetWidth && doc.activeElement === menu, "Escape restores focus");
            } else {
              const groups = nav.querySelectorAll("summary");
              check(groups.length === 2 && !menu.offsetWidth, "desktop groups");
              groups[0].click();
              check(groups[0].parentNode.querySelectorAll("a").length === 2, "both reports");
              groups[1].click();
              check(!groups[0].parentNode.open && groups[1].parentNode.open, "one open group");
              doc.body.click();
              check(!nav.querySelector("details[open]"), "dismiss outside");
            }
            check(doc.querySelector(".header-inner").scrollWidth <= win.innerWidth, "overflow");
          }
          document.body.textContent = "passed";
        });
        window.onerror = message => { document.body.textContent = message; };
        """
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp, "navigation.html")
            path.write_text('<!doctype html><meta charset="utf-8">' + "".join(frames) +
                            f"<script>{probe}</script>", encoding="utf-8")
            result = subprocess.run([browser, "--headless", "--disable-background-networking",
                                     f"--user-data-dir={tmp}/profile", "--dump-dom", path.as_uri()],
                                    check=True, capture_output=True, timeout=45)
            self.assertTrue(b"<body>passed</body>" in result.stdout, result.stdout[-500:])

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
            self.assertIn('class="action-primary" href="public/phase-1.html#tax"', hero)
            self.assertIn('href="docs/about-lean.html"', hero)
            self.assertIn('<span class="hero-art-seal">谕示裁定枢机</span>', hero)
            self.assertEqual(hero.count("<a "), 2)
            main = home.split("<main", 1)[1].split("</main>", 1)[0]
            for target in ("docs/about-lean.html", "public/index.html", "research/index.html",
                           "docs/dashboard.html", "defects/index.html", "docs/contributing.html"):
                self.assertEqual(main.count(f'href="{target}"'), 1, target)
            stats = main.split('<details class="reading-stats">')[1].split("</details>")[0]
            self.assertIn("<!-- portal-progress:start -->", stats)
            self.assertIn("<!-- portal-progress:end -->", stats)
            self.assertNotIn('class="entry-list"', main)

            center = (root / "defects/index.html").read_text(encoding="utf-8")
            filters = center.split('id="defectsFiltersAnchor"')[1].split("</section>")[0]
            basic, advanced = filters.split('id="moreFilters"')
            for control in ("filterSearch", "filterDept", "filterReset"):
                self.assertIn(f'id="{control}"', basic)
            for control in ("filterProof", "filterChannel", "filterPractice"):
                self.assertIn(f'id="{control}"', advanced)
            for bucket in ("all", "confirmed", "candidate_to_review"):
                self.assertIn(f'data-bucket="{bucket}"', basic)
            guide = (root / "docs/contributing.html").read_text(encoding="utf-8")
            for template in ("defect_lead", "legal_review", "statute_track"):
                self.assertIn(f"issues/new?template={template}.yml", guide)
            self.assertIn(".agents/skills/lean-cn-law-start/SKILL.md", guide)
            self.assertIn("AGENTS.md", guide)
            self.assertNotIn("repo-only:", guide)
