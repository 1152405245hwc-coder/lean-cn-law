"""Offline regressions for documentation builds and the deployed Pages tree."""

from contextlib import redirect_stderr, redirect_stdout
from fnmatch import fnmatchcase
import io
import json
import os
from pathlib import Path
import re
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

import build_review
import build_site
import site_output
import sync_registry


class BuildTests(unittest.TestCase):
    def test_docs_only_and_check_never_refresh_deployment_bundles(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            target = root / "site/docs/old.html"
            with (
                patch.multiple(build_site, ROOT=root, SITE_DIR=root / "site", ARCHIVE_DIGESTS={},
                               ZH_DOC_SPECS=[], EN_DOC_SPECS=[], REDIRECT_SPECS=[(target, "new.html", "新")]),
                patch.object(build_review, "render_outputs") as review,
                patch.object(build_site, "_load_dashboard_data") as dashboard,
                redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()),
            ):
                self.assertEqual(build_site.main(["--exclude-phase3", "--check"]), 1)
                self.assertFalse(target.parent.exists())
                self.assertEqual(build_site.main(["--exclude-phase3"]), 0)
                os.utime(target, (100, 100))
                before = target.stat().st_mtime_ns
                self.assertEqual(build_site.main(["--exclude-phase3"]), 0)
                self.assertEqual(target.stat().st_mtime_ns, before)
                target.write_bytes(target.read_bytes().replace(b"\n", b"\r\n"))
                self.assertEqual(build_site.main(["--exclude-phase3", "--check"]), 1)
                self.assertEqual(build_site.main(["--exclude-phase3"]), 0)
                self.assertEqual(target.read_bytes(), build_site.render_redirect("new.html", "新").encode())
                review.assert_not_called()
                dashboard.assert_not_called()

    def test_scans_share_only_identical_sources_within_one_build(self):
        scan = sync_registry.scan_public_theorems_in_source
        source = "namespace A\ntheorem proof : True := trivial\nend A\n"
        with patch.object(sync_registry, "strip_lean_comments_and_strings",
                          wraps=sync_registry.strip_lean_comments_and_strings) as strip:
            with self.assertRaisesRegex(ValueError, "aborted"), sync_registry.reuse_theorem_scans():
                scan(source).clear()
                self.assertEqual(scan(source), ["A.proof"])
                self.assertEqual(strip.call_count, 1)
                self.assertEqual(scan(source.replace("proof", "nextProof")), ["A.nextProof"])
                lines = {}
                scan(source, lines=lines)
                self.assertEqual(lines, {"A.proof": 2})
                raise ValueError("aborted")
            scan(source)
            self.assertEqual(strip.call_count, 4)

    def test_standalone_review_build_writes_version_last_and_only_for_live_pages(self):
        with (
            tempfile.TemporaryDirectory() as tmp,
            patch.object(build_review, "collect", side_effect=lambda _: {}),
            patch.object(build_review, "render", return_value="<html></html>"),
            patch.object(site_output, "write_if_changed") as write,
        ):
            root = Path(tmp)
            build_review.build(root, check=True)
            write.assert_not_called()
            build_review.build(root)
            pages = ["review.html", "pilot.html", "en/review.html", "en/pilot.html"]
            written = [call.args[0] for call in write.call_args_list]
            self.assertEqual(written[-1], root / "site/review-version.json")
            self.assertCountEqual(written[:-1], [root / "site" / name for name in pages])
            write.reset_mock()
            build_review.build(root, destination=root / "portable")
            self.assertCountEqual([call.args[0] for call in write.call_args_list],
                                  [root / "portable" / name for name in pages])

    def test_pages_watches_inputs_and_checks_before_upload(self):
        workflow = (ROOT / ".github/workflows/pages.yml").read_text(encoding="utf-8")
        paths = re.findall(r'^      - "([^"]+)"$', workflow.split("  workflow_run:")[0], re.M)
        for source in (
            "scripts/build_site.py", "scripts/site_output.py", "scripts/build_review.py",
            "scripts/build_defect_ledger.py", "scripts/sync_registry.py", "scripts/semantic_coverage.py",
            "scripts/review_ledger.py", "reports/skeleton_audit.json", "reports/national_310_benchmarks.json",
            "data/semantic_coverage/example.json", "corpus/manifest.json", "CnLaw/Kernel/Basic.lean",
            "CnLaw.lean", "Main.lean", "CnLawNational/S/Index.lean", "docs/review/links/example.jsonl",
            "site/assets/review.js", "results/unified_defects_ledger.json",
        ):
            self.assertTrue(any(fnmatchcase(source, p) for p in paths), source)
        self.assertIn("github.event.workflow_run.head_sha != github.sha", workflow)
        self.assertIn("persist-credentials: false", workflow)
        self.assertLess(workflow.index("scripts/build_site.py --check-links"), workflow.index("upload-pages-artifact"))


class SiteOutputTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.site = Path(directory.name)
        self.revision = "a" * 64
        self.overlay = {
            self.site / "assets/contributors.json": '{"contributors":[]}',
            self.site / "assets/defects_ledger.json": '{"items":[]}',
            self.site / "review-version.json": json.dumps(self.revision),
        }
        for prefix in ("", "en"):
            for name in ("review.html", "pilot.html"):
                payload = json.dumps({"revision": self.revision, "practice": name == "pilot.html"})
                self.overlay[self.site / prefix / name] = f'<script id="review-data">{payload}</script>'

    def test_overlay_and_written_files_resolve_the_same_local_links(self):
        (self.site / "index.html").write_text(
            '<a href="en/pilot.html?from=home#first">pilot</a><a href="/en/">English</a>'
            '<img src="assets/a%20b.png"><a href="//example.org/">external</a>'
            '<a href="https://example.org/">external</a><a href="#local">here</a>', encoding="utf-8")
        self.overlay[self.site / "assets/a b.png"] = "image"
        self.overlay[self.site / "en/index.html"] = '<div data-ledger-url="../assets/defects_ledger.json"></div>'
        self.assertEqual(site_output.check_site(self.site, self.overlay), [])
        self.assertFalse((self.site / "review.html").exists())
        for path, text in self.overlay.items():
            site_output.write_if_changed(path, text)
        self.assertEqual(site_output.check_site(self.site), [])
        (self.site / "assets/a b.png").unlink()
        self.assertIn("index.html:1: missing local target assets/a%20b.png", site_output.check_site(self.site))

    def test_rejects_missing_or_mismatched_review_and_dynamic_assets(self):
        page = self.site / "en/pilot.html"
        for value in ("", self.overlay[self.site / "review.html"], self.overlay[page].replace(self.revision, "b" * 64)):
            with self.subTest(value=value):
                errors = site_output.check_site(self.site, {**self.overlay, page: value})
                self.assertTrue(any("en/pilot.html" in e for e in errors))
        del self.overlay[page]
        self.overlay[self.site / "assets/contributors.json"] = "{}"
        self.overlay[self.site / "index.html"] = '<script src="missing.js"></script>'
        errors = site_output.check_site(self.site, self.overlay)
        for path in ("en/pilot.html", "assets/contributors.json", "missing.js"):
            self.assertTrue(any(path in e for e in errors))
