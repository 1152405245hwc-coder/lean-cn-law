"""Exercise the documentation exception on actual merge trees and check workflow routing."""

from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from verification import ci_scope


class ScopeTests(unittest.TestCase):
    def test_documentation_boundary(self):
        for path in ("README.md", "README_EN.md", "CONTRIBUTING.md", "CONTRIBUTING_EN.md",
                     "docs/developer-guide.md", "docs/en/maintainer-playbook.md",
                     "docs/topics/中文 标题.md", "site/docs/contributing.html", "site/en/docs/roadmap.html"):
            self.assertTrue(ci_scope.is_document(path), path)
        for path in (
            "CnLaw.lean", "CnLawNational/X.lean", "docs/Model.lean", "scripts/tool.py", "corpus/act.md",
            "results/x.json", "reports/report.md", "data/foo.md", "lakefile.toml", "lean-toolchain",
            ".github/CODEOWNERS", ".github/workflows/ci.yml", "docs/review/proof-scope.jsonl",
            "docs/review/links/event.jsonl", "docs/mapping/tax.md", "docs/en/mapping/administrative/fine-bands.md",
            "docs/en/guiding-case-calibration.md", "docs/legal-mapping.md", "site/assets/defects_ledger.json",
            "site/docs/dashboard.html", "site/assets/review.js", "site/en/research/phase-2.html",
            "/docs/x.md", "docs/../a.md", "docs//a.md", "docs/x\n.md", "docs/\\x.md", "README.md ",
        ):
            self.assertFalse(ci_scope.is_document(path), path)

    def test_actual_merge_checks_both_rename_endpoints_and_file_modes(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)

            def git(*args):
                return subprocess.check_output([
                    "git", "-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                    "-c", "commit.gpgsign=false", *args,
                ], cwd=root, text=True).strip()

            git("init", "-q")
            (root / "README.md").write_text("base\n")
            (root / "Model.lean").write_text("theorem example1 : True := trivial\n")
            git("add", "--", "README.md", "Model.lean")
            git("commit", "-qm", "base")
            base = git("rev-parse", "HEAD")
            self.assertFalse(ci_scope.docs_only("pull_request", root))

            def merge():
                tree = git("write-tree")
                topic = git("commit-tree", tree, "-p", base, "-m", "topic")
                git("update-ref", "HEAD", git("commit-tree", tree, "-p", base, "-p", topic, "-m", "merge"))

            merge()
            self.assertFalse(ci_scope.docs_only("pull_request", root))
            (root / "README.md").write_text("edited\n")
            git("add", "--", "README.md")
            merge()
            self.assertTrue(ci_scope.docs_only("pull_request", root))
            for event in ("push", "workflow_dispatch", None):
                self.assertFalse(ci_scope.docs_only(event, root))

            git("update-index", "--chmod=+x", "README.md")
            merge()
            self.assertFalse(ci_scope.docs_only("pull_request", root))
            git("update-index", "--chmod=-x", "README.md")
            (root / "docs").mkdir()
            git("mv", "Model.lean", "docs/moved.md")
            merge()
            self.assertFalse(ci_scope.docs_only("pull_request", root))

    def test_uncertain_diffs_require_full_verification(self):
        for data in (b"broken", b"\xff\0", b":000000 120000 0000000 1234567 A\0docs/link.md\0"):
            with patch.object(ci_scope.subprocess, "check_output", side_effect=[b"parent", data]):
                self.assertFalse(ci_scope.docs_only("pull_request"))
        with patch.object(ci_scope.subprocess, "check_output", side_effect=OSError):
            self.assertFalse(ci_scope.docs_only("pull_request"))


class WorkflowTests(unittest.TestCase):
    def test_only_pr_runs_supersede_each_other_and_wall_batches_are_independent(self):
        workflows = ROOT / ".github/workflows"
        ci = (workflows / "ci.yml").read_text()
        self.assertIn("format('pr-{0}', github.event.pull_request.number)", ci)
        self.assertIn("format('run-{0}', github.run_id)", ci)
        self.assertIn("cancel-in-progress: ${{ github.event_name == 'pull_request' }}", ci)
        wall = (workflows / "contributors.yml").read_text()
        events = wall.split("\non:\n")[1].split("\npermissions:")[0]
        self.assertEqual([s.strip() for s in events.splitlines() if s.startswith("  ") and s.endswith(":")],
                         ["schedule:", "workflow_dispatch:"])
        self.assertIn('cron: "7,37 * * * *"', events)
        self.assertIn("group: contributor-wall", wall)
        self.assertIn("cancel-in-progress: false", wall)
        self.assertIn("ref: main", wall)
        self.assertIn("python3 scripts/sync_contributors.py --check", wall)

    def test_scope_is_shared_and_only_lean_steps_are_omitted(self):
        workflow = (ROOT / ".github/workflows/ci.yml").read_text()
        self.assertIn("git show HEAD^1:scripts/verification/ci_scope.py", workflow)
        self.assertEqual(workflow.count("    needs: scope\n"), 4)
        core = workflow.split("\n  verify-core:\n")[1].split("\n  verify-regressions:\n")[0]
        national = workflow.split("\n  verify-national:\n")[1].split("\n  report-sync-results:\n")[0]
        for stage in ("topic --ci", "regenerate", "checks --ci"):
            step = next(s for s in core.split("      - name:") if f"--stage {stage}" in s)
            self.assertNotIn("needs.scope.outputs.docs_only", step)
        self.assertIn("scripts/tests/test_site_build.py", core)
        for job in ("verify-regressions", "verify-advisory"):
            header = workflow.split(f"\n  {job}:\n")[1].split("    runs-on:")[0]
            self.assertIn("needs.scope.outputs.docs_only != 'true'", header)
        for step in (core + national).split("      - name:"):
            if any(key in step for key in ("elan", "actions/cache", "lake_cache_key", "--stage core-proofs",
                                           "--stage departments", "--stage national", "check_semantics_conformance")):
                self.assertIn("if: needs.scope.outputs.docs_only != 'true'", step)
