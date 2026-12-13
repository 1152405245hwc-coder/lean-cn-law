"""Unit tests for the fail-safe docs-only CI scope detector."""

from __future__ import annotations

import contextlib
import io
import os
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import ci_scope  # noqa: E402


class CiScopeTests(unittest.TestCase):
    def test_pure_docs_and_static_assets_allow_fast_path(self) -> None:
        self.assertTrue(ci_scope.is_docs_only(["README.md", "README_EN.md"]))
        self.assertTrue(
            ci_scope.is_docs_only(
                [
                    "README.md",
                    "CONTRIBUTING.md",
                    "CONTRIBUTING_EN.md",
                    "AGENTS.md",
                    "CLAUDE.md",
                    "LICENSE",
                    "NOTICE",
                    "docs/ROADMAP.md",
                    "docs/en/ROADMAP.md",
                    "site/docs/roadmap.html",
                    "site/assets/badges/gigalean-zh-light.svg",
                    "site/assets/style.css",
                    ".agents/skills/lean-cn-law-start/SKILL.md",
                    ".github/ISSUE_TEMPLATE/legal_review.yml",
                    ".github/PULL_REQUEST_TEMPLATE.md",
                ]
            )
        )

    def test_any_non_doc_or_sensitive_path_disables_fast_path(self) -> None:
        sensitive = [
            "CnLaw/Semantics/LaborContract.lean",
            "CnLawNational/Stats.lean",
            "CnLaw.lean",
            "Main.lean",
            "lakefile.toml",
            "lake-manifest.json",
            "lean-toolchain",
            "scripts/ci_scope.py",
            "scripts/build_site.py",
            "corpus/civil_code.md",
            "data/semantic_coverage/registry.json",
            "results/unified_defects_ledger.json",
            "reports/peer_ecosystem_integration.md",
            "site/assets/defects_ledger.json",
            ".github/workflows/ci.yml",
            ".github/CODEOWNERS",
        ]
        for path in sensitive:
            with self.subTest(path=path):
                self.assertFalse(ci_scope.is_docs_only(["README.md", path]))

    def test_empty_or_malformed_paths_fail_safe_to_full_ci(self) -> None:
        self.assertFalse(ci_scope.is_docs_only([]))
        self.assertFalse(ci_scope.is_docs_only([""]))
        self.assertFalse(ci_scope.is_docs_only(["/README.md"]))
        self.assertFalse(ci_scope.is_docs_only(["./README.md"]))
        self.assertFalse(ci_scope.is_docs_only(["docs/../Main.lean"]))
        self.assertFalse(ci_scope.is_docs_only(["site/./index.html"]))

    def test_non_pull_request_events_always_run_full_ci(self) -> None:
        for event in ("push", "workflow_dispatch", "schedule", ""):
            with self.subTest(event=event):
                with tempfile.TemporaryDirectory() as tmp:
                    out_file = Path(tmp) / "gh_out.txt"
                    with (
                        patch.dict(
                            os.environ,
                            {"GITHUB_EVENT_NAME": event, "GITHUB_OUTPUT": str(out_file)},
                            clear=False,
                        ),
                        patch.object(ci_scope, "resolve_pr_base") as mock_base,
                        contextlib.redirect_stdout(io.StringIO()),
                    ):
                        self.assertEqual(ci_scope.main(["--ci"]), 0)
                        mock_base.assert_not_called()
                    self.assertIn("docs_only=false\n", out_file.read_text(encoding="utf-8"))

    def test_pull_request_writes_true_only_when_all_files_are_docs(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            out_file = Path(tmp) / "gh_out.txt"
            sum_file = Path(tmp) / "gh_sum.md"
            with (
                patch.dict(
                    os.environ,
                    {
                        "GITHUB_EVENT_NAME": "pull_request",
                        "GITHUB_OUTPUT": str(out_file),
                        "GITHUB_STEP_SUMMARY": str(sum_file),
                    },
                    clear=False,
                ),
                patch.object(ci_scope, "resolve_pr_base", return_value="a" * 40),
                patch.object(
                    ci_scope,
                    "list_changed_files",
                    return_value=["README.md", "site/assets/badges/momentum-zh-light.svg"],
                ),
                contextlib.redirect_stdout(io.StringIO()),
            ):
                self.assertEqual(ci_scope.main(["--ci", "--job", "verify"]), 0)
            self.assertIn("docs_only=true\n", out_file.read_text(encoding="utf-8"))
            self.assertIn("Docs-only CI fast path (verify)", sum_file.read_text(encoding="utf-8"))

    def test_pull_request_without_merge_parent_falls_back_safely(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            out_file = Path(tmp) / "gh_out.txt"
            with (
                patch.dict(
                    os.environ,
                    {"GITHUB_EVENT_NAME": "pull_request", "GITHUB_OUTPUT": str(out_file)},
                    clear=False,
                ),
                patch.object(ci_scope, "resolve_pr_base", return_value=None),
                contextlib.redirect_stdout(io.StringIO()),
            ):
                self.assertEqual(ci_scope.main(["--ci"]), 0)
            self.assertIn("docs_only=false\n", out_file.read_text(encoding="utf-8"))

    def test_ci_workflow_wires_scope_and_fetch_depth_in_both_jobs(self) -> None:
        wf = (ci_scope.ROOT / ".github/workflows/ci.yml").read_text(encoding="utf-8")
        self.assertEqual(wf.count("fetch-depth: 2"), 2)
        self.assertIn("python3 scripts/ci_scope.py --ci --job verify", wf)
        self.assertIn("python3 scripts/ci_scope.py --ci --job verify-national", wf)
        self.assertIn("steps.scope.outputs.docs_only == 'true'", wf)
        self.assertIn("steps.scope.outputs.docs_only != 'true'", wf)


if __name__ == "__main__":
    unittest.main()
