#!/usr/bin/env python3
"""Unit tests for CODEOWNERS anti-flood policy, triage workflow security, and RSI digest."""

from __future__ import annotations

from datetime import datetime, timezone
import json
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import repo_rsi_digest as rsi  # noqa: E402


class CodeownersPolicyTests(unittest.TestCase):
    def setUp(self) -> None:
        self.path = ROOT / ".github" / "CODEOWNERS"
        self.raw = self.path.read_bytes()
        self.text = self.raw.decode("utf-8")
        self.rules: list[tuple[str, list[str]]] = []
        for line in self.text.splitlines():
            stripped = line.strip()
            if not stripped or stripped.startswith("#"):
                continue
            parts = stripped.split()
            self.rules.append((parts[0], parts[1:]))

    def test_utf8_no_bom_and_lf(self) -> None:
        self.assertFalse(self.raw.startswith(b"\xef\xbb\xbf"))
        self.assertNotIn(b"\r\n", self.raw)

    def test_no_global_wildcard_and_crazywoola_removed(self) -> None:
        patterns = [pattern for pattern, _ in self.rules]
        self.assertNotIn("*", patterns)
        for pattern, owners in self.rules:
            self.assertNotIn(
                "@crazywoola",
                owners,
                f"@crazywoola must not be auto-pinged on {pattern}",
            )

    def test_owner_yinkaiyu_only_on_six_constitutional_paths(self) -> None:
        expected = {
            "/AGENTS.md",
            "/GOVERNANCE.md",
            "/LICENSE",
            "/docs/decisions.md",
            "/docs/ROADMAP.md",
            "/docs/en/ROADMAP.md",
            "/.github/",
        }
        actual = {pattern for pattern, owners in self.rules if "@YinkaiYu" in owners}
        self.assertEqual(actual, expected)

    def test_constitutional_docs_override_general_docs_rule(self) -> None:
        patterns = [pattern for pattern, _ in self.rules]
        docs_idx = patterns.index("/docs/")
        for protected in ("/docs/decisions.md", "/docs/ROADMAP.md", "/docs/en/ROADMAP.md"):
            self.assertGreater(
                patterns.index(protected),
                docs_idx,
                f"{protected} must appear after /docs/ so GitHub last-match-wins applies",
            )

    def test_all_eight_departments_routed_without_owner(self) -> None:
        required_depts = (
            "/CnLaw/Semantics/Constitutional/",
            "/CnLaw/Semantics/CivilCommercial/",
            "/CnLaw/Semantics/Administrative/",
            "/CnLaw/Semantics/Economic/",
            "/CnLaw/Semantics/Social/",
            "/CnLaw/Semantics/Ecology/",
            "/CnLaw/Semantics/Criminal/",
            "/CnLaw/Semantics/Procedural/",
        )
        rule_map = dict(self.rules)
        for dept in required_depts:
            self.assertIn(dept, rule_map, f"Missing CODEOWNERS entry for {dept}")
            self.assertTrue(rule_map[dept], f"Empty owners list for {dept}")
            self.assertNotIn("@YinkaiYu", rule_map[dept])


class TriageWorkflowSecurityTests(unittest.TestCase):
    def setUp(self) -> None:
        self.path = ROOT / ".github" / "workflows" / "triage-and-label.yml"
        self.raw = self.path.read_bytes()
        self.text = self.raw.decode("utf-8")

    def test_utf8_no_bom_and_lf(self) -> None:
        self.assertFalse(self.raw.startswith(b"\xef\xbb\xbf"))
        self.assertNotIn(b"\r\n", self.raw)

    def test_uses_only_builtin_github_token(self) -> None:
        secret_refs = set(re.findall(r"secrets\.([A-Za-z0-9_]+)", self.text))
        self.assertEqual(secret_refs, {"GITHUB_TOKEN"})

    def test_fork_safety_guards_present(self) -> None:
        self.assertIn("ref: main", self.text)
        self.assertIn("persist-credentials: false", self.text)
        self.assertIn("pull_request_target:", self.text)
        self.assertNotIn("pull_request.head", self.text)
        self.assertNotIn("github.event.issue.title", self.text)
        self.assertNotIn("github.event.issue.body", self.text)
        self.assertNotIn("github.event.pull_request.title", self.text)
        self.assertNotIn("github.event.pull_request.body", self.text)
        self.assertIn("contents: read", self.text)
        self.assertIn("issues: write", self.text)
        self.assertIn("pull-requests: write", self.text)


class IssueAndPrTriageLogicTests(unittest.TestCase):
    def test_issue_form_department_dropdown_all_eight_departments(self) -> None:
        cases = [
            ("宪法与宪法相关法（Constitutional）", "dept:constitutional"),
            ("民法商法（Civil & Commercial）", "dept:civil-commercial"),
            ("行政法（Administrative）", "dept:administrative"),
            ("经济法（Economic）", "dept:economic"),
            ("社会法（Social）", "dept:social"),
            ("生态环境法（Ecological）", "dept:ecological"),
            ("刑法（Criminal）", "dept:criminal"),
            ("诉讼与非诉讼程序法（Procedural）", "dept:procedural"),
        ]
        for option, expected_dept in cases:
            body = (
                "### 所属法律部门 / Legal Department\n\n"
                f"{option}\n\n"
                "### 涉及的官方成文法条文与版本 / Official Statutory Text & Edition\n\n"
                "测试条文\n"
            )
            added = rsi.classify_issue("[漏洞线索] 示例", body, ["defect-lead"])
            self.assertIn(expected_dept, added, f"Failed mapping for {option}")
            self.assertIn(rsi.TRACK_CROSS, added)
            self.assertIn(rsi.LABEL_LEGAL_REVIEW, added)

    def test_issue_legal_review_infers_dept_from_path_without_false_positive(self) -> None:
        body = (
            "### 涉及的文件路径、发现编号或定理名 / Target File, Finding ID, or Theorem\n\n"
            "CnLaw/Semantics/Economic/Taxation/Basic.lean\n\n"
            "### 详细法学说明与权威依据 / Doctrinal Analysis & Authoritative Sources\n\n"
            "相关行政法规已有规定。\n"
        )
        added = rsi.classify_issue("[法学复核] 税法条款核对", body, ["legal-review"])
        self.assertIn("dept:economic", added)
        self.assertNotIn("dept:administrative", added)
        self.assertIn(rsi.TRACK_LEGAL, added)
        self.assertIn(rsi.LABEL_LEGAL_REVIEW, added)

    def test_issue_architecture_routes_to_lean_engineering(self) -> None:
        added = rsi.classify_issue("[技术故障] lake build timeout", "### 受影响子系统\n\nCI", ["bug", "architecture"])
        self.assertEqual(added, [rsi.TRACK_LEAN])

    def test_issue_non_destructive_respects_manual_labels(self) -> None:
        body = "### 所属法律部门 / Legal Department\n\n刑法（Criminal）\n"
        added = rsi.classify_issue(
            "[漏洞线索] 刑民交叉",
            body,
            ["defect-lead", "dept:civil-commercial", rsi.TRACK_LEGAL, rsi.LABEL_LEGAL_REVIEW],
        )
        self.assertEqual(added, [])

    def test_issue_cross_department_skips_single_dept_fallback(self) -> None:
        body = (
            "### 所属法律部门 / Legal Department\n\n"
            "跨部门 / 多法冲突（Cross-Department）\n\n"
            "### 涉及的官方成文法条文与版本 / Official Statutory Text & Edition\n\n"
            "《中华人民共和国刑法》与行政规范交叉情形。\n"
        )
        added = rsi.classify_issue("[漏洞线索] 跨部门衔接", body, ["defect-lead"])
        self.assertFalse(any(lbl.startswith("dept:") for lbl in added))
        self.assertIn(rsi.TRACK_CROSS, added)
        self.assertIn(rsi.LABEL_LEGAL_REVIEW, added)

    def test_issue_wechat_qr_ignored(self) -> None:
        added = rsi.classify_issue("社区微信群二维码失效，请更新", "二维码已失效", [])
        self.assertEqual(added, [])

    def test_pr_classification_departments_tracks_and_escalations(self) -> None:
        # Pure economic semantics PR
        added_econ = rsi.classify_pr(
            [
                "CnLaw/Semantics/Economic/Taxation/Basic.lean",
                "docs/mapping/economic/taxation.md",
                "docs/findings-for-public.md",
            ],
            [],
        )
        self.assertEqual(added_econ, ["dept:economic", rsi.TRACK_CROSS])
        self.assertNotIn(rsi.LABEL_LEGAL_REVIEW, added_econ)

        # Pure kernel/tooling PR
        added_eng = rsi.classify_pr(
            ["CnLaw/Kernel/TimePeriod.lean", "scripts/repo_rsi_digest.py"],
            [],
        )
        self.assertEqual(added_eng, [rsi.TRACK_LEAN])

        # High-signal finding PR triggers needs-legal-review
        added_finding = rsi.classify_pr(
            ["CnLaw/Findings/CriminalCliff.lean", "docs/amendment-proposals.md"],
            [],
        )
        self.assertIn(rsi.TRACK_CROSS, added_finding)
        self.assertIn(rsi.LABEL_LEGAL_REVIEW, added_finding)

        # Pure doctrinal report review PR
        added_report = rsi.classify_pr(
            ["reports/national_300_semantic_audit/04_administrative.md"],
            [],
        )
        self.assertEqual(
            added_report,
            ["dept:administrative", rsi.LABEL_LEGAL_REVIEW, rsi.TRACK_LEGAL],
        )

        # Constitutional edit triggers needs-owner-decision — standalone dot-directory regression tests
        self.assertEqual(
            rsi.classify_pr([".github/CODEOWNERS"], []),
            [rsi.LABEL_OWNER_DECISION, rsi.TRACK_LEAN],
        )
        self.assertEqual(
            rsi.classify_pr(["./.github/workflows/triage-and-label.yml"], []),
            [rsi.TRACK_LEAN],
        )
        added_const = rsi.classify_pr([".github/CODEOWNERS", "AGENTS.md"], [])
        self.assertIn(rsi.LABEL_OWNER_DECISION, added_const)

        # Shared / cross-department does not assign single dept; bot PRs skipped
        self.assertEqual(rsi.classify_pr(["CnLaw/Semantics/Shared/Money.lean"], []), [rsi.TRACK_LEAN])
        self.assertEqual(rsi.classify_pr(["README.md"], [], head_ref="bot/sync-status"), [])

        # Repo-wide sweep touching >3 departments avoids noisy 8-dept flooding
        wide_added = rsi.classify_pr(
            [
                "CnLaw/Semantics/Constitutional/A.lean",
                "CnLaw/Semantics/CivilCommercial/B.lean",
                "CnLaw/Semantics/Administrative/C.lean",
                "CnLaw/Semantics/Economic/D.lean",
            ],
            [],
        )
        self.assertEqual(wide_added, [rsi.TRACK_CROSS])


class RSIDigestTests(unittest.TestCase):
    def test_compute_metrics_and_render_markdown(self) -> None:
        now = datetime(2026, 12, 13, 6, 0, 0, tzinfo=timezone.utc)
        snapshot = {
            "repo": "lean-cn-law/lean-cn-law",
            "generated_at": "2026-12-13T06:00:00Z",
            "open_prs": [
                {
                    "number": 101,
                    "title": "feat(economic): 个人所得税法第3条",
                    "draft": False,
                    "mergeable": "MERGEABLE",
                    "author": "alice",
                    "url": "https://github.com/lean-cn-law/lean-cn-law/pull/101",
                    "labels": [],
                    "files": [
                        "CnLaw/Semantics/Economic/Tax3.lean",
                        "CnLaw.lean",
                    ],
                },
                {
                    "number": 102,
                    "title": "chore(gov): update AGENTS.md rule",
                    "draft": False,
                    "mergeable": "CONFLICTING",
                    "author": "bob",
                    "url": "https://github.com/lean-cn-law/lean-cn-law/pull/102",
                    "labels": ["needs-owner-decision"],
                    "files": ["AGENTS.md", "CnLaw.lean"],
                },
                {
                    "number": 103,
                    "title": "wip: draft findings",
                    "draft": True,
                    "mergeable": "MERGEABLE",
                    "author": "carol",
                    "url": "https://github.com/lean-cn-law/lean-cn-law/pull/103",
                    "labels": ["needs-legal-review"],
                    "files": ["CnLaw/Findings/Test.lean", "docs/STATUS.md"],
                },
            ],
            "open_issues": [
                {
                    "number": 201,
                    "title": "[认领] 民法典第500条",
                    "author": "dave",
                    "url": "https://github.com/lean-cn-law/lean-cn-law/issues/201",
                    "labels": ["claim-legacy"],
                },
                {
                    "number": 202,
                    "title": "[法学复核] 行政处罚法追责期限",
                    "author": "erin",
                    "url": "https://github.com/lean-cn-law/lean-cn-law/issues/202",
                    "labels": ["legal-review", "needs-legal-review"],
                },
                {
                    "number": 203,
                    "title": "Governance decision on license",
                    "author": "frank",
                    "url": "https://github.com/lean-cn-law/lean-cn-law/issues/203",
                    "labels": ["needs-owner-decision"],
                },
            ],
            "merged_prs": [
                {
                    "number": 99,
                    "title": "feat: recent merge",
                    "merged_at": "2026-12-13T01:00:00Z",
                    "author": "grace",
                    "files": ["CnLaw.lean"],
                },
                {
                    "number": 80,
                    "title": "feat: old merge outside 24h",
                    "merged_at": "2026-12-10T01:00:00Z",
                    "author": "heidi",
                    "files": ["README.md"],
                },
            ],
        }

        metrics = rsi.compute_rsi_metrics(snapshot, now=now, window_hours=24)
        self.assertEqual(metrics.open_prs_total, 3)
        self.assertEqual(metrics.open_prs_ready, 2)
        self.assertEqual(metrics.open_prs_draft, 1)
        self.assertEqual(metrics.open_prs_unlabeled, 1)
        self.assertEqual(metrics.open_prs_conflicting, 1)
        self.assertEqual(metrics.merged_prs_window, 1)
        self.assertEqual(metrics.merged_pr_authors, ["grace"])
        self.assertEqual(metrics.single_article_issue_count, 1)
        self.assertEqual(metrics.single_article_pr_count, 1)
        self.assertEqual(metrics.known_hotspot_hits, 4)  # CnLaw.lean x3 + docs/STATUS.md x1
        self.assertEqual(metrics.top_hotspots[0], ("CnLaw.lean", 3, True))
        self.assertEqual(len(metrics.owner_decision_items), 2)
        self.assertEqual(len(metrics.legal_review_items), 2)

        md = rsi.render_rsi_markdown(metrics)
        self.assertIn("Owner RSI Governance Digest", md)
        self.assertIn("PR #102", md)
        self.assertIn("Issue #203", md)
        self.assertIn("`CnLaw.lean`", md)
        self.assertIn("Global hotspot churn detected", md)

        # CLI end-to-end offline test
        with TemporaryDirectory() as tmp:
            in_path = Path(tmp) / "snap.json"
            out_md = Path(tmp) / "digest.md"
            out_json = Path(tmp) / "digest.json"
            in_path.write_text(json.dumps(snapshot), encoding="utf-8")
            rc = rsi.main(
                [
                    "--input-json",
                    str(in_path),
                    "--output",
                    str(out_md),
                    "--json-out",
                    str(out_json),
                    "--hours",
                    "24",
                ]
            )
            self.assertEqual(rc, 0)
            self.assertIn("PR #102", out_md.read_text(encoding="utf-8"))
            parsed = json.loads(out_json.read_text(encoding="utf-8"))
            self.assertEqual(parsed["merged_prs_window"], 1)


if __name__ == "__main__":
    unittest.main()
