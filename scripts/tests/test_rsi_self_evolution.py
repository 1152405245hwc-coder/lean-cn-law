"""Offline adversarial unit tests for scripts/rsi_self_evolution.py and preflight parity upgrades."""

from __future__ import annotations

import datetime as dt
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

import preflight_pr  # noqa: E402
import rsi_self_evolution as rse  # noqa: E402


NOW = dt.datetime(2026, 12, 23, 0, 0, tzinfo=dt.timezone.utc)


def _iso_days_ago(days: float) -> str:
    return (NOW - dt.timedelta(days=days)).isoformat().replace("+00:00", "Z")


def _base_ready_pr(
    number: int = 100,
    *,
    head: str = "a" * 40,
    checks: dict[str, str] | None = None,
    labels: list[str] | None = None,
    reviews: list[dict] | None = None,
    threads: list[dict] | None = None,
    mergeable: str = "MERGEABLE",
    files: list[str] | None = None,
    threads_truncated: bool = False,
    reviews_truncated: bool = False,
) -> dict:
    return {
        "number": number,
        "title": f"feat: PR #{number}",
        "body": "",
        "isDraft": False,
        "createdAt": _iso_days_ago(3),
        "updatedAt": _iso_days_ago(1),
        "lastCommitAt": _iso_days_ago(1),
        "mergeable": mergeable,
        "headRefOid": head,
        "author": "alice",
        "labels": labels or [],
        "files": files or [],
        "comments": [],
        "reviews": reviews or [],
        "reviewThreads": threads or [],
        "commentsTruncated": False,
        "reviewsTruncated": reviews_truncated,
        "threadsTruncated": threads_truncated,
        "checks": checks if checks is not None else {"verify": "SUCCESS", "verify-national": "SUCCESS"},
    }


class MicroRsiExtractionTests(unittest.TestCase):
    def test_extracts_chinese_and_legacy_bullets_ignoring_fences_and_verdict(self) -> None:
        body = (
            "### 独立 PR 审查（`aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa`）\n\n"
            "```markdown\n"
            "**流程改进建议**\n"
            "- 示例代码块内的假建议不应被提取。\n"
            "```\n\n"
            "<!-- **Micro-RSI**\n- HTML 注释里的假建议不应被提取。\n-->\n\n"
            "**流程改进建议**\n"
            "- 把 build_norm_verify.py --report 版别诊断接入 preflight_pr.py 拦截。\n"
            "- 建议把单 PR 规模控制在单法或 1-2 章，避免多轮往返。\n\n"
            "**VERDICT: CONVERGED**\n"
            "- 结论之后的杂项不应被提取。\n"
        )
        items = rse.extract_micro_rsi_items(body)
        self.assertEqual(len(items), 2)
        self.assertIn("build_norm_verify.py", items[0])
        self.assertIn("多轮往返", items[1])

    def test_promotion_requires_distinct_prs(self) -> None:
        prs = [
            {
                "number": 10,
                "reviews": [
                    {
                        "author": "rev1",
                        "submittedAt": _iso_days_ago(1),
                        "body": "**Micro-RSI**\n- 将 NormVerify 版别键诊断接入本地预检。\n- 补充 mapped=0 的报错提示。\n",
                    }
                ],
                "comments": [],
            },
            {
                "number": 11,
                "reviews": [
                    {
                        "author": "rev2",
                        "submittedAt": _iso_days_ago(0.5),
                        "body": "**流程改进建议**\n- 建议在 preflight 检查 NormVerify 整条覆盖。\n",
                    }
                ],
                "comments": [],
            },
        ]
        harvested = rse.harvest_micro_rsi_from_prs(prs)
        clusters = rse.cluster_suggestions(harvested, promote_threshold=2)
        self.assertEqual(len(clusters), 1)
        self.assertTrue(clusters[0]["promote_to_infra_pr"])
        self.assertEqual(clusters[0]["pr_numbers"], [10, 11])

        # Two bullets in only ONE PR must NOT trigger PROMOTE_TO_INFRA_PR.
        single_pr_clusters = rse.cluster_suggestions(
            rse.harvest_micro_rsi_from_prs(prs[:1]),
            promote_threshold=2,
        )
        self.assertFalse(single_pr_clusters[0]["promote_to_infra_pr"])


class DeadlockAndDraftLifecycleTests(unittest.TestCase):
    def test_bot_thread_deadlock_fail_closed_boundaries(self) -> None:
        head = "1" * 40
        approved = [{"databaseId": 1, "state": "APPROVED", "author": "zaenzhang", "commitOid": head, "submittedAt": _iso_days_ago(1), "body": ""}]

        # Positive case: outdated + active copilot threads only -> only outdated ID eligible for auto-resolve.
        pr_ok = _base_ready_pr(
            101,
            head=head,
            reviews=approved,
            threads=[
                {"id": "T_OLD", "isResolved": False, "isOutdated": True, "author": "copilot-pull-request-reviewer"},
                {"id": "T_NEW", "isResolved": False, "isOutdated": False, "author": "copilot-pull-request-reviewer"},
            ],
        )
        # Negative 1: human unresolved thread present -> must NOT enter bot_thread_deadlocks.
        pr_human = _base_ready_pr(
            102,
            head=head,
            reviews=approved,
            threads=[
                {"id": "T_OLD", "isResolved": False, "isOutdated": True, "author": "copilot-pull-request-reviewer"},
                {"id": "T_HUM", "isResolved": False, "isOutdated": True, "author": "reviewer1"},
            ],
        )
        # Negative 2: blocking label present (including needs-decision) -> fail closed.
        pr_blocked_lbl = _base_ready_pr(
            103,
            head=head,
            labels=["needs-legal-review"],
            reviews=approved,
            threads=[{"id": "T_OLD", "isResolved": False, "isOutdated": True, "author": "copilot-pull-request-reviewer"}],
        )
        pr_blocked_dec = _base_ready_pr(
            105,
            head=head,
            labels=["needs-decision"],
            reviews=approved,
            threads=[{"id": "T_OLD", "isResolved": False, "isOutdated": True, "author": "copilot-pull-request-reviewer"}],
        )
        # Negative 3: reviewThreads truncated -> fail closed.
        pr_trunc = _base_ready_pr(
            104,
            head=head,
            reviews=approved,
            threads=[{"id": "T_OLD", "isResolved": False, "isOutdated": True, "author": "copilot-pull-request-reviewer"}],
            threads_truncated=True,
        )

        analysis = rse.analyze_collaboration_friction([pr_ok, pr_human, pr_blocked_lbl, pr_blocked_dec, pr_trunc], now_utc=NOW)
        self.assertEqual([x["number"] for x in analysis["bot_thread_deadlocks"]], [101])
        self.assertEqual(analysis["bot_thread_deadlocks"][0]["outdated_bot_thread_ids"], ["T_OLD"])

    def test_stale_cr_and_multi_round_and_hotspots(self) -> None:
        head = "2" * 40
        pr_stale = _base_ready_pr(
            201,
            head=head,
            reviews=[
                {"databaseId": 10, "state": "CHANGES_REQUESTED", "author": "revA", "commitOid": "0" * 40, "submittedAt": _iso_days_ago(4), "body": ""},
                {"databaseId": 11, "state": "CHANGES_REQUESTED", "author": "revB", "commitOid": "1" * 40, "submittedAt": _iso_days_ago(3), "body": ""},
                {"databaseId": 12, "state": "CHANGES_REQUESTED", "author": "revB", "commitOid": "3" * 40, "submittedAt": _iso_days_ago(2), "body": ""},
                {"databaseId": 13, "state": "APPROVED", "author": "revB", "commitOid": head, "submittedAt": _iso_days_ago(1), "body": ""},
            ],
            mergeable="CONFLICTING",
            files=["corpus/manifest.json", "docs/README.md"],
        )
        pr_conf2 = _base_ready_pr(202, mergeable="CONFLICTING", files=["docs/README.md"])

        analysis = rse.analyze_collaboration_friction([pr_stale, pr_conf2], now_utc=NOW)
        self.assertEqual([x["number"] for x in analysis["stale_cr_deadlocks"]], [201])
        self.assertEqual(analysis["stale_cr_deadlocks"][0]["stale_crs"][0]["reviewer"], "revA")
        self.assertEqual(analysis["multi_round_prs"][0]["cr_rounds"], 3)
        self.assertTrue(analysis["multi_round_prs"][0]["circuit_breaker"])
        self.assertEqual(analysis["conflict_hotspots"][0]["path"], "docs/README.md")
        self.assertEqual(analysis["conflict_hotspots"][0]["conflict_prs"], 2)

    def test_stale_draft_lifecycle_protection_warning_and_grace_close(self) -> None:
        def _iso_hours_ago(hours: float) -> str:
            return (NOW - dt.timedelta(hours=hours)).isoformat().replace("+00:00", "Z")

        def make_draft(num: int, hours_idle: float, *, title: str = "wip", comments: list[dict] | None = None, truncated: bool = False) -> dict:
            return {
                "number": num,
                "title": title,
                "body": "",
                "isDraft": True,
                "createdAt": _iso_hours_ago(hours_idle + 2),
                "updatedAt": _iso_hours_ago(hours_idle),
                "lastCommitAt": _iso_hours_ago(hours_idle),
                "mergeable": "MERGEABLE",
                "headRefOid": "f" * 40,
                "author": "bob",
                "labels": [],
                "files": [],
                "comments": comments or [],
                "reviews": [],
                "reviewThreads": [],
                "commentsTruncated": truncated,
                "reviewsTruncated": False,
                "threadsTruncated": False,
                "checks": {},
            }

        # 1. Reserved keep-draft idle 72h -> protected.
        d_reserved = make_draft(301, 72, title="docs: research keep-draft")
        # 2. Idle 14h without warning -> warn eligible (>= 12h).
        d_warn = make_draft(302, 14, title="feat: unreserved draft")
        # 3. Idle 28h with warning only 6h ago -> 12h grace period NOT elapsed, must NOT close yet.
        d_grace = make_draft(
            303,
            28,
            comments=[{"author": "github-actions[bot]", "createdAt": _iso_hours_ago(6), "body": rse.STALE_DRAFT_REMINDER_MARKER}],
        )
        # 4. Idle 28h with warning 13h ago and no subsequent author activity -> close eligible (>= 24h idle & >= 12h grace).
        d_close = make_draft(
            304,
            28,
            comments=[{"author": "github-actions[bot]", "createdAt": _iso_hours_ago(13), "body": rse.STALE_DRAFT_REMINDER_MARKER}],
        )
        # 5. Idle 30h with warning 14h ago BUT author commented 8h ago -> relay only (6h..12h idle), NOT close.
        d_replied = make_draft(
            305,
            30,
            comments=[
                {"author": "github-actions[bot]", "createdAt": _iso_hours_ago(14), "body": rse.STALE_DRAFT_REMINDER_MARKER},
                {"author": "bob", "createdAt": _iso_hours_ago(8), "body": "还在整理补充材料"},
            ],
        )
        # 6. Warning 30h ago, author commented 14h ago, then silent again >= 12h -> fresh warning (NOT immediate close).
        d_replied_then_stale = make_draft(
            306,
            32,
            comments=[
                {"author": "github-actions[bot]", "createdAt": _iso_hours_ago(30), "body": rse.STALE_DRAFT_REMINDER_MARKER},
                {"author": "bob", "createdAt": _iso_hours_ago(14), "body": "已收到"},
            ],
        )
        # 7. Reminder posted by a human maintainer containing instruction words ('keep-draft'/'保留草稿'/'负控')
        #    must NOT self-exempt the draft once 12h grace elapses.
        d_human_warn_close = make_draft(
            307,
            30,
            comments=[
                {
                    "author": "YinkaiYu",
                    "createdAt": _iso_hours_ago(13),
                    "body": (
                        f"{rse.STALE_DRAFT_REMINDER_MARKER}\n"
                        "如负控/依赖等待，请加入 keep-draft / 保留草稿"
                    ),
                }
            ],
        )
        # 8. Truncated comments -> fail closed (protected).
        d_trunc = make_draft(308, 72, truncated=True)

        analysis = rse.analyze_collaboration_friction(
            [d_reserved, d_warn, d_grace, d_close, d_replied, d_replied_then_stale, d_human_warn_close, d_trunc],
            now_utc=NOW,
        )
        dl = analysis["draft_lifecycle"]
        self.assertEqual([x["number"] for x in dl["active_or_reserved"]], [301, 308])
        self.assertEqual([x["number"] for x in dl["stale_warn_eligible"]], [302, 306])
        self.assertEqual([x["number"] for x in dl["stale_close_eligible"]], [304, 307])
        self.assertEqual(sorted(x["number"] for x in dl["relay_eligible"]), [303, 305])


class PreflightParityAndWorkflowSafetyTests(unittest.TestCase):
    def test_normverify_input_paths_include_registrations_and_generated(self) -> None:
        self.assertTrue(preflight_pr.is_normverify_input_path("scripts/norm_verify_registrations/cn_05_045.json"))
        self.assertTrue(preflight_pr.is_normverify_input_path("CnLaw/Generated/Economic/S045/NormVerify.lean"))
        self.assertTrue(preflight_pr.is_normverify_input_path("CnLaw/Semantics/Economic/Tourism/ComplaintHandling.lean"))
        self.assertFalse(preflight_pr.is_normverify_input_path("docs/ROADMAP.md"))

    def test_normverify_report_diagnostics_parser(self) -> None:
        sample = (
            "MATCHED cn_05_045 art 1 mapped=12 material=12\n"
            "REVIEW cn_06_019 art 26 mapped=22 material=53\n"
            "TEXT COVERAGE cn_05_045 art 94 mapped=0 material=40\n"
            "ERROR: unregistered edition 2006-08-27 for Partnership\n"
        )
        issues = preflight_pr.parse_norm_verify_report_diagnostics(sample)
        self.assertEqual(len(issues), 3)
        self.assertFalse(any("art 1" in x for x in issues))

    def test_batch_size_and_parity_tracks(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            cov = root / "data" / "semantic_coverage" / "mega.json"
            cov.parent.mkdir(parents=True)
            rows = [{"law_id": f"cn_05_00{i}", "article": "1"} for i in range(5)]
            cov.write_text(json.dumps(rows), encoding="utf-8")
            res = preflight_pr.check_author_reviewer_parity(
                root,
                ["data/semantic_coverage/mega.json", "scripts/build_skeleton.py", "docs/ROADMAP.md"],
            )
            self.assertEqual(res.status, "WARN")
            self.assertTrue(any("5 statute(s)" in item for item in res.items))
            self.assertTrue(any("Engineering/Automation parity" in item for item in res.items))
            self.assertTrue(any("Docs/Roadmap parity" in item for item in res.items))

    def test_rsi_workflow_fork_safety_contract(self) -> None:
        wf = (ROOT / ".github" / "workflows" / "rsi-self-diagnosis.yml").read_text(encoding="utf-8")
        self.assertIn("ref: main", wf)
        self.assertIn("persist-credentials: false", wf)
        self.assertIn("concurrency:", wf)
        self.assertNotIn("pull_request_target", wf)
        self.assertIn("default: false", wf)

    def test_upsert_radar_issue_ignores_untrusted_author_spoofing(self) -> None:
        fake_response = {
            "data": {
                "search": {
                    "nodes": [
                        {
                            "number": 9999,
                            "title": rse.RADAR_TITLE,
                            "body": rse.RADAR_MARKER,
                            "author": {"login": "random-external-user"},
                            "authorAssociation": "NONE",
                        }
                    ]
                }
            }
        }
        with patch.object(rse, "_gh_graphql", return_value=fake_response):
            res = rse.upsert_radar_issue("lean-cn-law/lean-cn-law", "# test", apply=False)
        self.assertEqual(res["action"], "create")

        trusted_response = {
            "data": {
                "search": {
                    "nodes": [
                        {
                            "number": 4242,
                            "title": rse.RADAR_TITLE,
                            "body": rse.RADAR_MARKER,
                            "author": {"login": "github-actions"},
                            "authorAssociation": "NONE",
                        }
                    ]
                }
            }
        }
        with patch.object(rse, "_gh_graphql", return_value=trusted_response):
            res2 = rse.upsert_radar_issue("lean-cn-law/lean-cn-law", "# test", apply=False)
        self.assertEqual(res2, {"action": "update", "issue_number": 4242, "applied": False})

    def test_preserved_agenda_roundtrip_and_default_fallback(self) -> None:
        self.assertEqual(rse.extract_preserved_agenda(None), rse.DEFAULT_EVOLUTION_AGENDA)
        self.assertEqual(rse.extract_preserved_agenda("old body without markers"), rse.DEFAULT_EVOLUTION_AGENDA)
        custom_agenda = "1. **构建全国法自动形式化编译器**：面向 23,249 条推进新一代批量验证引擎。"
        body = f"header\n{rse.AGENDA_START}\n{custom_agenda}\n{rse.AGENDA_END}\nfooter\n"
        self.assertEqual(rse.extract_preserved_agenda(body), custom_agenda)

    def test_emerging_signals_and_evolution_header_and_full_control_tower_render(self) -> None:
        body = (
            "**仓库自进化建议**\n"
            "- 探索把跨省市地方性法规的冲突图谱做成交互式网页时间轴。\n"
        )
        items = rse.extract_micro_rsi_items(body)
        self.assertEqual(len(items), 1)
        self.assertEqual(rse.classify_friction_cluster(items[0]), rse.EMERGING_CLUSTER)

        harvested = rse.harvest_micro_rsi_from_prs(
            [{"number": 500, "state": "MERGED", "reviews": [{"author": "rev", "submittedAt": _iso_days_ago(1), "body": body}], "comments": []}]
        )
        clusters = rse.cluster_suggestions(harvested, promote_threshold=2)
        self.assertTrue(clusters[0]["is_emerging"])

        pulse = rse.collect_repo_evolution_pulse(ROOT, now_utc=NOW)
        self.assertTrue(pulse["available"])
        self.assertIsNotNone(pulse["norm_verify"])
        self.assertIsNotNone(pulse["defects"])
        self.assertGreater(pulse["lean_modules"].get("core", 0), 100)

        comm = rse.analyze_community_ecosystem(
            {
                "issues_total": 12,
                "issues": [
                    {"number": 900, "title": "长期未答议题", "body": "", "createdAt": _iso_days_ago(5), "author": "u1", "labels": ["roadmap"], "commentCount": 0},
                    {"number": 3670, "title": rse.RADAR_TITLE, "body": rse.RADAR_MARKER, "createdAt": _iso_days_ago(10), "author": "YinkaiYu", "labels": [], "commentCount": 0},
                ],
                "discussions_total": 4,
                "discussions": [
                    {"number": 88, "title": "路线图大讨论", "closed": False, "isAnswered": False, "author": "u2", "category": "Ideas", "commentCount": 3},
                ],
                "radar_comments": [
                    {"author": "alice", "createdAt": _iso_days_ago(0.2), "body": "建议把形式化内核进一步抽成跨法通用模块。\n补充说明"},
                    {"author": "github-actions[bot]", "createdAt": _iso_days_ago(0.1), "body": "bot noise"},
                ],
                "merged_prs_scanned": 25,
            },
            now_utc=NOW,
        )
        self.assertEqual(len(comm["unresponded_issues"]), 1)
        self.assertEqual(comm["unresponded_issues"][0]["number"], 900)
        self.assertEqual(len(comm["radar_proposals"]), 1)
        self.assertIn("形式化内核", comm["radar_proposals"][0]["summary"])

        md = rse.render_radar_markdown(
            rse.analyze_collaboration_friction([], now_utc=NOW),
            clusters,
            agenda_markdown="1. **自定义战略方向**：保留不被覆盖。",
            repo_pulse=pulse,
            community=comm,
        )
        self.assertIn(rse.AGENDA_START, md)
        self.assertIn("自定义战略方向", md)
        self.assertIn(rse.EMERGING_CLUSTER, md)
        self.assertIn("本帖评论区最新演进想法", md)
        self.assertIn("Discussion #88", md)
        self.assertIn("<details>", md)


if __name__ == "__main__":
    unittest.main()
