"""Regression tests for the RSI independent audit queue."""

import sys
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import repo_rsi_digest as rsi  # noqa: E402

HEAD = "a" * 40
OLD = "0" * 40
# Synthetic bodies based on the Markdown formats of #1710 and #1733.
AUDIT = f"""### Independent 3-Track Audit (`{HEAD}`)

- **Track 1 法源与条件** PASS　核对示例条文。
- **Track 2 工程与内核** PASS　核对示例测试。
- **Track 3 双语与链接** PASS　核对示例链接。

**VERDICT: CONVERGED**

<sub>示例署名</sub>"""
AUDIT_WITH_TABLE = AUDIT.replace("PASS　", "PASS。").replace(
    "\n- **Track 1",
    "\n| 条文 | 前提 | 结论 |\n| --- | --- | --- |\n| 示例 | 条件一 | 结论一 |\n\n- **Track 1",
    1,
).split("<sub>")[0]


class ReviewEvidenceTests(unittest.TestCase):
    def review(self, *, login="sample-reviewer", kind="User", state="COMMENTED", head=HEAD, body=AUDIT):
        return {"author": {"login": login, "__typename": kind}, "state": state,
                "commit": {"oid": head}, "body": body}

    def node(self, *reviews):
        return {
            "number": 1710, "headRefOid": HEAD, "mergeable": "MERGEABLE", "reviewDecision": None,
            "author": {"login": "sample-author"},
            "reviews": {"pageInfo": {"hasPreviousPage": False}, "nodes": list(reviews)},
            "latestOpinionatedReviews": {"pageInfo": {"hasNextPage": False}, "nodes": []},
            "commits": {"nodes": [{"commit": {"statusCheckRollup": {
                "state": "SUCCESS", "contexts": {"pageInfo": {"hasNextPage": False}, "nodes": [
                    {"name": name, "status": "COMPLETED", "conclusion": "SUCCESS"}
                    for name in ("verify", "verify-national")
                ]},
            }}}]},
        }

    def test_review_flows_to_digest_without_approval(self):
        node = self.node(self.review())
        graphql = {"data": {"repository": {"pullRequests": {
            "nodes": [node, dict(node, number=1711)], "pageInfo": {"hasNextPage": False},
        }}}}
        rest = [{"number": 1710, "head": {"sha": HEAD}}, {"number": 1711, "head": {"sha": OLD}}]
        with patch.object(rsi, "_gh_paginate", side_effect=[rest, [], []]), patch.object(
            rsi, "_gh_request", return_value=(graphql, {})
        ):
            snapshot = rsi.fetch_live_snapshot(rsi.DEFAULT_REPO, "test-token", max_pr_file_fetches=0)
        pr = snapshot["open_prs"][0]
        self.assertTrue(pr["independent_converged_head"])
        self.assertFalse(pr["approval_seen"])
        self.assertFalse(pr["approved_head"])
        metrics = rsi.compute_rsi_metrics(snapshot)
        self.assertEqual(metrics.review_queue, {
            "Independent audit converged": [1710], "Merge state unknown": [1711],
        })
        self.assertIn("Independent audit converged (1)", rsi.render_rsi_markdown(metrics))

    def test_fullwidth_period_table_and_unsigned_verdict(self):
        for body in (
            AUDIT, AUDIT_WITH_TABLE, AUDIT_WITH_TABLE.replace("核对示例条文。", "核对 BLOCKCHAIN 条文。"),
            AUDIT.replace("**VERDICT: CONVERGED**", "__VERDICT: CONVERGED__"),
            AUDIT.replace("**VERDICT: CONVERGED**", "VERDICT: __CONVERGED__"),
        ):
            with self.subTest(body=body):
                pr = rsi._review_metadata(self.node(self.review(body=body)))
                self.assertEqual(rsi.review_stage(pr), "Independent audit converged")
                self.assertFalse(pr["approved_head"])

    def test_audit_with_skill_template_comments(self):
        body = AUDIT_WITH_TABLE.replace("PASS。", "PASS — ").replace(
            "**VERDICT: CONVERGED**", "**VERDICT: CONVERGED**   <!-- 或 VERDICT: CHANGES_REQUIRED -->",
        )
        self.assertTrue(rsi._review_metadata(self.node(self.review(body=body)))["independent_converged_head"])

    def test_rejects_non_evidence(self):
        for review in (
            self.review(login="Sample-Author"), self.review(kind="Bot"),
            dict(self.review(), author=None), dict(self.review(), commit=None),
            self.review(head=OLD), self.review(body=AUDIT.replace(HEAD, OLD)),
            self.review(body=AUDIT.replace(HEAD, HEAD[:12])),
            self.review(body="\n".join("> " + line for line in AUDIT.splitlines())),
            self.review(body="```markdown\n" + AUDIT + "\n```"),
            self.review(body=AUDIT.replace("**VERDICT: CONVERGED**", "> **VERDICT: CONVERGED**")),
            self.review(body=AUDIT.replace(" PASS", " PASS / BLOCK")),
            self.review(body=AUDIT.replace("- **Track 1", "<!--\n- **Track 1").replace(
                "**VERDICT: CONVERGED**", "-->\n**VERDICT: CONVERGED**"
            )),
            self.review(body=AUDIT.replace(" PASS", " BLOCK", 1)),
            self.review(body=AUDIT.split("**VERDICT:")[0] + "**VERDICT: CONVER"),
            self.review(body=AUDIT_WITH_TABLE.replace("PASS。", "PASS。 BLOCK。", 1)),
            self.review(body=AUDIT_WITH_TABLE.replace("PASS。", "PASS　／　BLOCK。", 1)),
            self.review(body=AUDIT_WITH_TABLE.replace("PASS。", "PASS — CHANGES_REQUIRED。", 1)),
            self.review(body=AUDIT_WITH_TABLE.replace("PASS。", "PASS — **BLOCK**。", 1)),
            self.review(body=AUDIT_WITH_TABLE.replace("PASS。", "PASS — __BLOCK__。", 1)),
            self.review(body=AUDIT + "\n> 附录"),
            self.review(body=AUDIT + "\n<pre>Example</pre>"),
            self.review(body=AUDIT_WITH_TABLE.replace("PASS。", "PASS — ／ BLOCK。", 1)),
            self.review(body=AUDIT_WITH_TABLE.replace("PASS。", "PASS。复核仍为 FAIL。", 1)),
            self.review(body=AUDIT_WITH_TABLE.replace("PASS。", "PASS <!-- 说明 --> ／ BLOCK。", 1)),
            self.review(body=AUDIT_WITH_TABLE.replace("VERDICT: CONVERGED", "VERDICT:<!-- -->CONVERGED")),
            self.review(body=AUDIT_WITH_TABLE.replace("VERDICT: CONVERGED", "VERDICT: CON<!-- -->VERGED")),
            self.review(body=AUDIT_WITH_TABLE + "<!-- 未闭合"),
            self.review(body=AUDIT_WITH_TABLE + "```text\n未关闭"),
            self.review(body=AUDIT_WITH_TABLE + "\nVERDICT: CONVERGED"),
            self.review(body=AUDIT_WITH_TABLE.replace("- **Track 2", "```\n- **Track 2")
                        .replace("- **Track 3", "```\n- **Track 3")),
            self.review(body=AUDIT[:-2]),
            self.review(state="DISMISSED"), self.review(state="PENDING"),
        ):
            with self.subTest(review=review):
                self.assertEqual(rsi.review_stage(rsi._review_metadata(self.node(review))), "Independent review")

    def test_later_review_supersedes_or_opposes(self):
        for later in (
            self.review(state="DISMISSED"),
            self.review(body="Withdrawing my earlier verdict."),
            self.review(body=AUDIT.replace("VERDICT: CONVERGED", "VERDICT: CHANGES_REQUIRED")),
            self.review(login="another", body="**VERDICT: CHANGES_REQUIRED**"),
            self.review(login="another", body="仍需修订。\n\nVERDICT: CHANGES_REQUIRED"),
            self.review(login="another", state="CHANGES_REQUESTED"),
        ):
            with self.subTest(later=later):
                self.assertFalse(rsi._review_metadata(self.node(self.review(), later))["independent_converged_head"])
        for later in (self.review(state="PENDING"), self.review(head=OLD, state="DISMISSED")):
            with self.subTest(later=later):
                self.assertTrue(rsi._review_metadata(self.node(self.review(), later))["independent_converged_head"])

    def test_explicit_objection_survives_supplemental_comment(self):
        for body in (
            "**VERDICT: CHANGES_REQUIRED** <!-- 待作者修订 -->",
            "**VERDICT: CHANGES_REQUIRED** — unresolved finding",
            "VERDICT: CHANGES_REQUIRED <!-- 说明 --> — unresolved finding",
            "**VERDICT: CHANGES_REQUIRED — 台账有误。**",
            "VERDICT: CHANGES_REQUIRED。台账有误。",
            "**VERDICT: CHANGES_REQUIRED**。仍有实质问题",
            "<p>Context</p>\n\nVERDICT: CHANGES_REQUIRED",
            "VERDICT: CONVERGED / CHANGES_REQUIRED",
            "VERDICT: __CHANGES_REQUIRED__",
            "__VERDICT: CHANGES_REQUIRED__",
            "<pre>Example</pre>\n\nVERDICT: CHANGES_REQUIRED",
            "> 摘录\n## 修订\nVERDICT: CHANGES_REQUIRED",
        ):
            with self.subTest(body=body):
                objection = self.review(login="another", body=body)
                followup = self.review(login="another", body="补充了定位。")
                node = self.node(self.review(), objection, followup)
                self.assertFalse(rsi._review_metadata(node)["independent_converged_head"])

    def test_only_same_reviewer_full_audit_clears_objection(self):
        objection = self.review(login="another", body="VERDICT: CHANGES_REQUIRED")
        for followup in (
            self.review(login="another", body="VERDICT: CONVERGED"),
            self.review(login="another", body="- **Track 1 法源与条件**: BLOCK\n\nVERDICT: CONVERGED"),
            self.review(login="another", body=AUDIT.replace("PASS", "PASS — **BLOCK**", 1)),
            self.review(login="another", body=AUDIT + "\n> 摘录\n## 修订\nVERDICT: CHANGES_REQUIRED"),
            self.review(login="third"),
        ):
            with self.subTest(followup=followup):
                node = self.node(self.review(), objection, followup)
                self.assertFalse(rsi._review_metadata(node)["independent_converged_head"])
        node = self.node(self.review(), objection, self.review(login="another", body=AUDIT_WITH_TABLE))
        self.assertTrue(rsi._review_metadata(node)["independent_converged_head"])

    def test_incomplete_review_prevents_convergence_until_rechecked(self):
        incomplete = self.review(login="another", body="**VERDICT: CHANGES_REQUIRED** <!-- 未闭合")
        followup = self.review(login="another", body="补充了定位。")
        node = self.node(self.review(), incomplete, followup)
        self.assertFalse(rsi._review_metadata(node)["independent_converged_head"])

    def test_quoted_or_fenced_objection_is_not_a_verdict(self):
        for body in (
            "> VERDICT: CHANGES_REQUIRED", "> 示例\nVERDICT: CHANGES_REQUIRED",
            "```text <!-- 示例 -->\nVERDICT: CHANGES_REQUIRED\n```",
            "<!--\nVERDICT: CHANGES_REQUIRED\n-->", "    VERDICT: CHANGES_REQUIRED",
            "<pre>\nVERDICT: CHANGES_REQUIRED\n</pre>",
            "<code>\nVERDICT: CHANGES_REQUIRED\n</code>",
            '<PRE class="example"><code>\n__VERDICT: CHANGES_REQUIRED__\n</code></PRE>',
        ):
            with self.subTest(body=body):
                node = self.node(self.review(), self.review(login="another", body=body))
                self.assertTrue(rsi._review_metadata(node)["independent_converged_head"])

    def test_incomplete_review_data_cannot_supply_evidence(self):
        for key, flag in (("reviews", "hasPreviousPage"), ("latestOpinionatedReviews", "hasNextPage")):
            with self.subTest(connection=key):
                node = self.node(self.review())
                node[key]["pageInfo"][flag] = True
                self.assertFalse(rsi._review_metadata(node)["independent_converged_head"])

    def test_existing_queue_gates_take_precedence(self):
        pr = rsi._review_metadata(self.node(self.review()))
        for overrides, stage in (
            ({"draft": True}, "Draft"),
            ({"mergeable": "CONFLICTING"}, "Conflict"),
            ({"mergeable": "UNKNOWN"}, "Merge state unknown"),
            ({"changes_requested": True, "checks": "RECHECK"}, "Changes requested"),
            ({"checks": "RECHECK"}, "Check CI"),
            ({"labels": ["needs-owner-decision"]}, "Owner decision"),
            ({"labels": ["needs-legal-review"]}, "Legal review"),
            ({"approved_head": True}, "Recheck before merge"),
        ):
            with self.subTest(stage=stage):
                self.assertEqual(rsi.review_stage(dict(pr, **overrides)), stage)
        node = self.node(self.review())
        node["latestOpinionatedReviews"]["nodes"] = [self.review(head=OLD, state="CHANGES_REQUESTED")]
        blocked = rsi._review_metadata(node)
        self.assertFalse(blocked["independent_converged_head"])
        self.assertEqual(rsi.review_stage(blocked), "Changes requested")
