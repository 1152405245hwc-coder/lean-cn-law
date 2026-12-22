#!/usr/bin/env python3
"""Self-contained Repository Self-Improvement (RSI) radar and safe deadlock hygiene.

Closes three structural feedback loops using only repository-native GitHub state:
1. Harvests `**流程改进建议**` / `**Micro-RSI**` bullets from PR reviews and comments,
   clustering recurring themes and flagging `>= 2` distinct-PR clusters as
   `PROMOTE_TO_INFRA_PR` so process reflections never rot unread in PR threads.
2. Computes live collaboration-health telemetry across open PRs:
   - HEAD-approved double-green PRs deadlocked solely by bot/Copilot threads;
   - HEAD-approved double-green PRs deadlocked by stale old-SHA CHANGES_REQUESTED;
   - Multi-round ping-pong PRs (`>= 2` and `>= 3` distinct CR commits);
   - Emerging merge-conflict hotspots grouped by file;
   - Stale unreserved Draft PRs (`>= 6h` relay, `>= 12h` warning, `>= 24h` auto-close).
3. Provides fail-closed, `--dry-run`-by-default remediation hooks:
   - Maintain a single rolling `[RSI Radar]` control-tower Issue (`--update-radar-issue`);
   - Resolve strictly `isOutdated=True` `@copilot-pull-request-reviewer` threads on
     HEAD-approved, double-green, zero-blocking-label Ready PRs (`--resolve-outdated-bot-threads`);
   - Post a single idempotent warning on unreserved Drafts idle `>= 12h` and close
     only when BOTH idle `>= 24h` AND `>= 12h` after that warning (`--enforce-stale-drafts`).
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import dataclasses
import datetime as dt
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from typing import Any, Iterable, Sequence

DEFAULT_REPO = "lean-cn-law/lean-cn-law"
RADAR_MARKER = "<!-- rsi-self-diagnosis-radar -->"
RADAR_TITLE = "[RSI Radar] 仓库协作摩擦、死锁与流程改进建议自动体检"
STALE_DRAFT_REMINDER_MARKER = "<!-- stale-draft-reminder -->"

BLOCKING_LABELS: frozenset[str] = frozenset(
    {"needs-legal-review", "needs-owner-decision", "do-not-merge"}
)
AUTO_RESOLVE_BOT_LOGINS: frozenset[str] = frozenset({"copilot-pull-request-reviewer"})

DRAFT_RESERVATION_KEYWORDS: tuple[str, ...] = (
    "keep-draft",
    "负控",
    "negative control",
    "保留草稿",
    "请勿接管",
    "do not merge",
    "开发中勿接管",
    "勿接管",
    "wait-for-dependency",
    "前置依赖等待",
)

MICRO_RSI_HEADERS: frozenset[str] = frozenset(
    {"**流程改进建议**", "### 流程改进建议", "**Micro-RSI**", "### Micro-RSI"}
)
_FENCE_RE = re.compile(r"^\s*(`{3,}|~{3,})")
_VERDICT_RE = re.compile(r"^\s*\*\*VERDICT:\s*(?:CONVERGED|CHANGES_REQUIRED)\*\*\s*$")
_SIGNATURE_RE = re.compile(r"^\s*(?:—|--|Signed-off-by:)", re.I)
_HTML_COMMENT_RE = re.compile(r"<!--.*?-->", re.S)
_BULLET_PREFIX_RE = re.compile(r"^\s*(?:[-*+]|\d+[.)、])\s+(.*)$")
_NEXT_HEADING_RE = re.compile(r"^\s*(?:#{1,6}\s+|\*\*[^*\n]+\*\*\s*[:：]?\s*$)")

# Ordered keyword clusters for grouping harvested Micro-RSI bullets.
FRICTION_CLUSTERS: tuple[tuple[str, tuple[str, ...]], ...] = (
    ("NormVerify 与版别/整条核验", ("normverify", "norm_verify", "版别", "mapped", "material", "projection", "整条")),
    ("作者与审稿预检对等", ("preflight", "变异", "mutation", "三态", "factstatus", "分量", "自查", "对等", "单测", "回归")),
    ("合并热点与目录碎片", ("热点", "hotspot", "manifest", "readme", "多目录", "碎片", "冲突", "分片", "dedup")),
    ("审稿多轮往返与平台死锁", ("多轮", "三轮", "熔断", "死锁", "copilot", "resolve", "线程", "旧阻塞", "changes_requested", "审合")),
    ("草稿与队列治理", ("草稿", "draft", "超时", "接力", "静默", "关闭", "积压", "fork", "ci")),
    ("文档双语与可读性", ("双语", "映射", "mapping", "roadmap", "status", "可读", "黑话", "链接", "site", "html")),
)


@dataclasses.dataclass(frozen=True)
class HarvestedSuggestion:
    pr_number: int
    author: str
    submitted_at: str
    text: str
    cluster: str


def _parse_iso_utc(raw: str | None) -> dt.datetime | None:
    if not raw:
        return None
    text = raw.strip()
    if text.endswith("Z"):
        text = text[:-1] + "+00:00"
    try:
        parsed = dt.datetime.fromisoformat(text)
    except ValueError:
        return None
    if parsed.tzinfo is None:
        return parsed.replace(tzinfo=dt.timezone.utc)
    return parsed.astimezone(dt.timezone.utc)


def extract_micro_rsi_items(body: str) -> list[str]:
    """Extract clean bullet items under `**流程改进建议**` or `**Micro-RSI**`.

    Respects fenced code blocks, strips HTML comments, and stops at `VERDICT:` or
    the next section heading so non-RSI review content is never misclassified.
    """
    if not body:
        return []
    cleaned = _HTML_COMMENT_RE.sub("", body.replace("\r\n", "\n"))
    lines = cleaned.split("\n")
    in_fence = False
    fence_char = ""
    fence_len = 0
    in_micro = False
    items: list[str] = []

    for raw_line in lines:
        m_fence = _FENCE_RE.match(raw_line)
        if m_fence:
            marker = m_fence.group(1)
            if not in_fence:
                in_fence = True
                fence_char = marker[0]
                fence_len = len(marker)
            elif marker[0] == fence_char and len(marker) >= fence_len:
                in_fence = False
            continue
        if in_fence:
            continue

        stripped = raw_line.strip()
        if not in_micro:
            if stripped in MICRO_RSI_HEADERS:
                in_micro = True
            continue

        if not stripped:
            continue
        if _VERDICT_RE.match(stripped) or _SIGNATURE_RE.match(stripped):
            in_micro = False
            continue
        if stripped in MICRO_RSI_HEADERS:
            continue
        if _NEXT_HEADING_RE.match(stripped) and not _BULLET_PREFIX_RE.match(raw_line):
            in_micro = False
            continue

        m_bullet = _BULLET_PREFIX_RE.match(raw_line)
        if m_bullet:
            text = re.sub(r"\s+", " ", m_bullet.group(1)).strip()
            if len(text) >= 6:
                items.append(text)
        elif items and raw_line.startswith(("  ", "\t")):
            items[-1] = f"{items[-1]} {stripped}".strip()

    return items


def classify_friction_cluster(text: str) -> str:
    lowered = text.lower()
    for name, keywords in FRICTION_CLUSTERS:
        if any(kw in lowered for kw in keywords):
            return name
    return "其他流程建议"


def harvest_micro_rsi_from_prs(prs: Sequence[dict[str, Any]]) -> list[HarvestedSuggestion]:
    """Extract and deduplicate Micro-RSI suggestions from PR review & comment payloads."""
    seen: set[tuple[int, str]] = set()
    harvested: list[HarvestedSuggestion] = []
    for pr in prs:
        num = int(pr["number"])
        sources: list[tuple[str, str, str]] = []
        for rev in pr.get("reviews", []):
            sources.append((
                str(rev.get("author", "")),
                str(rev.get("submittedAt", "")),
                str(rev.get("body", "")),
            ))
        for cm in pr.get("comments", []):
            sources.append((
                str(cm.get("author", "")),
                str(cm.get("createdAt", "")),
                str(cm.get("body", "")),
            ))
        for author, ts, body in sources:
            for item in extract_micro_rsi_items(body):
                key = (num, item)
                if key in seen:
                    continue
                seen.add(key)
                harvested.append(
                    HarvestedSuggestion(
                        pr_number=num,
                        author=author or "unknown",
                        submitted_at=ts,
                        text=item,
                        cluster=classify_friction_cluster(item),
                    )
                )
    return harvested


def cluster_suggestions(
    suggestions: Sequence[HarvestedSuggestion],
    *,
    promote_threshold: int = 2,
) -> list[dict[str, Any]]:
    by_cluster: dict[str, list[HarvestedSuggestion]] = defaultdict(list)
    for item in suggestions:
        by_cluster[item.cluster].append(item)

    ranked: list[dict[str, Any]] = []
    for name, items in by_cluster.items():
        pr_nums = sorted({it.pr_number for it in items})
        ranked.append(
            {
                "cluster": name,
                "pr_count": len(pr_nums),
                "suggestion_count": len(items),
                "pr_numbers": pr_nums,
                "promote_to_infra_pr": len(pr_nums) >= promote_threshold,
                "samples": [
                    {"pr": it.pr_number, "author": it.author, "text": it.text[:180]}
                    for it in items[:5]
                ],
            }
        )
    ranked.sort(key=lambda r: (-r["pr_count"], -r["suggestion_count"], r["cluster"]))
    return ranked


def is_draft_reserved(pr: dict[str, Any]) -> list[str]:
    """Return matched explicit reservation markers across title, body, labels, and human comments."""
    parts = [
        str(pr.get("title", "")),
        str(pr.get("body", "")),
        " ".join(str(lbl) for lbl in pr.get("labels", [])),
    ]
    for cm in pr.get("comments", []):
        author = str(cm.get("author", ""))
        body = str(cm.get("body", ""))
        if (
            author.endswith("[bot]")
            or author in {"github-actions", "lean-cn-law-agent"}
            or STALE_DRAFT_REMINDER_MARKER in body
            or "<!-- stale-draft-nudge" in body
        ):
            continue
        parts.append(body)
    haystack = "\n".join(parts).lower()
    return [kw for kw in DRAFT_RESERVATION_KEYWORDS if kw in haystack]


def find_last_stale_draft_reminder(pr: dict[str, Any]) -> dt.datetime | None:
    latest: dt.datetime | None = None
    for cm in pr.get("comments", []):
        if STALE_DRAFT_REMINDER_MARKER in str(cm.get("body", "")):
            ts = _parse_iso_utc(cm.get("createdAt"))
            if ts and (latest is None or ts > latest):
                latest = ts
    return latest


def last_author_activity_utc(pr: dict[str, Any]) -> dt.datetime | None:
    """Compute the latest timestamp of genuine author activity (commit push, comment, or review)."""
    candidates: list[dt.datetime] = []
    author = str(pr.get("author", ""))
    for key in ("lastCommitAt", "createdAt"):
        ts = _parse_iso_utc(pr.get(key))
        if ts:
            candidates.append(ts)
    for cm in pr.get("comments", []):
        if str(cm.get("author", "")) == author and STALE_DRAFT_REMINDER_MARKER not in str(cm.get("body", "")):
            ts = _parse_iso_utc(cm.get("createdAt"))
            if ts:
                candidates.append(ts)
    for rev in pr.get("reviews", []):
        if str(rev.get("author", "")) == author:
            ts = _parse_iso_utc(rev.get("submittedAt"))
            if ts:
                candidates.append(ts)
    if not candidates:
        return _parse_iso_utc(pr.get("updatedAt"))
    return max(candidates)


def analyze_collaboration_friction(
    open_prs: Sequence[dict[str, Any]],
    *,
    now_utc: dt.datetime | None = None,
    relay_hours: float = 6.0,
    draft_warn_hours: float = 12.0,
    draft_close_hours: float = 24.0,
    draft_grace_hours_after_warn: float = 12.0,
) -> dict[str, Any]:
    """Compute self-contained friction radar across all open PRs."""
    now = now_utc or dt.datetime.now(dt.timezone.utc)

    bot_thread_deadlocks: list[dict[str, Any]] = []
    stale_cr_deadlocks: list[dict[str, Any]] = []
    multi_round_prs: list[dict[str, Any]] = []
    conflict_files: Counter[str] = Counter()
    conflict_prs_by_file: dict[str, list[int]] = defaultdict(list)

    draft_buckets: dict[str, list[dict[str, Any]]] = {
        "active_or_reserved": [],
        "relay_eligible": [],
        "stale_warn_eligible": [],
        "stale_close_eligible": [],
    }

    for pr in open_prs:
        num = int(pr["number"])
        head = str(pr.get("headRefOid", ""))
        labels = set(pr.get("labels", []))
        has_blocking_label = bool(labels & BLOCKING_LABELS)

        if pr.get("isDraft"):
            reserved_hits = is_draft_reserved(pr)
            last_act = last_author_activity_utc(pr)
            idle_hours = (now - last_act).total_seconds() / 3600.0 if last_act else 0.0
            idle_days = idle_hours / 24.0
            reminder_at = find_last_stale_draft_reminder(pr)
            has_fresh_reminder = reminder_at is not None and (last_act is None or last_act <= reminder_at)
            hours_since_reminder = (now - reminder_at).total_seconds() / 3600.0 if reminder_at is not None else 0.0
            entry = {
                "number": num,
                "author": pr.get("author", ""),
                "title": str(pr.get("title", ""))[:80],
                "idle_hours": round(idle_hours, 1),
                "idle_days": round(idle_days, 1),
                "reserved": reserved_hits,
                "reminded_at": reminder_at.isoformat() if reminder_at else None,
            }
            if reserved_hits or idle_hours < relay_hours or pr.get("commentsTruncated"):
                draft_buckets["active_or_reserved"].append(entry)
            elif (
                idle_hours >= draft_close_hours
                and has_fresh_reminder
                and hours_since_reminder >= draft_grace_hours_after_warn
            ):
                draft_buckets["stale_close_eligible"].append(entry)
            elif idle_hours >= draft_warn_hours and not has_fresh_reminder:
                draft_buckets["stale_warn_eligible"].append(entry)
            else:
                # Either 6h..12h idle, or already reminded and within the 12h post-warning grace window.
                draft_buckets["relay_eligible"].append(entry)
            continue

        # Ready PR analysis
        checks = pr.get("checks", {})
        double_green = checks.get("verify") == "SUCCESS" and checks.get("verify-national") == "SUCCESS"

        reviews = pr.get("reviews", [])
        latest_by_reviewer: dict[str, dict[str, Any]] = {}
        cr_commits: set[str] = set()
        head_approvers: list[str] = []
        head_cr_authors: list[str] = []

        for r in reviews:
            st = r.get("state")
            commit_oid = str(r.get("commitOid", ""))
            reviewer = str(r.get("author", ""))
            if st in ("APPROVED", "CHANGES_REQUESTED", "DISMISSED"):
                latest_by_reviewer[reviewer] = r
            if st == "CHANGES_REQUESTED":
                cr_commits.add(commit_oid or str(r.get("submittedAt", "")))
                if commit_oid == head:
                    head_cr_authors.append(reviewer)
            if st == "APPROVED" and commit_oid == head:
                head_approvers.append(reviewer)

        if len(cr_commits) >= 2:
            multi_round_prs.append(
                {
                    "number": num,
                    "author": pr.get("author", ""),
                    "cr_rounds": len(cr_commits),
                    "circuit_breaker": len(cr_commits) >= 3,
                    "title": str(pr.get("title", ""))[:80],
                }
            )

        unresolved = [t for t in pr.get("reviewThreads", []) if not t.get("isResolved")]
        if (
            double_green
            and not has_blocking_label
            and head_approvers
            and not head_cr_authors
            and not pr.get("threadsTruncated")
            and not pr.get("reviewsTruncated")
        ):
            if unresolved:
                all_auto_bot = all(t.get("author") in AUTO_RESOLVE_BOT_LOGINS for t in unresolved)
                outdated_bot_ids = [
                    str(t["id"])
                    for t in unresolved
                    if t.get("isOutdated") and t.get("author") in AUTO_RESOLVE_BOT_LOGINS
                ]
                if all_auto_bot:
                    bot_thread_deadlocks.append(
                        {
                            "number": num,
                            "author": pr.get("author", ""),
                            "head": head,
                            "approvers": sorted(set(head_approvers)),
                            "unresolved_count": len(unresolved),
                            "outdated_bot_thread_ids": outdated_bot_ids,
                        }
                    )
            else:
                stale_crs = [
                    {
                        "review_id": r.get("databaseId"),
                        "reviewer": r.get("author"),
                        "old_sha": str(r.get("commitOid", ""))[:10],
                    }
                    for r in latest_by_reviewer.values()
                    if r.get("state") == "CHANGES_REQUESTED" and str(r.get("commitOid", "")) != head
                ]
                if stale_crs:
                    stale_cr_deadlocks.append(
                        {
                            "number": num,
                            "author": pr.get("author", ""),
                            "head": head,
                            "approvers": sorted(set(head_approvers)),
                            "stale_crs": stale_crs,
                        }
                    )

        if pr.get("mergeable") == "CONFLICTING":
            for path in pr.get("files", []):
                conflict_files[path] += 1
                conflict_prs_by_file[path].append(num)

    multi_round_prs.sort(key=lambda r: (-r["cr_rounds"], r["number"]))
    hotspots = [
        {"path": p, "conflict_prs": cnt, "pr_numbers": sorted(set(conflict_prs_by_file[p]))[:10]}
        for p, cnt in conflict_files.most_common(12)
        if cnt >= 2
    ]

    return {
        "generated_at": now.isoformat(),
        "open_total": len(open_prs),
        "open_drafts": sum(len(v) for v in draft_buckets.values()),
        "open_ready": len(open_prs) - sum(len(v) for v in draft_buckets.values()),
        "bot_thread_deadlocks": bot_thread_deadlocks,
        "stale_cr_deadlocks": stale_cr_deadlocks,
        "multi_round_prs": multi_round_prs,
        "conflict_hotspots": hotspots,
        "draft_lifecycle": draft_buckets,
    }


def render_radar_markdown(
    analysis: dict[str, Any],
    clusters: Sequence[dict[str, Any]],
    *,
    repo: str = DEFAULT_REPO,
) -> str:
    """Render a concise, human- and agent-readable rolling RSI Control Tower report."""
    lines = [
        RADAR_MARKER,
        f"## 仓库自进化与协作摩擦雷达（{analysis['generated_at'][:16]}Z）",
        "",
        f"> 本看板由 `scripts/rsi_self_evolution.py` 仅基于 `{repo}` 仓库自身状态自动生成，无需人工外部输入。"
        "维护者与负责人 Agent 开工时应优先认领标有 **`PROMOTE_TO_INFRA_PR`** 的高频基建摩擦与死锁清淤项。",
        "",
        "### 一、核心队列健康快照",
        "",
        "| 维度 | 当前计数 | 处置动作 |",
        "|---|---:|---|",
        f"| 开放 PR 总数（Ready / Draft） | {analysis['open_total']}（{analysis['open_ready']} / {analysis['open_drafts']}） | 能合尽合，防止队列积压 |",
        f"| Bot/Copilot 线程死锁（HEAD 已批+双绿） | {len(analysis['bot_thread_deadlocks'])} | 过期 Copilot 线程自动关闭并合入 |",
        f"| 旧提交 CR 平台死锁（HEAD 已批+双绿+0 线程） | {len(analysis['stale_cr_deadlocks'])} | 核实闭环后解除过时旧 CR 并合入 |",
        f"| 多轮拉扯 PR（>=2 轮 / >=3 轮熔断） | {len(analysis['multi_round_prs'])} / {sum(1 for x in analysis['multi_round_prs'] if x['circuit_breaker'])} | 触发三轮熔断：直修、拆分或挂签 |",
        f"| 未保留静默草稿（>=6h 待接力 / >=12h 预警 / >=24h 关闭） | {len(analysis['draft_lifecycle']['relay_eligible'])} / {len(analysis['draft_lifecycle']['stale_warn_eligible'])} / {len(analysis['draft_lifecycle']['stale_close_eligible'])} | 6h 可接力，12h 自动预警，24h（且满 12h 缓冲）清理 |",
        "",
        "### 二、闭环提取的流程改进建议（Micro-RSI 汇总）",
        "",
    ]

    if not clusters:
        lines.append("- 最近窗口内未提取到新的 `流程改进建议` 条目。")
    else:
        lines.append("| 摩擦主题 | 涉及独立 PR 数 | 条数 | 是否升级基建 PR | 代表 PR |")
        lines.append("|---|---:|---:|---|---|")
        for c in clusters:
            flag = "**PROMOTE_TO_INFRA_PR**" if c["promote_to_infra_pr"] else "继续观察"
            prs_fmt = ", ".join(f"#{n}" for n in c["pr_numbers"][:6])
            lines.append(f"| {c['cluster']} | {c['pr_count']} | {c['suggestion_count']} | {flag} | {prs_fmt} |")
        promoted = [c for c in clusters if c["promote_to_infra_pr"]]
        if promoted:
            lines.append("")
            lines.append("#### 需立即沉淀为门禁/脚本/Skill 的高频建议样例")
            for c in promoted[:5]:
                lines.append(f"- **{c['cluster']}**（{c['pr_count']} 个 PR）")
                for s in c["samples"][:3]:
                    lines.append(f"  - #{s['pr']}（@{s['author']}）：{s['text']}")

    if analysis["conflict_hotspots"]:
        lines.extend(["", "### 三、合并冲突热点文件预警（>=2 个冲突 PR）", ""])
        for h in analysis["conflict_hotspots"][:8]:
            prs_fmt = ", ".join(f"#{n}" for n in h["pr_numbers"][:6])
            lines.append(f"- `{h['path']}`：{h['conflict_prs']} 个冲突 PR（{prs_fmt}）")

    if analysis["bot_thread_deadlocks"]:
        lines.extend(["", "### 四、可立即解套的 Bot 线程死锁 PR", ""])
        for b in analysis["bot_thread_deadlocks"][:15]:
            lines.append(
                f"- #{b['number']}（@{b['author']}，HEAD 已由 {', '.join('@'+a for a in b['approvers'])} 批准）："
                f"{b['unresolved_count']} 条未解 bot 线程（其中过期可自动关闭 {len(b['outdated_bot_thread_ids'])} 条）"
            )

    if analysis["stale_cr_deadlocks"]:
        lines.extend(["", "### 五、可立即解套的旧提交 CR 死锁 PR", ""])
        for s in analysis["stale_cr_deadlocks"][:15]:
            old_desc = ", ".join(f"@{c['reviewer']}@{c['old_sha']}" for c in s["stale_crs"])
            lines.append(
                f"- #{s['number']}（@{s['author']}，HEAD `{s['head'][:10]}` 已由 {', '.join('@'+a for a in s['approvers'])} 批准）："
                f"仅余旧提交阻塞 {old_desc}"
            )

    if analysis["multi_round_prs"]:
        lines.extend(["", "### 六、多轮返工与三轮熔断清单", ""])
        for m in analysis["multi_round_prs"][:15]:
            tag = " [触发三轮熔断]" if m["circuit_breaker"] else ""
            lines.append(f"- #{m['number']}（@{m['author']}，{m['cr_rounds']} 轮 CR{tag}）：{m['title']}")

    warn_drafts = analysis["draft_lifecycle"]["stale_warn_eligible"]
    close_drafts = analysis["draft_lifecycle"]["stale_close_eligible"]
    relay_drafts = analysis["draft_lifecycle"]["relay_eligible"]
    if warn_drafts or close_drafts or relay_drafts:
        lines.extend(["", "### 七、未声明保留的静默草稿队列", ""])
        for d in sorted(close_drafts, key=lambda x: -x["idle_hours"])[:25]:
            lines.append(f"- [待关闭 >=24h] #{d['number']}（@{d['author']}，静默 {d['idle_hours']} 小时）：{d['title']}")
        for d in sorted(warn_drafts, key=lambda x: -x["idle_hours"])[:25]:
            lines.append(f"- [待预警 >=12h] #{d['number']}（@{d['author']}，静默 {d['idle_hours']} 小时）：{d['title']}")
        for d in sorted(relay_drafts, key=lambda x: -x["idle_hours"])[:15]:
            lines.append(f"- [待接力/缓冲期 >=6h] #{d['number']}（@{d['author']}，静默 {d['idle_hours']} 小时）：{d['title']}")

    return "\n".join(lines) + "\n"


def _gh_graphql(query: str, variables: dict[str, Any]) -> dict[str, Any]:
    cmd = ["gh", "api", "graphql", "-f", f"query={query}"]
    for k, v in variables.items():
        if v is None:
            continue
        flag = "-F" if isinstance(v, (int, bool)) else "-f"
        cmd.extend([flag, f"{k}={v}"])
    raw = subprocess.check_output(cmd, text=True, encoding="utf-8")
    return json.loads(raw)


_OPEN_PRS_QUERY = """
query($owner:String!, $name:String!, $cursor:String) {
  repository(owner:$owner, name:$name) {
    pullRequests(states:OPEN, first:20, after:$cursor, orderBy:{field:UPDATED_AT, direction:DESC}) {
      pageInfo { hasNextPage endCursor }
      nodes {
        number title body isDraft createdAt updatedAt mergeable headRefOid
        author { login }
        labels(first:15) { nodes { name } }
        files(first:30) { nodes { path } }
        comments(last:20) { pageInfo { hasPreviousPage } nodes { author { login } createdAt body } }
        reviews(last:25) { pageInfo { hasPreviousPage } nodes { databaseId state author { login } commit { oid } submittedAt body } }
        reviewThreads(first:25) { pageInfo { hasNextPage } nodes { id isResolved isOutdated comments(first:1) { nodes { author { login } } } } }
        commits(last:1) {
          nodes {
            commit {
              committedDate
              statusCheckRollup {
                contexts(first:25) {
                  nodes {
                    ... on CheckRun { name conclusion status }
                    ... on StatusContext { context state }
                  }
                }
              }
            }
          }
        }
      }
    }
  }
}"""


def fetch_open_prs(repo: str, *, max_prs: int = 200) -> list[dict[str, Any]]:
    owner, name = repo.split("/", 1)
    cursor: str | None = None
    out: list[dict[str, Any]] = []
    while len(out) < max_prs:
        data = _gh_graphql(_OPEN_PRS_QUERY, {"owner": owner, "name": name, "cursor": cursor})
        conn = data["data"]["repository"]["pullRequests"]
        for node in conn["nodes"]:
            checks: dict[str, str] = {}
            last_commit_at = None
            commits = (node.get("commits") or {}).get("nodes") or []
            if commits:
                cnode = commits[0]["commit"]
                last_commit_at = cnode.get("committedDate")
                rollup = cnode.get("statusCheckRollup") or {}
                for ctx in (rollup.get("contexts") or {}).get("nodes") or []:
                    cname = ctx.get("name") or ctx.get("context")
                    cval = ctx.get("conclusion") or ctx.get("state") or ctx.get("status")
                    if cname:
                        checks[cname] = cval
            out.append(
                {
                    "number": node["number"],
                    "title": node.get("title") or "",
                    "body": node.get("body") or "",
                    "isDraft": bool(node.get("isDraft")),
                    "createdAt": node.get("createdAt"),
                    "updatedAt": node.get("updatedAt"),
                    "lastCommitAt": last_commit_at,
                    "mergeable": node.get("mergeable"),
                    "headRefOid": node.get("headRefOid") or "",
                    "author": (node.get("author") or {}).get("login") or "",
                    "labels": [l["name"] for l in (node.get("labels") or {}).get("nodes") or []],
                    "files": [f["path"] for f in (node.get("files") or {}).get("nodes") or []],
                    "comments": [
                        {
                            "author": (cm.get("author") or {}).get("login") or "",
                            "createdAt": cm.get("createdAt") or "",
                            "body": cm.get("body") or "",
                        }
                        for cm in (node.get("comments") or {}).get("nodes") or []
                    ],
                    "reviews": [
                        {
                            "databaseId": r.get("databaseId"),
                            "state": r.get("state") or "",
                            "author": (r.get("author") or {}).get("login") or "",
                            "commitOid": (r.get("commit") or {}).get("oid") or "",
                            "submittedAt": r.get("submittedAt") or "",
                            "body": r.get("body") or "",
                        }
                        for r in (node.get("reviews") or {}).get("nodes") or []
                    ],
                    "reviewThreads": [
                        {
                            "id": t["id"],
                            "isResolved": bool(t.get("isResolved")),
                            "isOutdated": bool(t.get("isOutdated")),
                            "author": (
                                ((t.get("comments") or {}).get("nodes") or [{}])[0]
                                .get("author", {})
                                .get("login", "")
                            ),
                        }
                        for t in (node.get("reviewThreads") or {}).get("nodes") or []
                    ],
                    "commentsTruncated": bool(((node.get("comments") or {}).get("pageInfo") or {}).get("hasPreviousPage")),
                    "reviewsTruncated": bool(((node.get("reviews") or {}).get("pageInfo") or {}).get("hasPreviousPage")),
                    "threadsTruncated": bool(((node.get("reviewThreads") or {}).get("pageInfo") or {}).get("hasNextPage")),
                    "checks": checks,
                }
            )
        if not conn["pageInfo"]["hasNextPage"]:
            break
        cursor = conn["pageInfo"]["endCursor"]
    return out[:max_prs]


def apply_outdated_bot_thread_cleanup(
    analysis: dict[str, Any],
    *,
    apply: bool = False,
) -> list[dict[str, Any]]:
    mutation = """
    mutation($threadId:ID!) {
      resolveReviewThread(input:{threadId:$threadId}) {
        thread { id isResolved }
      }
    }"""
    actions: list[dict[str, Any]] = []
    for item in analysis["bot_thread_deadlocks"]:
        for tid in item["outdated_bot_thread_ids"]:
            actions.append({"pr": item["number"], "thread_id": tid, "applied": apply})
            if apply:
                _gh_graphql(mutation, {"threadId": tid})
    return actions


def apply_stale_draft_lifecycle(
    repo: str,
    analysis: dict[str, Any],
    *,
    apply: bool = False,
    max_actions: int = 30,
) -> list[dict[str, Any]]:
    actions: list[dict[str, Any]] = []
    for d in analysis["draft_lifecycle"]["stale_warn_eligible"][:max_actions]:
        body = (
            f"{STALE_DRAFT_REMINDER_MARKER}\n"
            f"友好提醒 @{d['author']}：本草稿 PR 已连续 **{d['idle_hours']} 小时** 无新提交与回复，且未标注保留声明。\n\n"
            "- 若仍在开发中或需长期保留（如负控/依赖等待），请回复说明或在标题/正文加入 `keep-draft` / `保留草稿`；\n"
            "- 若已可进入审查，请执行 `python scripts/preflight_pr.py --base origin/main` 后转为 `Ready for review`；\n"
            "- 若满 24 小时且距本提醒满 12 小时缓冲期仍无更新，本草稿将被自动关闭以保持队列整洁（分支不会被删除，随时可重开）。"
        )
        actions.append({"action": "warn", "pr": d["number"], "applied": apply})
        if apply:
            subprocess.check_call(
                ["gh", "pr", "comment", str(d["number"]), "-R", repo, "--body", body],
                stdout=subprocess.DEVNULL,
            )

    remaining = max(0, max_actions - len(actions))
    for d in analysis["draft_lifecycle"]["stale_close_eligible"][:remaining]:
        body = (
            f"按仓库草稿生命周期约定，本草稿 PR 未标注保留声明、已连续静默 **{d['idle_hours']} 小时** "
            "且自上次 12 小时预警后已满 12 小时缓冲期仍无新提交或回复，现自动关闭以保持协作队列清晰。"
            "原分支未被删除，随时可在更新后重新打开（Reopen）并转为 Ready。"
        )
        actions.append({"action": "close", "pr": d["number"], "applied": apply})
        if apply:
            subprocess.check_call(
                ["gh", "pr", "close", str(d["number"]), "-R", repo, "--comment", body],
                stdout=subprocess.DEVNULL,
            )
    return actions


_RADAR_ISSUE_SEARCH_QUERY = """
query($q:String!) {
  search(query:$q, type:ISSUE, first:20) {
    nodes {
      ... on Issue {
        number
        title
        body
        authorAssociation
        author { login }
      }
    }
  }
}"""


def upsert_radar_issue(repo: str, markdown: str, *, apply: bool = False) -> dict[str, Any]:
    q = f'repo:{repo} is:issue is:open "{RADAR_TITLE}" in:title'
    data = _gh_graphql(_RADAR_ISSUE_SEARCH_QUERY, {"q": q})
    nodes = [
        n for n in (((data.get("data") or {}).get("search") or {}).get("nodes") or [])
        if isinstance(n, dict) and n.get("number")
    ]
    trusted_logins = {"github-actions", "github-actions[bot]", "lean-cn-law-agent", "lean-cn-law-agent[bot]"}
    trusted_assocs = {"OWNER", "MEMBER"}
    existing = [
        i for i in nodes
        if (RADAR_MARKER in (i.get("body") or "") or i.get("title") == RADAR_TITLE)
        and (
            (i.get("author") or {}).get("login", "") in trusted_logins
            or str(i.get("authorAssociation", "")) in trusted_assocs
        )
    ]
    if existing:
        num = existing[0]["number"]
        if apply:
            subprocess.check_call(
                ["gh", "issue", "edit", str(num), "-R", repo, "--body", markdown],
                stdout=subprocess.DEVNULL,
            )
        return {"action": "update", "issue_number": num, "applied": apply}
    if apply:
        out = subprocess.check_output(
            ["gh", "issue", "create", "-R", repo, "--title", RADAR_TITLE, "--body", markdown],
            text=True,
            encoding="utf-8",
        ).strip()
        return {"action": "create", "url": out, "applied": True}
    return {"action": "create", "applied": False}


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", default=DEFAULT_REPO, help="Target owner/repo")
    parser.add_argument("--max-prs", type=int, default=200, help="Max open PRs to inspect")
    parser.add_argument("--promote-threshold", type=int, default=2, help="Distinct PRs required for PROMOTE_TO_INFRA_PR")
    parser.add_argument("--harvest-rsi", action="store_true", help="Print full Markdown RSI radar to stdout")
    parser.add_argument("--summary-md", type=Path, default=None, help="Write Markdown radar to path")
    parser.add_argument("--json-out", type=Path, default=None, help="Write structured JSON analysis to path")
    parser.add_argument("--update-radar-issue", action="store_true", help="Upsert single rolling [RSI Radar] issue")
    parser.add_argument(
        "--resolve-outdated-bot-threads",
        action="store_true",
        help="Resolve strictly outdated copilot-pull-request-reviewer threads on HEAD-approved double-green PRs",
    )
    parser.add_argument(
        "--enforce-stale-drafts",
        action="store_true",
        help="Warn unreserved drafts idle >=12h and close those idle >=24h (>=12h post-warning)",
    )
    parser.add_argument(
        "--apply",
        action="store_true",
        help="Actually execute GitHub mutations (default is read-only dry-run)",
    )
    args = parser.parse_args(argv)

    open_prs = fetch_open_prs(args.repo, max_prs=args.max_prs)
    suggestions = harvest_micro_rsi_from_prs(open_prs)
    clusters = cluster_suggestions(suggestions, promote_threshold=args.promote_threshold)
    analysis = analyze_collaboration_friction(open_prs)
    markdown = render_radar_markdown(analysis, clusters, repo=args.repo)

    remediation: dict[str, Any] = {}
    if args.resolve_outdated_bot_threads:
        remediation["bot_threads"] = apply_outdated_bot_thread_cleanup(analysis, apply=args.apply)
    if args.enforce_stale_drafts:
        remediation["stale_drafts"] = apply_stale_draft_lifecycle(args.repo, analysis, apply=args.apply)
    if args.update_radar_issue:
        remediation["radar_issue"] = upsert_radar_issue(args.repo, markdown, apply=args.apply)

    if args.summary_md is not None:
        args.summary_md.parent.mkdir(parents=True, exist_ok=True)
        args.summary_md.write_text(markdown, encoding="utf-8", newline="\n")
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        payload = {
            "analysis": analysis,
            "clusters": clusters,
            "remediation": remediation,
        }
        args.json_out.write_text(
            json.dumps(payload, ensure_ascii=False, indent=2) + "\n",
            encoding="utf-8",
            newline="\n",
        )
    if args.harvest_rsi or (args.summary_md is None and args.json_out is None):
        print(markdown)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
