#!/usr/bin/env python3
"""Full-repository Self-Evolution Control Tower and safe collaboration hygiene.

Turns repository-native code, snapshots, PRs, Issues, and Discussions into a living
evolution hub rather than a narrow ops checklist:
1. Preserves a human-and-agent editable strategic evolution agenda block
   (`<!-- evolution-agenda:start --> ... <!-- evolution-agenda:end -->`) inside the
   rolling `[RSI Radar]` control-tower Issue and echoes fresh ideas from its comments.
2. Collects full-repository pulse telemetry across all dimensions:
   - Mission & coverage progress (NormVerify article coverage, defect review funnel,
     registered corpora, Lean module scale across Core / National / NormVerify);
   - Subtraction & structural debt radar (expired/expiring transition windows,
     `SKILL.md` files approaching the 160-line cap, oversized governance scripts);
   - Community ecosystem pulse (Open PRs, Open Issues, Open Discussions, deadlocks,
     multi-round circuit breakers, conflict hotspots, stale unreserved Drafts).
3. Harvests bottom-up evolution signals from BOTH open AND recently merged PRs across
   broad repository-wide domains plus an explicit `新涌现演进信号` section so novel
   ideas are never buried in a catch-all bucket.
4. Provides fail-closed, `--dry-run`-by-default hygiene hooks:
   - Upsert the single rolling `[RSI Radar]` control-tower Issue (`--update-radar-issue`);
   - Resolve strictly `isOutdated=True` `@copilot-pull-request-reviewer` threads on
     HEAD-approved, double-green, zero-blocking-label Ready PRs (`--resolve-outdated-bot-threads`);
   - Warn unreserved Drafts idle `>= 12h` and close only when BOTH idle `>= 24h` AND
     `>= 12h` after that warning (`--enforce-stale-drafts`, preserving branches).
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import dataclasses
import datetime as dt
import json
from pathlib import Path
import re
import subprocess
import sys
from typing import Any, Sequence

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_REPO = "lean-cn-law/lean-cn-law"
RADAR_MARKER = "<!-- rsi-self-diagnosis-radar -->"
RADAR_SEARCH_TAG = "[RSI Radar]"
RADAR_TITLE = "[RSI Radar] 仓库全景自进化总台（战略推进 · 引擎与架构 · 治理与社区）"
AGENDA_START = "<!-- evolution-agenda:start -->"
AGENDA_END = "<!-- evolution-agenda:end -->"
STALE_DRAFT_REMINDER_MARKER = "<!-- stale-draft-reminder -->"

EMERGING_CLUSTER = "新涌现演进信号（待提炼新方向）"

DEFAULT_EVOLUTION_AGENDA = """\
> **开放共建区**：人类维护者与各路 Agent 可直接编辑本区块，增删、合并或重写全仓最重要的演进方向；自动刷新永远保留本区块原文，绝不覆盖。
> 只要你想到任何能让仓库往前迈一大步的新方向（不限于下列五项），欢迎直接在本帖**评论区自由提出**，或直接开 PR 推进。

1. **使命与覆盖跃迁（冲向全国 300 部法 23,249 条全量机器核验）**：不只修零散条文，持续升级 NormVerify 分子口径与批量流水线，把已完成的深度语义建模兑现到覆盖度，同时加速司法解释、行政法规与实务案例校准。
2. **形式化内核与证明范式升级**：从一线审稿返工和法学争点中提炼跨法通用模式，升级 `CnLaw/Kernel/`、语义检查与自动核验工具，让高频证明缺口在底层抽象里彻底消失。
3. **10x 规模化工程底座与持续做减法**：前瞻排查模块规模、CI 速度、热点冲突与脚本/文档臃肿（提前化解下一个类似 2,500 模块 `maxRecDepth` 的扩展悬崖），定期合并删减重叠脚本、工作流与过期过渡白名单。
4. **法学专家零门槛闭环与对外影响力**：打通待法学复核线索的流转效率，让不写代码的法学学者、法官和律师一眼看懂、轻松裁断并自动回流模型，同时持续打磨门户站点与公开成果的可读性。
5. **多 Agent 自治协作与开源社区治理进化**：不只看 PR 死锁，统筹 Open Issues、Open Discussions、看板认领、新人引路、作者-审稿预检对等与 Skill 固件自校准，让整个分布式社区无需盯守也能高质量自发演进。"""

BLOCKING_LABELS: frozenset[str] = frozenset(
    {"needs-legal-review", "needs-decision", "needs-owner-decision", "do-not-merge"}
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
    {
        "**流程改进建议**",
        "### 流程改进建议",
        "**仓库自进化建议**",
        "### 仓库自进化建议",
        "**Micro-RSI**",
        "### Micro-RSI",
    }
)
_FENCE_RE = re.compile(r"^\s*(`{3,}|~{3,})")
_VERDICT_RE = re.compile(r"^\s*\*\*VERDICT:\s*(?:CONVERGED|CHANGES_REQUIRED)\*\*\s*$")
_SIGNATURE_RE = re.compile(r"^\s*(?:—|--|Signed-off-by:)", re.I)
_HTML_COMMENT_RE = re.compile(r"<!--.*?-->", re.S)
_BULLET_PREFIX_RE = re.compile(r"^\s*(?:[-*+]|\d+[.)、])\s+(.*)$")
_NEXT_HEADING_RE = re.compile(r"^\s*(?:#{1,6}\s+|\*\*[^*\n]+\*\*\s*[:：]?\s*$)")

# Broad repository-wide evolution domains (novel ideas outside these land in EMERGING_CLUSTER).
EVOLUTION_DOMAINS: tuple[tuple[str, tuple[str, ...]], ...] = (
    (
        "NormVerify 与法源/整条核验引擎",
        ("normverify", "norm_verify", "版别", "mapped", "material", "projection", "整条", "法源", "引文", "audit_source"),
    ),
    (
        "形式化语义与证明内核",
        ("kernel", "语义", "证明", "定理", "公理", "三态", "factstatus", "分量", "referent", "organization", "变异", "mutation", "单位", "反例", "模型"),
    ),
    (
        "工程规模化、CI 速度与做减法",
        ("maxrecdepth", "性能", "速度", "缓存", "超时", "精简", "去重", "并存", "脚本", "单测", "回归", "相对路径", "verify_all", "ci "),
    ),
    (
        "架构隔离与零冲突分片",
        ("热点", "hotspot", "manifest", "readme", "多目录", "碎片", "合并冲突", "分片", "dedup", "合批", "重复开单", "造轮子"),
    ),
    (
        "作者审稿对等与一次收敛",
        ("preflight", "自查", "对等", "多轮", "三轮", "熔断", "死锁", "copilot", "resolve", "线程", "旧阻塞", "changes_requested", "审合", "重锚", "快照", "行号"),
    ),
    (
        "法学复核、可读性与对外体验",
        ("法学", "复核", "案例", "双语", "映射", "mapping", "可读", "黑话", "链接", "site", "html", "口径", "分母", "官网"),
    ),
    (
        "Agent 固件、文档与 Skill 自进化",
        ("skill", "agents.md", "手册", "playbook", "模板", "清单", "提示词", "指南", "规范"),
    ),
    (
        "路线图、Issue/Discussion 与社区治理",
        ("路线图", "roadmap", "status", "issue", "discussion", "看板", "草稿", "draft", "接力", "静默", "关闭", "积压", "fork", "维护者", "贡献者"),
    ),
)
# Backward-compatible alias.
FRICTION_CLUSTERS = EVOLUTION_DOMAINS


@dataclasses.dataclass(frozen=True)
class HarvestedSuggestion:
    pr_number: int
    author: str
    submitted_at: str
    text: str
    cluster: str
    pr_state: str = "OPEN"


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


def extract_preserved_agenda(existing_body: str | None) -> str:
    """Extract human/agent-curated agenda between markers, falling back to default."""
    if not existing_body:
        return DEFAULT_EVOLUTION_AGENDA
    start_idx = existing_body.find(AGENDA_START)
    end_idx = existing_body.find(AGENDA_END)
    if start_idx == -1 or end_idx == -1 or end_idx <= start_idx:
        return DEFAULT_EVOLUTION_AGENDA
    inner = existing_body[start_idx + len(AGENDA_START):end_idx].strip()
    return inner if inner else DEFAULT_EVOLUTION_AGENDA


def extract_micro_rsi_items(body: str) -> list[str]:
    """Extract clean bullet items under `**流程改进建议**` / `**仓库自进化建议**` / `**Micro-RSI**`.

    Respects fenced code blocks, strips HTML comments, and stops at `VERDICT:` or
    the next section heading so non-evolution review content is never misclassified.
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
    for name, keywords in EVOLUTION_DOMAINS:
        if any(kw in lowered for kw in keywords):
            return name
    return EMERGING_CLUSTER


def harvest_micro_rsi_from_prs(prs: Sequence[dict[str, Any]]) -> list[HarvestedSuggestion]:
    """Extract and deduplicate evolution suggestions from open & merged PR payloads."""
    seen: set[tuple[int, str]] = set()
    harvested: list[HarvestedSuggestion] = []
    for pr in prs:
        num = int(pr["number"])
        pr_state = str(pr.get("state") or "OPEN").upper()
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
                        pr_state=pr_state,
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
                "is_emerging": name == EMERGING_CLUSTER,
                "pr_count": len(pr_nums),
                "suggestion_count": len(items),
                "pr_numbers": pr_nums,
                "promote_to_infra_pr": len(pr_nums) >= promote_threshold,
                "samples": [
                    {
                        "pr": it.pr_number,
                        "author": it.author,
                        "state": it.pr_state,
                        "text": it.text[:200],
                    }
                    for it in items[:6]
                ],
            }
        )
    ranked.sort(key=lambda r: (r["is_emerging"], -r["pr_count"], -r["suggestion_count"], r["cluster"]))
    return ranked


def collect_repo_evolution_pulse(
    repo_root: Path = ROOT,
    *,
    now_utc: dt.datetime | None = None,
) -> dict[str, Any]:
    """Read local repository snapshots and structural-debt metrics for the Control Tower."""
    now = now_utc or dt.datetime.now(dt.timezone.utc)
    today = now.date()
    pulse: dict[str, Any] = {
        "available": False,
        "norm_verify": None,
        "defects": None,
        "corpora_count": None,
        "lean_modules": {},
        "transition_windows": [],
        "subtraction_candidates": {
            "skills_near_cap": [],
            "large_scripts": [],
        },
    }
    if not (repo_root / "AGENTS.md").is_file():
        return pulse
    pulse["available"] = True

    nv_path = repo_root / "reports" / "norm_verify_article_conclusions.json"
    if nv_path.is_file():
        try:
            nv = json.loads(nv_path.read_text(encoding="utf-8"))
            summary = nv.get("summary") or {}
            covered = int(summary.get("covered", 0))
            total = int(summary.get("total", 0))
            pulse["norm_verify"] = {
                "covered": covered,
                "total": total,
                "pct": round(100.0 * covered / total, 2) if total else 0.0,
                "observed_conclusions": int(summary.get("observedConclusions", 0)),
            }
        except (OSError, ValueError, TypeError):
            pass

    ledger_path = repo_root / "results" / "unified_defects_ledger.json"
    if ledger_path.is_file():
        try:
            led = json.loads(ledger_path.read_text(encoding="utf-8"))
            s = led.get("summary") or {}
            pulse["defects"] = {
                "total": int(s.get("total_deduplicated", 0)),
                "confirmed": int(s.get("confirmed_total", 0)),
                "candidate": int(s.get("candidate_to_review_total", 0)),
                "candidate_with_lean": int(s.get("candidate_with_lean_proof", 0)),
            }
        except (OSError, ValueError, TypeError):
            pass

    manifest_path = repo_root / "corpus" / "manifest.json"
    if manifest_path.is_file():
        try:
            m = json.loads(manifest_path.read_text(encoding="utf-8"))
            base_ids = {c["id"] for c in m.get("corpora", []) if isinstance(c, dict) and "id" in c}
            shard_dir = repo_root / "corpus" / "manifest.d"
            if shard_dir.is_dir():
                for sf in shard_dir.glob("*.json"):
                    try:
                        sd = json.loads(sf.read_text(encoding="utf-8"))
                        if isinstance(sd, dict) and "id" in sd and "historical_edition_of" not in sd:
                            base_ids.add(sd["id"])
                    except (OSError, ValueError):
                        pass
            pulse["corpora_count"] = len(base_ids)
        except (OSError, ValueError):
            pass

    for label, sub in (
        ("core", "CnLaw"),
        ("semantics", "CnLaw/Semantics"),
        ("national", "CnLawNational"),
        ("norm_verify", "CnLawNormVerify"),
    ):
        d = repo_root / sub
        if d.is_dir():
            pulse["lean_modules"][label] = sum(1 for _ in d.rglob("*.lean"))

    ver_dir = repo_root / "scripts" / "verification"
    if ver_dir.is_dir():
        for tf in sorted(ver_dir.glob("*_transition.json")):
            try:
                td = json.loads(tf.read_text(encoding="utf-8"))
                exp_raw = str(td.get("expires_on", "")).strip()
                exp_date = dt.date.fromisoformat(exp_raw) if exp_raw else None
                days_left = (exp_date - today).days if exp_date else None
                pulse["transition_windows"].append(
                    {
                        "path": tf.relative_to(repo_root).as_posix(),
                        "expires_on": exp_raw,
                        "days_left": days_left,
                        "expired": days_left is not None and days_left < 0,
                        "pr_count": len(td.get("grandfathered_prs") or []),
                    }
                )
            except (OSError, ValueError, TypeError):
                pass

    skills_dir = repo_root / ".agents" / "skills"
    if skills_dir.is_dir():
        for sk in sorted(skills_dir.glob("*/SKILL.md")):
            try:
                n_lines = len(sk.read_text(encoding="utf-8").splitlines())
                if n_lines >= 135:
                    pulse["subtraction_candidates"]["skills_near_cap"].append(
                        {"path": sk.relative_to(repo_root).as_posix(), "lines": n_lines}
                    )
            except OSError:
                pass

    scripts_dir = repo_root / "scripts"
    if scripts_dir.is_dir():
        large: list[dict[str, Any]] = []
        for py in sorted(scripts_dir.rglob("*.py")):
            rel = py.relative_to(repo_root).as_posix()
            if "/tests/" in rel:
                continue
            try:
                n_lines = len(py.read_text(encoding="utf-8", errors="replace").splitlines())
                if n_lines >= 1200:
                    large.append({"path": rel, "lines": n_lines})
            except OSError:
                pass
        large.sort(key=lambda x: -x["lines"])
        pulse["subtraction_candidates"]["large_scripts"] = large[:8]

    return pulse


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
    """Compute self-contained queue and friction telemetry across all open PRs."""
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
                draft_buckets["relay_eligible"].append(entry)
            continue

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


def analyze_community_ecosystem(
    ecosystem: dict[str, Any] | None,
    *,
    now_utc: dt.datetime | None = None,
    stale_issue_days: float = 3.0,
) -> dict[str, Any]:
    """Summarize Open Issues, Open Discussions, and Radar comment proposals."""
    now = now_utc or dt.datetime.now(dt.timezone.utc)
    if not ecosystem:
        return {
            "open_issues_total": 0,
            "unresponded_issues": [],
            "active_issues": [],
            "open_discussions_total": 0,
            "unanswered_discussions": [],
            "active_discussions": [],
            "radar_proposals": [],
            "merged_prs_scanned": 0,
        }

    issues = [
        i for i in (ecosystem.get("issues") or [])
        if RADAR_MARKER not in str(i.get("body", "")) and RADAR_SEARCH_TAG not in str(i.get("title", ""))
    ]
    unresponded: list[dict[str, Any]] = []
    active_issues: list[dict[str, Any]] = []
    for iss in issues:
        created = _parse_iso_utc(iss.get("createdAt"))
        age_days = round((now - created).total_seconds() / 86400.0, 1) if created else 0.0
        c_count = int(iss.get("commentCount", 0))
        entry = {
            "number": int(iss["number"]),
            "title": str(iss.get("title", ""))[:80],
            "author": str(iss.get("author", "")),
            "age_days": age_days,
            "comment_count": c_count,
            "labels": list(iss.get("labels") or []),
        }
        if c_count == 0 and age_days >= stale_issue_days:
            unresponded.append(entry)
        active_issues.append(entry)
    unresponded.sort(key=lambda x: -x["age_days"])
    active_issues.sort(key=lambda x: (-x["comment_count"], -x["number"]))

    discussions = [d for d in (ecosystem.get("discussions") or []) if not d.get("closed")]
    unanswered_disc: list[dict[str, Any]] = []
    active_disc: list[dict[str, Any]] = []
    for disc in discussions:
        entry = {
            "number": int(disc["number"]),
            "title": str(disc.get("title", ""))[:80],
            "author": str(disc.get("author", "")),
            "category": str(disc.get("category", "")),
            "comment_count": int(disc.get("commentCount", 0)),
            "answered": bool(disc.get("isAnswered")),
        }
        if not entry["answered"] and entry["comment_count"] == 0:
            unanswered_disc.append(entry)
        active_disc.append(entry)
    active_disc.sort(key=lambda x: (-x["comment_count"], -x["number"]))

    proposals: list[dict[str, Any]] = []
    for cm in ecosystem.get("radar_comments") or []:
        author = str(cm.get("author", ""))
        body = str(cm.get("body", "")).strip()
        if not body or author.endswith("[bot]") or author in {"github-actions", "lean-cn-law-agent"}:
            continue
        first_line = next((ln.strip() for ln in body.splitlines() if ln.strip()), "")
        proposals.append(
            {
                "author": author,
                "created_at": str(cm.get("createdAt", ""))[:10],
                "summary": first_line[:180],
            }
        )

    return {
        "open_issues_total": int(ecosystem.get("issues_total", len(issues))),
        "unresponded_issues": unresponded,
        "active_issues": active_issues[:8],
        "open_discussions_total": int(ecosystem.get("discussions_total", len(discussions))),
        "unanswered_discussions": unanswered_disc,
        "active_discussions": active_disc[:6],
        "radar_proposals": proposals[-6:],
        "merged_prs_scanned": int(ecosystem.get("merged_prs_scanned", 0)),
    }


def render_radar_markdown(
    analysis: dict[str, Any],
    clusters: Sequence[dict[str, Any]],
    *,
    repo: str = DEFAULT_REPO,
    agenda_markdown: str | None = None,
    repo_pulse: dict[str, Any] | None = None,
    community: dict[str, Any] | None = None,
) -> str:
    """Render the living, full-repository Self-Evolution Control Tower Markdown."""
    agenda = (agenda_markdown or DEFAULT_EVOLUTION_AGENDA).strip()
    pulse = repo_pulse or {}
    comm = community or {}

    lines = [
        RADAR_MARKER,
        f"## 仓库全景自进化总台（更新于 `{analysis['generated_at'][:16]}Z`）",
        "",
        f"> 本总台统筹 `{repo}` **整个仓库的自进化**——不只盯 PR 死锁或流程摩擦，而是贯通**使命推进、形式化内核、工程规模与减法、法学闭环与社区治理**。"
        "顶部演进方向由维护者与 Agent 共同演化（自动刷新绝不覆盖）；下方数据与一线信号每 6 小时自动刷新，帮助大家从实战中提炼真正高杠杆的进化方向。",
        "",
        "### 一、当前重点自进化方向（开放共建 · 自动刷新保留）",
        "",
        AGENDA_START,
        agenda,
        AGENDA_END,
        "",
        "### 二、全仓全景脉搏（使命 · 规模 · 减法 · 社区）",
        "",
        "| 演进维度 | 当前实时状态 | 下一步演进关注点 |",
        "|---|---|---|",
    ]

    if pulse.get("available"):
        nv = pulse.get("norm_verify")
        if nv:
            lines.append(
                f"| **使命 · 逐条机器核验（NormVerify）** | **{nv['covered']:,} / {nv['total']:,}** 条（{nv['pct']}%，{nv['observed_conclusions']:,} 条实测结论） | 升级分子口径与批量对齐流水线，兑现已建深度语义 |"
            )
        df = pulse.get("defects")
        if df:
            lines.append(
                f"| **法学 · 缺陷与争议复核漏斗** | 去重 **{df['total']}** 项：已确认 **{df['confirmed']}** · 待法学复核 **{df['candidate']}**（含 Lean 证明 {df['candidate_with_lean']}） | 降低法学专家零代码复核门槛，加速待核队列转化 |"
            )
        mods = pulse.get("lean_modules") or {}
        if mods:
            corp = pulse.get("corpora_count")
            corp_txt = f"，官方语料 {corp} 部" if corp is not None else ""
            lines.append(
                f"| **规模 · 形式化资产与扩展边界** | 核心 **{mods.get('core', 0):,}**（深度语义 {mods.get('semantics', 0)}）/ 全国法 **{mods.get('national', 0):,}** / 验证层 **{mods.get('norm_verify', 0)}** 模块{corp_txt} | 盯紧 CI 速度与 10x 扩展悬崖，防大数组/全量扫描瓶颈 |"
            )
        tw = pulse.get("transition_windows") or []
        expired_tw = [x for x in tw if x["expired"]]
        soon_tw = [x for x in tw if not x["expired"] and x["days_left"] is not None and x["days_left"] <= 7]
        sub = pulse.get("subtraction_candidates") or {}
        large_scripts = sub.get("large_scripts") or []
        skills_cap = sub.get("skills_near_cap") or []
        debt_parts = []
        if expired_tw:
            debt_parts.append(f"**{len(expired_tw)} 份过渡白名单已到期**")
        if soon_tw:
            debt_parts.append(f"{len(soon_tw)} 份 7 天内到期")
        if skills_cap:
            debt_parts.append(f"{len(skills_cap)} 份 Skill 逼近 160 行上限")
        if large_scripts:
            debt_parts.append(f"{len(large_scripts)} 个脚本超 1,200 行")
        debt_summary = " · ".join(debt_parts) if debt_parts else "暂无紧急清退项"
        lines.append(
            f"| **减法 · 过期规则与臃肿雷达** | {debt_summary} | 加新规前先清理过期白名单、合并重叠脚本与冗长文档 |"
        )

    lines.append(
        f"| **协作 · 开放 PR 队列** | 共 **{analysis['open_total']}**（Ready {analysis['open_ready']} / Draft {analysis['open_drafts']}）；Bot 死锁 **{len(analysis['bot_thread_deadlocks'])}** · 旧 CR 死锁 **{len(analysis['stale_cr_deadlocks'])}** · 三轮熔断 **{sum(1 for x in analysis['multi_round_prs'] if x['circuit_breaker'])}** | 优先解套与一次收敛，减少多轮拉扯 |"
    )
    if comm:
        lines.append(
            f"| **社区 · Issues 与 Discussions** | Open Issues **{comm['open_issues_total']}**（>=3d 零回复 **{len(comm['unresponded_issues'])}**）· Discussions **{comm['open_discussions_total']}**（未答 **{len(comm['unanswered_discussions'])}**） | 不让战略提案与社区提问沉底，成熟共识直接转 PR |"
        )
    lines.append(
        f"| **草稿 · 自动化生命周期** | 待接力/缓冲期 **{len(analysis['draft_lifecycle']['relay_eligible'])}** · 待预警(>=12h) **{len(analysis['draft_lifecycle']['stale_warn_eligible'])}** · 待关闭(>=24h) **{len(analysis['draft_lifecycle']['stale_close_eligible'])}** | 6h 接力 · 12h 预警 · 24h 自动归档（留 12h 缓冲、不删分支） |"
    )

    merged_note = f"（已扫描开放 PR + 最近 {comm['merged_prs_scanned']} 条已合入 PR）" if comm.get("merged_prs_scanned") else ""
    lines.extend(["", f"### 三、从一线实战提炼的自进化信号{merged_note}", ""])
    if not clusters:
        lines.append("- 当前窗口内暂无新的一线演进建议。欢迎在审查评论写入 `**流程改进建议**` / `**仓库自进化建议**`，或直接在本帖评论区发起新方向。")
    else:
        domain_clusters = [c for c in clusters if not c.get("is_emerging")]
        emerging_clusters = [c for c in clusters if c.get("is_emerging")]

        if domain_clusters:
            lines.append("| 演进领域 | 独立 PR 数 | 信号条数 | 建议动作 | 代表 PR |")
            lines.append("|---|---:|---:|---|---|")
            for c in domain_clusters:
                flag = "**PROMOTE_TO_INFRA_PR**（建议提炼专项进化 PR）" if c["promote_to_infra_pr"] else "持续观察"
                prs_fmt = ", ".join(f"#{n}" for n in c["pr_numbers"][:6])
                lines.append(f"| {c['cluster']} | {c['pr_count']} | {c['suggestion_count']} | {flag} | {prs_fmt} |")
            promoted = [c for c in domain_clusters if c["promote_to_infra_pr"]]
            if promoted:
                lines.append("")
                lines.append("#### 高频一线信号样例（不只修单点，请追问能否从根上升级架构或内核）")
                for c in promoted[:6]:
                    lines.append(f"- **{c['cluster']}**（{c['pr_count']} 个 PR）")
                    for s in c["samples"][:3]:
                        st_tag = "已合" if s.get("state") == "MERGED" else "在途"
                        lines.append(f"  - #{s['pr']}（{st_tag} · @{s['author']}）：{s['text']}")

        if emerging_clusters:
            ec = emerging_clusters[0]
            lines.extend(["", f"#### {EMERGING_CLUSTER}（{ec['pr_count']} 个 PR · 尚未归入预设分类，可能孕育新方向）"])
            for s in ec["samples"][:6]:
                st_tag = "已合" if s.get("state") == "MERGED" else "在途"
                lines.append(f"- #{s['pr']}（{st_tag} · @{s['author']}）：{s['text']}")

    if comm and (comm.get("radar_proposals") or comm.get("unresponded_issues") or comm.get("active_issues") or comm.get("active_discussions")):
        lines.extend(["", "### 四、社区呼声与本帖开放提案池", ""])
        if comm.get("radar_proposals"):
            lines.append("#### 本帖评论区最新演进想法")
            for p in comm["radar_proposals"]:
                lines.append(f"- @{p['author']}（{p['created_at']}）：{p['summary']}")
            lines.append("")
        if comm.get("unresponded_issues"):
            lines.append(f"#### 超过 3 天零回复的开放 Issue（共 {len(comm['unresponded_issues'])} 条）")
            for iss in comm["unresponded_issues"][:8]:
                lines.append(f"- #{iss['number']}（@{iss['author']}，静默 {iss['age_days']} 天）：{iss['title']}")
            lines.append("")
        if comm.get("active_issues"):
            lines.append("#### 当前最活跃的开放议题（优先收拢共识与推进路线图）")
            for iss in comm["active_issues"][:6]:
                lbl = f" `{'` `'.join(iss['labels'][:3])}`" if iss["labels"] else ""
                lines.append(f"- #{iss['number']}（{iss['comment_count']} 条讨论{lbl}）：{iss['title']}")
            lines.append("")
        if comm.get("active_discussions"):
            lines.append("#### 开放 Discussions 关键脉动")
            for disc in comm["active_discussions"][:6]:
                cat = f"[{disc['category']}] " if disc["category"] else ""
                lines.append(f"- Discussion #{disc['number']}（{disc['comment_count']} 条回复）：{cat}{disc['title']}")

    # Section 5: Compact collapsible tactical & debt drill-downs so top screens stay strategic.
    details_blocks: list[str] = []

    if pulse.get("available"):
        tw_lines: list[str] = []
        for x in pulse.get("transition_windows") or []:
            status = f"**已过期 {-x['days_left']} 天，建议立刻清退**" if x["expired"] else f"剩余 {x['days_left']} 天（到期 {x['expires_on']}）"
            tw_lines.append(f"- `{x['path']}`：{status}（名录 {x['pr_count']} 条 PR）")
        for x in (pulse.get("subtraction_candidates") or {}).get("skills_near_cap") or []:
            tw_lines.append(f"- `{x['path']}`：{x['lines']} / 160 行（逼近上限，注意精简）")
        for x in (pulse.get("subtraction_candidates") or {}).get("large_scripts") or []:
            tw_lines.append(f"- `{x['path']}`：{x['lines']:,} 行（超大脚本，评估是否可拆分或做减法）")
        if tw_lines:
            details_blocks.append("\n".join(["#### 过期白名单与减法重构候选", "", *tw_lines]))

    if analysis["conflict_hotspots"]:
        hs_lines = [
            f"- `{h['path']}`：{h['conflict_prs']} 个冲突 PR（{', '.join(f'#{n}' for n in h['pr_numbers'][:6])}）"
            for h in analysis["conflict_hotspots"][:8]
        ]
        details_blocks.append("\n".join(["#### 合并冲突热点文件预警（>=2 个冲突 PR）", "", *hs_lines]))

    if analysis["bot_thread_deadlocks"]:
        bt_lines = [
            f"- #{b['number']}（@{b['author']}，HEAD 已由 {', '.join('@'+a for a in b['approvers'])} 批准）："
            f"{b['unresolved_count']} 条未解 bot 线程（过期可自动关闭 {len(b['outdated_bot_thread_ids'])} 条）"
            for b in analysis["bot_thread_deadlocks"][:15]
        ]
        details_blocks.append("\n".join(["#### Bot 线程死锁 PR", "", *bt_lines]))

    if analysis["stale_cr_deadlocks"]:
        sc_lines = []
        for s in analysis["stale_cr_deadlocks"][:15]:
            old_desc = ", ".join(f"@{c['reviewer']}@{c['old_sha']}" for c in s["stale_crs"])
            approvers_fmt = ", ".join("@" + a for a in s["approvers"])
            sc_lines.append(
                f"- #{s['number']}（@{s['author']}，HEAD `{s['head'][:10]}` 已由 {approvers_fmt} 批准）：仅余旧提交阻塞 {old_desc}"
            )
        details_blocks.append("\n".join(["#### 旧提交 CR 死锁 PR", "", *sc_lines]))

    if analysis["multi_round_prs"]:
        mr_lines = [
            f"- #{m['number']}（@{m['author']}，{m['cr_rounds']} 轮 CR{' [触发三轮熔断]' if m['circuit_breaker'] else ''}）：{m['title']}"
            for m in analysis["multi_round_prs"][:15]
        ]
        details_blocks.append("\n".join(["#### 多轮返工与三轮熔断清单", "", *mr_lines]))

    warn_drafts = analysis["draft_lifecycle"]["stale_warn_eligible"]
    close_drafts = analysis["draft_lifecycle"]["stale_close_eligible"]
    relay_drafts = analysis["draft_lifecycle"]["relay_eligible"]
    if warn_drafts or close_drafts or relay_drafts:
        dr_lines: list[str] = []
        for d in sorted(close_drafts, key=lambda x: -x["idle_hours"])[:25]:
            dr_lines.append(f"- [待关闭 >=24h] #{d['number']}（@{d['author']}，静默 {d['idle_hours']} 小时）：{d['title']}")
        for d in sorted(warn_drafts, key=lambda x: -x["idle_hours"])[:25]:
            dr_lines.append(f"- [待预警 >=12h] #{d['number']}（@{d['author']}，静默 {d['idle_hours']} 小时）：{d['title']}")
        for d in sorted(relay_drafts, key=lambda x: -x["idle_hours"])[:20]:
            dr_lines.append(f"- [待接力/缓冲期 >=6h] #{d['number']}（@{d['author']}，静默 {d['idle_hours']} 小时）：{d['title']}")
        details_blocks.append("\n".join(["#### 未声明保留的静默草稿队列", "", *dr_lines]))

    if details_blocks:
        lines.extend(
            [
                "",
                "### 五、待清理技术债与队列明细",
                "",
                "<details>",
                "<summary>展开查看过期白名单、超大脚本减法候选、热点冲突、死锁、三轮熔断与静默草稿明细</summary>",
                "",
                "\n\n".join(details_blocks),
                "",
                "</details>",
            ]
        )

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
                    "state": "OPEN",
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


_ECOSYSTEM_QUERY = """
query($owner:String!, $name:String!, $mergedCount:Int!) {
  repository(owner:$owner, name:$name) {
    mergedPRs: pullRequests(states:MERGED, first:$mergedCount, orderBy:{field:UPDATED_AT, direction:DESC}) {
      nodes {
        number title
        reviews(last:10) { nodes { author { login } submittedAt body } }
        comments(last:10) { nodes { author { login } createdAt body } }
      }
    }
    issues(states:OPEN, first:40, orderBy:{field:UPDATED_AT, direction:DESC}) {
      totalCount
      nodes {
        number title body createdAt updatedAt
        author { login }
        labels(first:10) { nodes { name } }
        comments { totalCount }
      }
    }
    discussions(first:20, orderBy:{field:UPDATED_AT, direction:DESC}) {
      totalCount
      nodes {
        number title closed isAnswered createdAt updatedAt
        author { login }
        category { name }
        comments { totalCount }
      }
    }
  }
}"""


def fetch_community_ecosystem(
    repo: str,
    *,
    merged_pr_limit: int = 25,
) -> tuple[list[dict[str, Any]], dict[str, Any]]:
    """Fetch recent merged PRs (for signal harvesting), Open Issues, and Open Discussions."""
    owner, name = repo.split("/", 1)
    data = _gh_graphql(_ECOSYSTEM_QUERY, {"owner": owner, "name": name, "mergedCount": merged_pr_limit})
    repo_node = (data.get("data") or {}).get("repository") or {}

    merged_prs: list[dict[str, Any]] = []
    for node in ((repo_node.get("mergedPRs") or {}).get("nodes") or []):
        merged_prs.append(
            {
                "number": node["number"],
                "state": "MERGED",
                "title": node.get("title") or "",
                "reviews": [
                    {
                        "author": (r.get("author") or {}).get("login") or "",
                        "submittedAt": r.get("submittedAt") or "",
                        "body": r.get("body") or "",
                    }
                    for r in (node.get("reviews") or {}).get("nodes") or []
                ],
                "comments": [
                    {
                        "author": (c.get("author") or {}).get("login") or "",
                        "createdAt": c.get("createdAt") or "",
                        "body": c.get("body") or "",
                    }
                    for c in (node.get("comments") or {}).get("nodes") or []
                ],
            }
        )

    issues_conn = repo_node.get("issues") or {}
    issues = [
        {
            "number": n["number"],
            "title": n.get("title") or "",
            "body": n.get("body") or "",
            "createdAt": n.get("createdAt") or "",
            "updatedAt": n.get("updatedAt") or "",
            "author": (n.get("author") or {}).get("login") or "",
            "labels": [l["name"] for l in (n.get("labels") or {}).get("nodes") or []],
            "commentCount": int(((n.get("comments") or {}).get("totalCount")) or 0),
        }
        for n in (issues_conn.get("nodes") or [])
    ]

    disc_conn = repo_node.get("discussions") or {}
    discussions = [
        {
            "number": n["number"],
            "title": n.get("title") or "",
            "closed": bool(n.get("closed")),
            "isAnswered": bool(n.get("isAnswered")),
            "createdAt": n.get("createdAt") or "",
            "updatedAt": n.get("updatedAt") or "",
            "author": (n.get("author") or {}).get("login") or "",
            "category": ((n.get("category") or {}).get("name")) or "",
            "commentCount": int(((n.get("comments") or {}).get("totalCount")) or 0),
        }
        for n in (disc_conn.get("nodes") or [])
    ]

    return merged_prs, {
        "issues_total": int(issues_conn.get("totalCount") or len(issues)),
        "issues": issues,
        "discussions_total": int(disc_conn.get("totalCount") or len(discussions)),
        "discussions": discussions,
        "merged_prs_scanned": len(merged_prs),
        "radar_comments": [],
    }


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
        comments(last:12) {
          nodes {
            author { login }
            createdAt
            body
          }
        }
      }
    }
  }
}"""


def find_trusted_radar_issue(repo: str) -> dict[str, Any] | None:
    """Locate the single trusted rolling `[RSI Radar]` control-tower Issue."""
    q = f'repo:{repo} is:issue is:open "{RADAR_SEARCH_TAG}" in:title'
    data = _gh_graphql(_RADAR_ISSUE_SEARCH_QUERY, {"q": q})
    nodes = [
        n for n in (((data.get("data") or {}).get("search") or {}).get("nodes") or [])
        if isinstance(n, dict) and n.get("number")
    ]
    trusted_logins = {"github-actions", "github-actions[bot]", "lean-cn-law-agent", "lean-cn-law-agent[bot]"}
    trusted_assocs = {"OWNER", "MEMBER"}
    existing = [
        i for i in nodes
        if (RADAR_MARKER in (i.get("body") or "") or RADAR_SEARCH_TAG in (i.get("title") or ""))
        and (
            (i.get("author") or {}).get("login", "") in trusted_logins
            or str(i.get("authorAssociation", "")) in trusted_assocs
        )
    ]
    return existing[0] if existing else None


def upsert_radar_issue(
    repo: str,
    markdown: str,
    *,
    apply: bool = False,
    existing_issue: dict[str, Any] | None = None,
) -> dict[str, Any]:
    target = existing_issue if existing_issue is not None else find_trusted_radar_issue(repo)
    if target:
        num = target["number"]
        if apply:
            subprocess.check_call(
                ["gh", "issue", "edit", str(num), "-R", repo, "--title", RADAR_TITLE, "--body", markdown],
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
    parser.add_argument("--repo-root", type=Path, default=ROOT, help="Local repository root for snapshot pulse")
    parser.add_argument("--max-prs", type=int, default=200, help="Max open PRs to inspect")
    parser.add_argument("--merged-pr-limit", type=int, default=25, help="Recent merged PRs to harvest evolution signals from")
    parser.add_argument("--promote-threshold", type=int, default=2, help="Distinct PRs required for PROMOTE_TO_INFRA_PR")
    parser.add_argument("--harvest-rsi", action="store_true", help="Print full Markdown evolution control tower to stdout")
    parser.add_argument("--summary-md", type=Path, default=None, help="Write Markdown control tower to path")
    parser.add_argument("--json-out", type=Path, default=None, help="Write structured JSON analysis to path")
    parser.add_argument("--update-radar-issue", action="store_true", help="Upsert single rolling [RSI Radar] control-tower issue")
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
    merged_prs, ecosystem_raw = fetch_community_ecosystem(args.repo, merged_pr_limit=args.merged_pr_limit)
    existing_radar = find_trusted_radar_issue(args.repo)
    if existing_radar:
        ecosystem_raw["radar_comments"] = [
            {
                "author": (c.get("author") or {}).get("login") or "",
                "createdAt": c.get("createdAt") or "",
                "body": c.get("body") or "",
            }
            for c in ((existing_radar.get("comments") or {}).get("nodes") or [])
        ]

    preserved_agenda = extract_preserved_agenda(existing_radar.get("body") if existing_radar else None)
    suggestions = harvest_micro_rsi_from_prs([*open_prs, *merged_prs])
    clusters = cluster_suggestions(suggestions, promote_threshold=args.promote_threshold)
    analysis = analyze_collaboration_friction(open_prs)
    repo_pulse = collect_repo_evolution_pulse(args.repo_root)
    community = analyze_community_ecosystem(ecosystem_raw)
    markdown = render_radar_markdown(
        analysis,
        clusters,
        repo=args.repo,
        agenda_markdown=preserved_agenda,
        repo_pulse=repo_pulse,
        community=community,
    )

    remediation: dict[str, Any] = {}
    if args.resolve_outdated_bot_threads:
        remediation["bot_threads"] = apply_outdated_bot_thread_cleanup(analysis, apply=args.apply)
    if args.enforce_stale_drafts:
        remediation["stale_drafts"] = apply_stale_draft_lifecycle(args.repo, analysis, apply=args.apply)
    if args.update_radar_issue:
        remediation["radar_issue"] = upsert_radar_issue(
            args.repo, markdown, apply=args.apply, existing_issue=existing_radar
        )

    if args.summary_md is not None:
        args.summary_md.parent.mkdir(parents=True, exist_ok=True)
        args.summary_md.write_text(markdown, encoding="utf-8", newline="\n")
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        payload = {
            "analysis": analysis,
            "repo_pulse": repo_pulse,
            "community": community,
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
