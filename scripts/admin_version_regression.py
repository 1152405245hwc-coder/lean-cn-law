#!/usr/bin/env python3
"""M3.4: compare adjacent locked administrative regulation texts and replay atomic bounds."""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass
from datetime import date
from hashlib import sha256
import json
import operator
from pathlib import Path
import re
import subprocess

from china_law_mirror import ARTICLE_FILE_RE, PINNED_COMMIT
from legal_numeric_parse import CN_INT_N, parse_cn_number
from legislative_predictive_power import prefetch_blobs
from national_z3_sweep import require_z3

ROOT = Path(__file__).resolve().parents[1]
LOCK = ROOT / "corpus/catalog/admin_regulations_lock.json"
RESULTS = ROOT / "results/admin_regs/version_regression.json"
LEAN = ROOT / "CnLaw/Generated/AdminVersionRegression.lean"
REPORT = ROOT / "reports/admin_version_regression.md"

# Match a single explicit comparison. Do not infer a deadline from a calendar date,
# or an amount from the tail of a decimal or grouped numeral.
PREFIX = {"不少于": "ge", "不低于": "ge", "不超过": "le", "不得超过": "le",
          "超过": "gt", "低于": "lt", "不足": "lt", "不满": "lt", "未满": "lt"}
SUFFIX = {"以上": "ge", "以下": "le", "内": "le"}
OPS = {"ge": operator.ge, "gt": operator.gt, "le": operator.le, "lt": operator.lt}
TOKEN = re.compile(
    rf"(?P<prefix>{'|'.join(PREFIX)})?(?P<number>{CN_INT_N})"
    rf"(?P<unit>元|个工作日|工作日|个月|小时|日|天|年|岁|人|%|％)(?P<suffix>{'|'.join(SUFFIX)})?"
)
UNSAFE_LEFT = re.compile(r"(?:[.点负\-第未不]|不得|[0-9０-９][,，]|[０-９]|分之|[0-9一二三四五六七八九十]月)$")


@dataclass(frozen=True)
class Atom:
    start: int
    end: int
    op: str
    unit: str
    value: int


def atoms(text: str) -> list[Atom]:
    found = []
    for m in TOKEN.finditer(text):
        prefix, suffix, unit = m["prefix"], m["suffix"], m["unit"]
        if bool(prefix) == bool(suffix) or UNSAFE_LEFT.search(text[:m.start()]):
            continue
        if suffix == "内" and unit not in ("个工作日", "工作日", "日", "天", "年", "个月", "小时"):
            continue
        n = parse_cn_number(m["number"])
        if n is None or n.denominator != 1:
            continue
        op = PREFIX[prefix] if prefix else SUFFIX[suffix]
        value = int(n) * (100 if unit == "元" else 1)
        found.append(Atom(m.start("number"), m.end("number"), op,
                          "分" if unit == "元" else unit, value))
    return found


def signature(text: str, parts: list[Atom]) -> tuple[str, ...]:
    """Remove only numeric digits/scales. Preserve operators, units and every other character."""
    result, pos = [], 0
    for part in parts:
        result.append(text[pos:part.start])
        pos = part.end
    return (*result, text[pos:])


def reversed_ranges(text: str, parts: list[Atom]) -> list[tuple[int, int]]:
    """Only immediately adjacent inclusive endpoints with the same literal unit."""
    result = []
    for lo, hi in zip(parts, parts[1:]):
        if (lo.op, hi.op) != ("ge", "le") or lo.unit != hi.unit:
            continue
        between = text[lo.end:hi.start]
        if not re.fullmatch(r"(?:元|个工作日|工作日|个月|小时|日|天|年|岁|人|%|％)以上[、，]?", between):
            continue
        if lo.value > hi.value:
            z3 = require_z3()
            x = z3.Real("rate_or_amount")
            solver = z3.Solver()
            solver.add(lo.value <= x, x <= hi.value)
            if solver.check() != z3.unsat:
                raise ValueError("unverified reversed range")
            result.append((lo.value, hi.value))
    return result


def index(files: dict[str, str]) -> dict:
    groups = defaultdict(list)
    for file, body in sorted(files.items()):
        for m in re.finditer(r"[^。；\r\n]+", body):
            phrase = m[0]
            if phrase.startswith("#"):
                continue
            parts = atoms(phrase)
            if parts:
                groups[signature(phrase, parts)].append(
                    ({"file": file, "offset": m.start(), "text": phrase}, parts))
    return groups


def solve(op: str, old: int, new: int) -> dict | None:
    """Optimize over the unbounded nonnegative integer domain. Never treat unknown as unsat."""
    z3 = require_z3()
    x = z3.Int("x")
    compare = OPS[op]
    solver = z3.Optimize()
    solver.add(x >= 0, compare(x, old) != compare(x, new))
    solver.minimize(x)
    status = solver.check()
    if status == z3.unsat and old == new:
        return None
    if status != z3.sat or old == new:
        raise ValueError(f"unexpected Z3 result: {status} for {op} {old} {new}")
    first = solver.model()[x].as_long()
    stop = max(old, new) + int(op in ("gt", "le"))
    if first != min(old, new) + int(op in ("gt", "le")):
        raise ValueError("nonminimal witness")
    return {"first": first, "stop": stop, "old_result": compare(first, old),
            "new_result": compare(first, new)}


def compare_groups(old: dict, new: dict, stats: Counter) -> list[dict]:
    changes = []
    for key in sorted(old.keys() | new.keys()):
        a, b = old.get(key, []), new.get(key, [])
        if not a or not b:
            stats["unmatched_keys"] += 1
            continue
        if len(a) != 1 or len(b) != 1:
            stats["ambiguous_keys"] += 1
            continue
        (left, before), (right, after) = a[0], b[0]
        if left["text"] == right["text"]:
            stats["unchanged_keys"] += 1
            continue
        stats["aligned_rewrites"] += 1
        for i, (p, q) in enumerate(zip(before, after, strict=True)):
            if (p.op, p.unit) != (q.op, q.unit):
                raise ValueError("operator or unit mismatch")
            if left["text"][p.start:p.end] == right["text"][q.start:q.end]:
                continue
            band = solve(p.op, p.value, q.value)
            if band is None:
                stats["equivalent_spellings"] += 1
                continue
            changes.append({"old": left, "new": right, "atom": i, "op": p.op,
                            "unit": p.unit, "before": p.value, "after": q.value, **band})
    return changes


def timelines(lock: dict) -> dict:
    if lock["mirror"]["commit"] != PINNED_COMMIT:
        raise ValueError("wrong mirror snapshot")
    result, seen = {}, set()
    for item in lock["instruments"]:
        path = item["path"]
        if path in result or not path.startswith("行政法规/"):
            raise ValueError(f"invalid or duplicate path {path}")
        versions = []
        for i, v in enumerate(item["versions"]):
            if v["kind"] == "repeal":
                if i != len(item["versions"]) - 1:
                    raise ValueError(f"nonterminal repeal in {path}")
                continue
            oid = v["commit"]
            if oid in seen or not re.fullmatch("[0-9a-f]{40}", oid):
                raise ValueError(f"invalid or duplicate version {oid}")
            seen.add(oid)
            when = date.fromisoformat(v["in_force"])
            if versions and when <= date.fromisoformat(versions[-1]["in_force"]):
                raise ValueError(f"unordered versions in {path}")
            versions.append({"commit": oid, "in_force": v["in_force"]})
        if not versions or len(item["versions"]) != item["version_count"]:
            raise ValueError(f"missing versions in {path}")
        result[path] = versions
    if len(result) != lock["counts"]["mirror_directories"] or len(seen) != lock["counts"]["archived_text_versions"]:
        raise ValueError("incomplete lock")
    return result


def load_history(mirror: Path, series: dict) -> dict:
    """Use exact Git trees, never the working tree or the current branch tip."""
    files = {}
    for path, versions in series.items():
        for v in versions:
            oid = v["commit"]
            tree = subprocess.check_output(
                ["git", "-C", str(mirror), "ls-tree", "-r", "-z", f"{oid}:{path}"])
            selected = {}
            for entry in tree.decode("utf-8").split("\0")[:-1]:
                header, name = entry.split("\t", 1)
                if ARTICLE_FILE_RE.fullmatch(name) or name == "全文.md":
                    if not header.startswith("100644 blob "):
                        raise ValueError(f"unexpected file type {oid}:{name}")
                    selected[name] = header.split()[-1]
                elif name not in ("README.md", "序言.md", "目录.md") and not re.fullmatch(r"附件\d*\.md", name):
                    raise ValueError(f"unclassified file {oid}:{name}")
            if not selected:
                raise ValueError(f"empty version {oid}:{path}")
            files[oid] = selected
    blobs = prefetch_blobs(mirror, [h for t in files.values() for h in t.values()])
    if any(not b.partition("\n")[2].strip() for b in blobs.values()):
        raise ValueError("missing article body")
    return {oid: {f: blobs[h] for f, h in t.items()} for oid, t in files.items()}


def scan(series: dict, history: dict) -> dict:
    stats = Counter()
    changes, pairs, reversed_bounds = [], [], []
    for path, versions in series.items():
        prev = None
        for v in versions:
            files = history[v["commit"]]
            stats["body_files"] += len(files)
            current = index(files)
            for group in current.values():
                for source, parts in group:
                    for low, high in reversed_ranges(source["text"], parts):
                        reversed_bounds.append({"path": path, "commit": v["commit"], "source": source,
                                                "low": low, "high": high})
            if prev is not None:
                old, previous = prev
                rows = compare_groups(previous, current, stats)
                pairs.append({"path": path, "old": old["commit"], "new": v["commit"],
                              "changes": len(rows)})
                for row in rows:
                    changes.append({"pair": len(pairs) - 1, **row})
            prev = v, current
    return {"snapshot": PINNED_COMMIT, "lock_sha256": sha256(LOCK.read_bytes()).hexdigest(),
            "directories": len(series), "versions": len(history), "stats": dict(stats),
            "pairs": pairs, "changes": changes, "reversed_bounds": reversed_bounds}


MERGER = "行政法规/国务院关于经营者集中申报标准的规定"


def merger_values(data: dict) -> tuple[list[int], list[int]]:
    rows = [r for r in data["changes"] if data["pairs"][r["pair"]]["path"] == MERGER]
    if len(rows) != 4 or len({r["pair"] for r in rows}) != 1:
        raise ValueError("expected both Article 3 routes")
    for i, r in enumerate(rows):
        for key in ("old", "new"):
            if (r["op"] != "gt" or r["unit"] != "分" or r["atom"] != i % 2 or
                    r[key]["file"] != "第003条.md" or
                    not r[key]["text"].startswith(("(一)", "(二)")[i // 2])):
                raise ValueError("unexpected Article 3 evidence")
    if any(rows[1][k] != rows[3][k] for k in ("before", "after")):
        raise ValueError("common individual threshold changed independently")
    return tuple([rows[i][k] for i in (0, 2, 1)] for k in ("before", "after"))


def validate(data: dict, series: dict) -> None:
    """Offline replay of retained evidence. Exhaustiveness needs --mirror."""
    if data["snapshot"] != PINNED_COMMIT or data["lock_sha256"] != sha256(LOCK.read_bytes()).hexdigest():
        raise ValueError("snapshot or lock drift")
    expected = [(p, a["commit"], b["commit"]) for p, vs in series.items() for a, b in zip(vs, vs[1:])]
    actual = [(p["path"], p["old"], p["new"]) for p in data["pairs"]]
    if (actual != expected or data["directories"] != len(series) or
            data["versions"] != sum(map(len, series.values()))):
        raise ValueError("version coverage mismatch")
    counts = Counter()
    seen = set()
    for row in data["changes"]:
        key = row["pair"]
        if type(key) is not int or not 0 <= key < len(expected):
            raise ValueError("invalid pair")
        counts[key] += 1
        identity = (key, row["old"]["file"], row["old"]["offset"], row["atom"])
        if identity in seen:
            raise ValueError("duplicate evidence")
        seen.add(identity)
        shapes = []
        for side, value in (("old", "before"), ("new", "after")):
            source = row[side]
            text = source["text"]
            parts = atoms(text)
            i = row["atom"]
            if type(i) is not int or not 0 <= i < len(parts):
                raise ValueError("invalid atom index")
            p = parts[i]
            if (p.op, p.unit, p.value) != (row["op"], row["unit"], row[value]):
                raise ValueError("bound does not match evidence")
            shapes.append(signature(text, parts))
        band = solve(row["op"], row["before"], row["after"])
        if shapes[0] != shapes[1] or not band or any(
                type(row[k]) != type(v) or row[k] != v for k, v in band.items()):
            raise ValueError("invalid alignment or witness")
    if any(counts[i] != p["changes"] for i, p in enumerate(data["pairs"])):
        raise ValueError("row counts disagree")
    for r in data["reversed_bounds"]:
        text = r["source"]["text"]
        if (r["commit"] not in {v["commit"] for v in series[r["path"]]} or
                (r["low"], r["high"]) not in reversed_ranges(text, atoms(text))):
            raise ValueError("invalid empty interval")
    merger_values(data)


def render_lean(data: dict) -> str:
    lines = [
        "import CnLaw.Kernel.ThresholdChange",
        "import CnLaw.Semantics.Economic.MarketRegulation.MergerNotification", "",
        "-- Generated by scripts/admin_version_regression.py. Row order matches the JSON changes.",
        "namespace CnLaw.AdminVersionRegression", "",
        "open CnLaw.ThresholdChange CnLaw.Semantics.MergerNotification", "",
        "def rows : List Row := [",
    ]
    items = []
    for r in data["changes"]:
        args = [r["before"], r["after"], r["first"], r["stop"], r["old_result"], r["new_result"]]
        items.append("  ⟨." + r["op"] + ", " + ", ".join(str(v).lower() for v in args) + "⟩")
    lines.extend([",\n".join(items), "]", "",
                  "theorem all_valid : rows.all Row.valid = true := by decide", "",
                  "theorem all_bands (r : Row) (h : r ∈ rows) (x : Nat) :",
                  "    holds r.op r.before x ≠ holds r.op r.after x ↔ r.first ≤ x ∧ x < r.stop :=",
                  "  (certified r (List.all_eq_true.mp all_valid r h)).2.2.2 x", ""])
    for i, r in enumerate(data["reversed_bounds"]):
        lines.extend([f"theorem reversed_{i} (amount base : Nat) (positive : 0 < base) :",
                      f"    ¬ ({r['low']} * base ≤ amount ∧ amount ≤ {r['high']} * base) := by",
                      "  omega", ""])
    for name, values in zip(("v2018", "v2024"), merger_values(data), strict=True):
        numbers = ", ".join(map(str, values))
        lines.extend([f"theorem {name}_matches : {name} = ⟨{numbers}⟩ := by decide", ""])
    return "\n".join([*lines, "end CnLaw.AdminVersionRegression", ""])


def render_report(data: dict, series: dict) -> str:
    dates = {v["commit"]: v["in_force"] for vs in series.values() for v in vs}
    stats = data["stats"]
    paths = {p["path"] for p in data["pairs"] if p["changes"]}
    lines = [
        "# 国务院行政法规历史版本数值回归", "",
        "行政法规历次修订中，罚款额度、办理期限与申报门槛等关键数字的调整直接改变适用边界。"
        "本表在固定镜像的相邻历史版本间逐对追踪原子数值条件变化，并由 Z3 与 Lean 4 联合核验受影响区间。", "",
        f"本次扫描锚定上游镜像提交 `{PINNED_COMMIT}`，覆盖 {data['directories']} 个行政法规目录、"
        f"{data['versions']:,} 个正文版本、{stats['body_files']:,} 个条文或全文文件（跨版本计次），共构成 "
        f"{len(data['pairs'])} 对相邻历史版本。",
        "", f"按目录逐对对齐语境后，共检出文字完全相同的唯一片段 {stats['unchanged_keys']:,} 组、"
        f"仅数字写法发生变化的片段 {stats['aligned_rewrites']:,} 组；另有单侧出现 {stats['unmatched_keys']:,} 组、"
        f"双侧存在但匹配不唯一 {stats['ambiguous_keys']:,} 组，这两类不作自动配对。",
        "", f"经 Z3 排除 {stats['equivalent_spellings']} 处中文与阿拉伯数字等值改写后，最终在 "
        f"{len(paths)} 个法规目录中确认了 {len(data['changes'])} 处实际比较边界变化。"
        "下表序号从 1 起算，与 [结果 JSON](../results/admin_regs/version_regression.json) 及 "
        "[Lean 4 证书](../CnLaw/Generated/AdminVersionRegression.lean) 行序逐一对应。",
        "", "阅读说明：每行仅刻画单个原子比较条件，金额统一以“分”计，百分比按整数百分点比较，其余时间与人数单位照原文保留；"
        "差异区间为左闭右开 `[最小输入, 上界)`，日期沿用版本锁标签，条号链接直达各自历史提交。"
        "文本异文与实质修法效果须结合官方原件分别复核，详见[方法说明、典型案例与历史异文](../docs/admin-version-regression.md)。",
        "", "|序号|法规目录|旧版|新版|条件|旧值 → 新值|差异区间|最小输入下旧 → 新|",
        "|---:|---|---|---|---|---:|---|---|",
    ]
    for i, r in enumerate(data["changes"], 1):
        pair = data["pairs"][r["pair"]]
        links = []
        for side in ("old", "new"):
            sha = pair[side]
            file = r[side]["file"]
            url = f"https://github.com/lexifina/china-law/blob/{sha}/{pair['path']}/{file}"
            links.append(f"[{dates[sha]} {file[:-3]}]({url})")
        sign = {"gt": "＞", "ge": "≥", "le": "≤", "lt": "＜"}[r["op"]]
        outcome = "是 → 否" if r["old_result"] else "否 → 是"
        lines.append(f"|{i}|{pair['path'].split('/')[-1]}|{links[0]}|{links[1]}|{sign}（{r['unit']}）|"
                     f"{r['before']:,} → {r['after']:,}|[{r['first']:,}, {r['stop']:,})|{outcome}|")
    lines.extend(["", "## 优先核对历史原件", ""])
    for rev in data["reversed_bounds"]:
        lines.append(f"- `{rev['path']}`（{dates[rev['commit']]} {rev['source']['file'][:-3]}）：相邻下限 "
                     f"{rev['low']} 高于上限 {rev['high']}，两端同时成立无解，须核查原始公报文本。")
    for r in data["changes"]:
        lo, hi = sorted((r["before"], r["after"]))
        if lo and hi >= lo * 100:
            pair = data["pairs"][r["pair"]]
            lines.append(f"- `{pair['path']}`（{dates[pair['old']]} {r['old']['file'][:-3]}）：相邻版本数值相差"
                         f" 100 倍以上，优先核对原件计量单位。")
    return "\n".join([*lines, ""])


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mirror", type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.write and not args.mirror:
        parser.error("--write requires --mirror")
    series = timelines(json.loads(LOCK.read_bytes()))
    if args.mirror:
        data = scan(series, load_history(args.mirror, series))
    else:
        data = json.loads(RESULTS.read_bytes())
    validate(data, series)
    outputs = {RESULTS: json.dumps(data, ensure_ascii=False, indent=2) + "\n",
               LEAN: render_lean(data), REPORT: render_report(data, series)}
    for path, text in outputs.items():
        if args.write:
            path.write_bytes(text.encode("utf-8"))
        elif path.read_bytes() != text.encode("utf-8"):
            raise ValueError(f"out of sync: {path}")
    print(f"{len(data['pairs'])} pairs, {len(data['changes'])} changed comparisons, "
          f"{len(data['reversed_bounds'])} reversed intervals ({'mirror' if args.mirror else 'offline'})")


if __name__ == "__main__":
    main()
