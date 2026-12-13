"""Informational case coverage, not legal or semantic proof coverage."""

import argparse
import json
from collections.abc import Callable


FIELDS = ("case_id", "law", "edition", "position", "theorem", "witness", "status")
STATUSES = ("unpaired", "partial", "review", "aligned", "difference")
GROUPS = ("not_run", *STATUSES)


def _unique_ids(ids: list[str], label: str) -> set[str]:
    if not isinstance(ids, list):
        raise ValueError(f"{label} case IDs must be a list")
    seen: set[str] = set()
    for case_id in ids:
        if not isinstance(case_id, str) or not case_id.strip():
            raise ValueError(f"invalid {label} case ID: {case_id!r}")
        if case_id in seen:
            raise ValueError(f"duplicate {label} case ID: {case_id!r}")
        seen.add(case_id)
    return seen


def coverage_report(
    registered: list[str],
    run_cases: Callable[[list[str]], list[dict]],
    ids: list[str] | None = None,
) -> str:
    """Use all registered IDs as denominator, even for a selected subset.

    not_run means no result was returned (including unselected IDs); it
    does not establish whether an execution was attempted. Preserve every
    returned status without inferring alignment from execution success.
    """
    registry = _unique_ids(registered, "registered")
    selected = registry if ids is None else _unique_ids(ids, "requested")
    if selected - registry:
        raise ValueError(f"unknown requested case IDs: {sorted(selected - registry)!r}")

    rows: dict[str, dict] = {}
    results = run_cases(sorted(selected)) if selected else []
    if not isinstance(results, list):
        raise ValueError("results must be a list")
    for row in results:
        if not isinstance(row, dict) or any(
            not isinstance(row.get(field), str) for field in FIELDS
        ):
            raise ValueError("result must contain all seven string fields")
        case_id = row["case_id"]
        if case_id not in registry:
            raise ValueError(f"unknown result case ID: {case_id!r}")
        if case_id not in selected:
            raise ValueError(f"unrequested result case ID: {case_id!r}")
        if case_id in rows:
            raise ValueError(f"duplicate result case ID: {case_id!r}")
        if row["status"] not in STATUSES:
            raise ValueError(f"invalid result status for {case_id!r}: {row['status']!r}")
        rows[case_id] = row

    groups: dict[str, list[str]] = {status: [] for status in GROUPS}
    for case_id in sorted(registry):
        status = rows[case_id]["status"] if case_id in rows else "not_run"
        groups[status].append(case_id)

    total = len(registry)
    lines = [
        "Norm verification: informational registered-case coverage only",
        f"registered={total} requested={len(selected)} reported={len(rows)}/{total}",
        "not_run = no returned result; alignment is not legal proof.",
    ]
    for status in GROUPS:
        lines.append(f"[{status}] {len(groups[status])}/{total}")
        for case_id in groups[status]:
            fields = FIELDS[:-1] if case_id in rows else ("case_id",)
            row = rows.get(case_id, {"case_id": case_id})
            lines.append("  " + " ".join(
                f"{field}={json.dumps(row[field], ensure_ascii=False)}" for field in fields
            ))
    return "\n".join(lines) + "\n"


def main(argv: list[str] | None = None) -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ids", nargs="*", help="registered case IDs (default: all)")
    args = parser.parse_args(argv)
    from norm_verify_cases import list_cases, run_cases

    print(coverage_report(list_cases(), run_cases, args.ids or None), end="")


if __name__ == "__main__":
    main()
