"""Export and replay registered norm-verification diagnostics (not legal findings).

The SHA-256 digest detects changes to the snapshot payload, not authorship.
Only the installed case registry controls execution; JSON values are data.
"""

import argparse
import hashlib
import json
from pathlib import Path
import sys

VERSION = 1
FIELDS = ("case_id", "law", "edition", "position", "theorem", "witness", "status")
STATUSES = {"unpaired", "partial", "review", "aligned", "difference"}


class ReplayError(ValueError):
    """Invalid snapshot, selection or registry response."""


def _unique_object(pairs):
    obj = {}
    for key, value in pairs:
        if key in obj:
            raise ReplayError(f"duplicate JSON key: {key!r}")
        obj[key] = value
    return obj


def _ids(values):
    if not isinstance(values, list) or not values:
        raise ReplayError("case IDs must be a nonempty list")
    if any(not isinstance(x, str) or not x.strip() for x in values):
        raise ReplayError("case IDs must be nonblank strings")
    if len(set(values)) != len(values):
        raise ReplayError("duplicate case ID")
    return sorted(values)


def _rows(values):
    if not isinstance(values, list) or not values:
        raise ReplayError("rows must be a nonempty list")
    for row in values:
        if not isinstance(row, dict) or set(row) != set(FIELDS):
            raise ReplayError("invalid row fields")
        if any(not isinstance(row[field], str) for field in FIELDS):
            raise ReplayError("all row fields must be strings")
        if row["status"] not in STATUSES:
            raise ReplayError(f"unknown status: {row['status']!r}")
    _ids([row["case_id"] for row in values])
    return sorted((dict(row) for row in values), key=lambda row: row["case_id"])


def _digest(payload):
    data = json.dumps(payload, sort_keys=True, separators=(",", ":"),
                      ensure_ascii=True, allow_nan=False).encode("ascii")
    return hashlib.sha256(data).hexdigest()


def _validated_snapshot(snapshot):
    if not isinstance(snapshot, dict) or set(snapshot) != {"schema_version", "rows", "sha256"}:
        raise ReplayError("invalid snapshot fields")
    version = snapshot["schema_version"]
    if type(version) is not int or version != VERSION:
        raise ReplayError("unsupported snapshot version")
    rows = _rows(snapshot["rows"])
    payload = {"schema_version": version, "rows": snapshot["rows"]}
    if snapshot["sha256"] != _digest(payload):
        raise ReplayError("snapshot SHA-256 mismatch")
    return rows


def _registry_call(fn, *args):
    try:
        return fn(*args)
    except Exception as exc:
        raise ReplayError(f"case registry failed: {exc}") from exc


def _selection(cases, ids):
    registered = _ids(_registry_call(cases.list_cases))
    selected = registered if ids is None else _ids(ids)
    unknown = sorted(set(selected) - set(registered))
    if unknown:
        raise ReplayError(f"unknown case IDs: {unknown!r}")
    return selected


def _run(cases, ids):
    rows = _rows(_registry_call(cases.run_cases, list(ids)))
    if [row["case_id"] for row in rows] != ids:
        raise ReplayError("registry result IDs do not match requested IDs")
    return rows


def export_snapshot(ids=None):
    import norm_verify_cases as cases

    selected = _selection(cases, ids)
    payload = {"schema_version": VERSION, "rows": _run(cases, selected)}
    return {**payload, "sha256": _digest(payload)}


def replay_snapshot(snapshot):
    """Return field-level differences; invalid input raises ReplayError."""
    expected = _validated_snapshot(snapshot)
    import norm_verify_cases as cases

    selected = _selection(cases, [row["case_id"] for row in expected])
    actual = _run(cases, selected)
    return [
        {"case_id": old["case_id"], "field": field,
         "expected": old[field], "actual": new[field]}
        for old, new in zip(expected, actual)
        for field in FIELDS if old[field] != new[field]
    ]


def _json_text(obj):
    return json.dumps(obj, sort_keys=True, indent=2, ensure_ascii=True) + "\n"


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="action", required=True)
    export = commands.add_parser("export", help="export registered diagnostics")
    export.add_argument("output", type=Path)
    export.add_argument("--case-id", action="append", help="select a registered ID; repeatable")
    replay = commands.add_parser("replay", help="rerun and compare a snapshot")
    replay.add_argument("input", type=Path)
    args = parser.parse_args(argv)
    try:
        if args.action == "export":
            snapshot = export_snapshot(args.case_id)
            args.output.write_text(_json_text(snapshot), encoding="utf-8", newline="\n")
            return 0
        source = args.input.read_text(encoding="utf-8")
        try:
            snapshot = json.loads(source, object_pairs_hook=_unique_object)
        except (ValueError, RecursionError) as exc:
            raise ReplayError(str(exc)) from exc
        differences = replay_snapshot(snapshot)
        print(_json_text({"match": not differences, "differences": differences}), end="")
        return 1 if differences else 0
    except (ReplayError, ImportError, OSError, UnicodeError) as exc:
        print(f"norm verify replay: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
