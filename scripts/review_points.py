#!/usr/bin/env python3
"""Validate research records against a trusted list of review points and the live questions."""
from __future__ import annotations

import argparse
from collections import Counter
import json
from pathlib import Path
import re

import build_review
from review_exchange import packets, unique_fields

POINTS_SCHEMA = "review-points/1"
RECORD_SCHEMA = "review-point-record/1"

BINDING_FIELDS = {"demo", "id", "key", "edition"}
POINTS_FIELDS = BINDING_FIELDS | {"schema", "points"}
RECORD_FIELDS = BINDING_FIELDS | {
    "schema", "point_id", "point_key", "actor", "kind", "round", "revision",
    "assessment", "reason", "sources",
}
MODEL_FIELDS = {"model", "snapshot", "prompt_version"}
SIDE_ANCHORS = {"sides[0].quote": 0, "sides[1].quote": 1}
ANCHOR_FIELDS = {"quote", "example", "summary", "objection", "headline", *SIDE_ANCHORS}
SHORT_ID = re.compile(r"[A-Za-z0-9][A-Za-z0-9._-]{0,63}")
SURROGATE = re.compile(r"[\ud800-\udfff]")


def point_key(point):
    return build_review.digest(build_review.canonical(point))


def reject_constant(token):
    raise ValueError(f"invalid JSON constant {token}")


def read_json(text):
    try:
        return json.loads(text, object_pairs_hook=unique_fields, parse_constant=reject_constant)
    except RecursionError as exc:
        raise ValueError("JSON nesting is too deep") from exc


def check_fields(row, fields, label):
    if not isinstance(row, dict) or set(row) != fields:
        raise ValueError(f"invalid {label} fields")


def is_unicode_text(value):
    return isinstance(value, str) and SURROGATE.search(value) is None


def has_text(value):
    return is_unicode_text(value) and bool(value.strip())


def short_id(value):
    return isinstance(value, str) and SHORT_ID.fullmatch(value) is not None


def current_question(data, manifest, allow_demo):
    check_fields(manifest, POINTS_FIELDS, "point list")
    if manifest["schema"] != POINTS_SCHEMA:
        raise ValueError("invalid point list schema")
    if type(manifest["demo"]) is not bool:
        raise ValueError("demo must be a boolean")
    if manifest["demo"] and not allow_demo:
        raise ValueError("demo requires --allow-demo")
    if not all(has_text(manifest[field]) for field in ("id", "key", "edition")):
        raise ValueError("invalid question binding")
    if manifest["edition"] != data["edition"]:
        raise ValueError("stale corpus edition")
    matches = [packet for packet in packets(data) if packet["id"] == manifest["id"]]
    if len(matches) != 1:
        raise ValueError("question id is unavailable or ambiguous")
    packet = matches[0]
    if packet["key"] != manifest["key"] or packet["edition"] != manifest["edition"]:
        raise ValueError("stale question version")
    return packet


def check_anchors(anchors, packet):
    if not isinstance(anchors, list) or not anchors:
        raise ValueError("expected at least one anchor")
    seen = set()
    for anchor in anchors:
        check_fields(anchor, {"field", "start", "quote"}, "anchor")
        field, start, quote = (anchor[k] for k in ("field", "start", "quote"))
        if not isinstance(field, str) or field not in ANCHOR_FIELDS:
            raise ValueError("invalid anchor field")
        if type(start) is not int or start < 0 or not has_text(quote):
            raise ValueError("expected a nonnegative anchor start and nonempty quote")
        if field in SIDE_ANCHORS:
            sides = packet.get("sides")
            index = SIDE_ANCHORS[field]
            if not isinstance(sides, list) or index >= len(sides) or not isinstance(sides[index], dict):
                raise ValueError("anchor side is unavailable")
            source = sides[index].get("quote")
        else:
            source = packet.get(field)
        if not isinstance(source, str) or source[start:start + len(quote)] != quote:
            raise ValueError("anchor does not match the current question text")
        location = (field, start, quote)
        if location in seen:
            raise ValueError("duplicate anchor")
        seen.add(location)


def point_keys(manifest, packet):
    points = manifest["points"]
    if not isinstance(points, list) or not points:
        raise ValueError("expected at least one point")
    keys = {}
    for number, point in enumerate(points, 1):
        try:
            check_fields(point, {"id", "prompt", "anchors"}, "point")
            pid = point["id"]
            if not short_id(pid) or not has_text(point["prompt"]):
                raise ValueError("invalid point id or prompt")
            if pid in keys:
                raise ValueError("duplicate point id")
            check_anchors(point["anchors"], packet)
            keys[pid] = point_key(point)
        except ValueError as exc:
            raise ValueError(f"point {number}: {exc}") from exc
    return keys


def check_record(record, manifest, packet, keys):
    if not isinstance(record, dict) or record.get("kind") not in ("model", "human"):
        raise ValueError("record kind must be model or human")
    kind = record["kind"]
    check_fields(record, RECORD_FIELDS | (MODEL_FIELDS if kind == "model" else set()), "record")
    if record["schema"] != RECORD_SCHEMA:
        raise ValueError("invalid record schema")
    if type(record["demo"]) is not bool or any(record[k] != manifest[k] for k in BINDING_FIELDS):
        raise ValueError("record does not match the point list question, version or demo mode")
    pid = record["point_id"]
    if not short_id(pid) or pid not in keys or record["point_key"] != keys[pid]:
        raise ValueError("record does not match the point id and point key")
    if not short_id(record["actor"]):
        raise ValueError("invalid actor")
    for field in ("round", "revision"):
        if type(record[field]) is not int or record[field] < 1:
            raise ValueError(f"{field} must be a positive integer")
    choice, reason, sources = (record[k] for k in ("assessment", "reason", "sources"))
    if not isinstance(choice, str) or choice not in packet["choices"]:
        raise ValueError("invalid assessment for this question")
    if not has_text(reason):
        raise ValueError("missing reason")
    if not isinstance(sources, list) or any(not has_text(source) for source in sources):
        raise ValueError("expected a list of nonempty source strings")
    if not sources and choice != "unknown":
        raise ValueError("without sources use unknown")
    if kind == "model":
        if not has_text(record["model"]) or not has_text(record["prompt_version"]):
            raise ValueError("missing model or prompt version")
        if record["snapshot"] is not None and not has_text(record["snapshot"]):
            raise ValueError("snapshot must be a nonempty string or null")


def validate(data, manifest, lines, *, allow_demo=False):
    """Check each revision in file order and return counts without creating review state."""
    packet = current_question(data, manifest, allow_demo)
    keys = point_keys(manifest, packet)
    revisions = {}
    counts = Counter()
    covered = set()
    for number, line in enumerate(lines, 1):
        try:
            record = read_json(line)
            check_record(record, manifest, packet, keys)
            chain = tuple(record[k] for k in ("point_id", "kind", "actor", "round"))
            expected = revisions.get(chain, 0) + 1
            if record["revision"] != expected:
                raise ValueError(f"expected revision {expected} for this chain")
            revisions[chain] = expected
            counts[record["kind"]] += 1
            covered.add(record["point_id"])
        except ValueError as exc:
            raise ValueError(f"records line {number}: {exc}") from exc
    if not revisions:
        raise ValueError("records is empty")
    return dict(id=packet["id"], demo=manifest["demo"], points=len(keys), covered=len(covered),
                model=counts["model"], human=counts["human"], chains=len(revisions))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("points", type=Path, help="Trusted point list JSON")
    parser.add_argument("records", nargs="?", type=Path, help="Research record JSONL")
    parser.add_argument("--list-keys", action="store_true", help="Print point IDs and keys as JSON")
    parser.add_argument("--allow-demo", action="store_true", help="Allow a demo point list and demo records")
    args = parser.parse_intermixed_args(argv)
    if args.list_keys and args.records is not None:
        parser.error("--list-keys does not accept a records path")
    if not args.list_keys and args.records is None:
        parser.error("a records path is required unless --list-keys is specified")
    try:
        try:
            manifest = read_json(args.points.read_text(encoding="utf-8"))
        except ValueError as exc:
            raise ValueError(f"point list: {exc}") from exc
        if args.list_keys:
            packet = current_question(build_review.collect(), manifest, args.allow_demo)
            print(build_review.canonical(point_keys(manifest, packet)))
            return
        with args.records.open(encoding="utf-8") as lines:
            summary = validate(build_review.collect(), manifest, lines, allow_demo=args.allow_demo)
    except (OSError, ValueError) as exc:
        parser.error(str(exc))
    mode = "demo" if summary["demo"] else "research"
    print(f"Validated {summary['id']} ({mode}) | {summary['covered']}/{summary['points']} points with records"
          f" | {summary['model']} model and {summary['human']} human revisions | {summary['chains']} chains")


if __name__ == "__main__":
    main()
