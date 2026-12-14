#!/usr/bin/env python3
"""Replay the committed national Z3 evidence from a full, pinned mirror."""

import argparse
from difflib import diff_bytes, unified_diff
import json
from pathlib import Path
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

import national_z3_sweep as sweep  # noqa: E402
from sweep_reports import export_reports  # noqa: E402


def compare(committed: Path, generated: bytes, diagnostics: Path) -> bool:
    actual = committed.read_bytes()
    if actual == generated:
        return True

    relative = committed.relative_to(ROOT).as_posix()
    diff = diagnostics / f"{committed.name}.diff"
    lines = diff_bytes(
        unified_diff, actual.splitlines(keepends=True), generated.splitlines(keepends=True),
        fromfile=f"committed/{relative}".encode(), tofile=f"replayed/{relative}".encode(),
    )
    with diff.open("wb") as stream:
        for line in lines:
            stream.write(line)
            if not line.endswith(b"\n"):
                stream.write(b"\n\\ No newline at end of file\n")
    print(f"Mismatch in {relative}. See {diff.name}.", file=sys.stderr)
    return False


def check_semantic_queue(diagnostics: Path) -> bool:
    path = sweep.SEMANTIC_SURVIVED_PATH
    print("Checking the committed semantic review queue.", flush=True)
    published = json.loads(path.with_name("summary.json").read_bytes())
    screened = [
        json.loads(line) for line in path.with_name("all_screened.jsonl").read_bytes().splitlines()
        if line.strip()
    ]
    with tempfile.TemporaryDirectory() as temporary:
        target = Path(temporary)
        replayed = export_reports(
            screened, published["stage2_merge_stats"], published["coherent_units_scanned"], target,
        )
        matches = compare(path, (target / path.name).read_bytes(), diagnostics)
    for field in ("stage3_verdict_counts", "survived_for_expert_review"):
        if replayed[field] != published[field]:
            print(f"Semantic summary {field} differs from screened inputs.", file=sys.stderr)
            matches = False
    if matches:
        print(f"Reproduced {replayed['survived_for_expert_review']} review records from {len(screened)} screened records.")
    return matches


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mirror", type=Path, required=True)
    parser.add_argument("--diagnostics", type=Path, required=True)
    args = parser.parse_args()
    args.diagnostics.mkdir(parents=True, exist_ok=True)
    if not check_semantic_queue(args.diagnostics):
        return 1

    print(f"Replaying the national sweep against mirror {sweep.PINNED_COMMIT}.", flush=True)
    payload = sweep.run_national_z3_sweep(args.mirror)
    reference = {
        sweep.OUT_JSON: sweep.render_json_text(payload),
        sweep.OUT_CSV: sweep.render_csv_text(payload["findings"]),
        sweep.OUT_REPORT: sweep.render_report_md(payload),
    }
    matches = [compare(path, text.encode("utf-8"), args.diagnostics) for path, text in reference.items()]
    if not all(matches):
        return 1
    print("Reproduced the committed national Z3 JSON, CSV and Markdown byte for byte.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
