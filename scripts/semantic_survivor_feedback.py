"""Replay benchmark survivors against independent, kernel-checked observations.

Run in a trusted checkout after building the imported modules. Only the module
under test is rechecked. No benchmark, source file or downstream olean is edited.
"""
from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import hashlib
import json
import re
import subprocess
import sys

import semantic_mutation_check as engine
from semantic_survivor_cases import DEGREE, NAMESPACES, PROBES, PROPERTY, WAGE, Probe


@dataclass(frozen=True)
class Case:
    name: str
    namespace: str
    source: str
    edit: engine.MutantSpec
    probe: Probe


def digest(source: str) -> str:
    return hashlib.sha256(source.encode("utf-8")).hexdigest()


def benchmark_cases(data: dict, names: set[str] | None = None) -> list[Case]:
    """Resolve edits from trusted sources. Never execute snippets from the report."""
    errors = engine.validate_benchmark_payload(data)
    if errors:
        raise ValueError("; ".join(errors))
    fingerprints = Counter(row["fingerprint"] for module in data["modules"]
                           for row in module["mutants"] if row["status"] == "SURVIVED")
    if fingerprints != Counter(PROBES.keys()):
        raise ValueError("Survivor set changed. Review missing or duplicate probes.")
    paths = {spec.dept_slug: spec.module_rel for spec in engine.BENCHMARK_MODULES}
    cases = []
    for module in data["modules"]:
        rows = [row for row in module["mutants"] if row["status"] == "SURVIVED"
                and (names is None or row["mutant_id"] in names)]
        if not rows:
            continue
        slug = module["dept_slug"]
        path = paths[slug]
        if path != module["module_rel"] or slug not in NAMESPACES:
            raise ValueError(f"Unexpected module for {slug}")
        source = (engine.ROOT / path).read_bytes().decode("utf-8")
        if digest(source) != module["module_sha256"]:
            raise ValueError(f"Source drift: {path}. Reconcile the benchmark before replay.")
        _, candidates = engine.generate_mutants_for_source(source, path)
        selected = engine.select_stratified_mutants(
            candidates, data["selection_policy"]["max_mutants_per_module"], id_prefix=slug)
        edits = {m.fingerprint: m for m in selected}
        if len(edits) != len(selected):
            raise ValueError(f"Ambiguous edit fingerprint in {path}")
        for row in rows:
            key = row["fingerprint"]
            edit = edits.get(key)
            if not edit or any(
                row[field] != getattr(edit, field)
                for field in ("mutant_id", "decl_name", "line", "operator", "sub_operator")
            ) or any(
                row[field] != engine._compact_snippet(getattr(edit, field))
                for field in ("original", "replacement")
            ):
                raise ValueError(f"Unmatched survivor: {row['mutant_id']}")
            cases.append(Case(row["mutant_id"], NAMESPACES[slug], source, edit, PROBES[key]))
    return cases


def property_control() -> Case:
    """Single None-to-zero synthetic edit, restricted to the specified definition."""
    path = "CnLaw/Semantics/CivilCommercial/Contracts/CoOwnerTerminatePropertyMgmt.lean"
    source = (engine.ROOT / path).read_text(encoding="utf-8")
    decl, = [d for d in engine.parse_declarations(source)
             if d.kind == "def" and d.name == "providerBreachDamagesFen"]
    if decl.body_start_offset is None:
        raise ValueError("Missing property definition body")
    body = engine.mask_lean_source(source)[decl.body_start_offset:decl.end_offset]
    expected = "if canTerminateProperly c && !c.handoverComplied then c.ownerHandoverLossFen else none"
    if " ".join(body.split()) != expected:
        raise ValueError("Property control definition changed")
    start = decl.body_start_offset + body.rindex("none")
    replacement = "if canTerminateProperly c then none else some 0"
    key = engine._make_fingerprint(path, decl.name, "synthetic", "absent_to_zero", start, "none", replacement)
    edit = engine.MutantSpec("property-control", key, path, decl.name, decl.start_line, decl.end_line,
                             source.count("\n", 0, start) + 1, "synthetic", "absent_to_zero",
                             start, start + 4, "none", replacement)
    return Case(edit.mutant_id, NAMESPACES["property"], source, edit, PROPERTY)


def assertion(p: Probe, *, alternative: bool = False) -> str:
    """Both versions must prove controls. A changed output must also refute the reference."""
    value = p.alternative if alternative else p.expected
    if p.unfold:
        goal = p.expression if value == "True" else f"¬ ({p.expression})"
        return f"example : {goal} := by unfold {p.unfold}; decide"
    goal = f"{p.expression} = {value}"
    if alternative:
        goal += f" ∧ {p.expression} ≠ {p.expected}"
    return f"example : {goal} := by decide"


def with_probe(case: Case, source: str, *, alternative: bool = False) -> str:
    return (source + f"\nopen {case.namespace}\n" + case.probe.control + "\n" +
            assertion(case.probe, alternative=alternative) + "\n")


def compile_lean(source: str) -> tuple[int, str]:
    try:
        proc = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=engine.ROOT,
                              input=source, text=True, encoding="utf-8", timeout=90,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    except subprocess.TimeoutExpired:
        return 124, "Lean timeout"
    return proc.returncode, proc.stdout.strip()


def replay(case: Case) -> dict:
    p, edit = case.probe, case.edit
    mutant = engine.apply_mutant(case.source, edit)
    row = {
        "id": case.name, "fingerprint": edit.fingerprint, "module": edit.module_rel,
        "source_sha256": digest(case.source), "mutant_sha256": digest(mutant),
        "declaration": edit.decl_name, "line": edit.line, "operator": edit.sub_operator,
        "before": edit.original, "after": edit.replacement, "scope": p.scope,
        "input": p.expression, "expected": p.expected, "control": p.control, "assertion": assertion(p),
        "existing": "not_run", "anchor": "not_run",
    }

    def unresolved(stage, message):
        return dict(row, verdict="inconclusive", stage=stage, diagnostic=message[:600])

    rc, log = compile_lean(with_probe(case, case.source))
    if rc or log:
        return unresolved("baseline", log)
    rc, log = compile_lean(mutant)
    if rc or log:
        status, _, reason, killed_by, _ = engine.classify_compile_result(
            rc, log, edit, engine.parse_declarations(case.source),
            line_delta=edit.replacement.count("\n") - edit.original.count("\n"))
        row["existing"] = status if rc else "warning"
        row["rejected_by"] = killed_by
        return unresolved("existing", f"{reason}: {log}")
    row["existing"] = "SURVIVED"
    anchored = with_probe(case, mutant)
    rc, log = compile_lean(anchored)
    if not rc and not log:
        row["anchor"] = "passed"
        if p.scope == "all_nat" and p.control == WAGE and edit.decl_name == "doubleWagePenaltyMonths":
            return dict(row, verdict="equivalent", observed=p.expected)
        return unresolved("anchor", "No difference on this input. Equivalence is unproven.")
    # Only the final, added assertion may fail. Even then require a positive
    # Lean proof of the different output, not just a compiler error.
    last_line = len(anchored.splitlines())
    if rc != 1 or not re.match(rf"<stdin>:{last_line}:\d+: error:", log):
        return unresolved("anchor", log)
    row["anchor"] = "rejected"
    if p.scope == "all_nat":
        return unresolved("equivalence", log)
    rc, log = compile_lean(with_probe(case, mutant, alternative=True))
    if rc or log:
        return unresolved("counterexample", log)
    if p.scope == "outside_valid" and not p.control.startswith(DEGREE + "\n"):
        return unresolved("scope", "Missing valid-domain proof")
    verdict = "outside_valid_only" if p.scope == "outside_valid" else "changed"
    return dict(row, verdict=verdict, observed=p.alternative, counterexample=assertion(p, alternative=True))


def report(cases: list[Case], jobs: int, benchmark: bytes) -> dict:
    version = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=engine.ROOT,
                                      encoding="utf-8").strip()
    pin = (engine.ROOT / "lean-toolchain").read_text(encoding="utf-8").strip().split(":v")[-1]
    if not version.startswith(f"Lean (version {pin},"):
        raise ValueError(f"Expected Lean {pin}, got {version}")
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        rows = list(pool.map(replay, cases))
    historical = [r for r in rows if r["scope"] != "synthetic"]
    return {
        "schema_version": 1, "lean_version": version,
        "benchmark_sha256": hashlib.sha256(benchmark).hexdigest(),
        "scope": "module_local", "benchmark_selected": len(historical),
        "existing_survived": sum(r["existing"] == "SURVIVED" for r in historical),
        "confirmed_differences": sum(r["verdict"] in {"changed", "outside_valid_only"} for r in historical),
        "verdicts": dict(Counter(r["verdict"] for r in historical)), "cases": rows,
    }


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case", action="append", help="repeatable benchmark ID or property-control")
    parser.add_argument("--list", action="store_true", help="check provenance and list IDs without Lean")
    parser.add_argument("--jobs", type=int, default=2, choices=range(1, 9))
    args = parser.parse_args(argv)
    try:
        benchmark = engine.OUT_JSON.read_bytes()
        names = set(args.case) if args.case else None
        cases = benchmark_cases(json.loads(benchmark), names)
        if names is None or "property-control" in names:
            cases.append(property_control())
        if args.case and len(cases) != len(args.case):
            parser.error("Unknown or duplicate case ID. See --list.")
        if args.list:
            print("\n".join(f"{c.name}\t{c.edit.fingerprint}\t{c.edit.decl_name}" for c in cases))
            return 0
        result = report(cases, args.jobs, benchmark)
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        parser.error(str(exc))
    sys.stdout.buffer.write((json.dumps(result, ensure_ascii=False, indent=2) + "\n").encode("utf-8"))
    return int(any(row["verdict"] == "inconclusive" for row in result["cases"]))


if __name__ == "__main__":
    raise SystemExit(main())
