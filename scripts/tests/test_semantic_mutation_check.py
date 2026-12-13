"""Offline unit tests for scripts/semantic_mutation_check.py.

Covers:
1. Comment/string masking and strict def-vs-theorem scope isolation
2. All 4 structured legal-domain mutation operator families & stratified selection
3. Honest KILLED / SURVIVED / INVALID classification (local & downstream)
4. Report schema validation, deterministic rendering, and offline `--check` sync mode
"""

from __future__ import annotations

import contextlib
import copy
import io
import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

import semantic_mutation_check as smc  # noqa: E402


SAMPLE_LEAN = """\
/-! Module doc with fake code: if x < 3 then 10 else 20 && true -/

namespace Demo

inductive Kind where
  | a | b | c | other
  deriving DecidableEq

/-- Docstring with fake operators: m < 3, 100, some 1, && -/
def classify : Kind → Bool
  | .a | .b => true
  | _ => false

def ratePenalty (days fine : Nat) (ok : Bool) : Option Nat :=
  -- Line comment: if days < 99 then some 0 else none
  let label := "days < 3 && fine <= 100"
  let x' := days
  if ok && x' < 34 then
    some ((3 * x' * fine) / 100)
  else
    none

def zeroRule (gain : Nat) : Nat :=
  if gain = 0 then 5_000_000 else 5 * gain

def helperDisplay : IO Unit := do
  IO.println "100 < 200"

theorem rate_anchor :
    ratePenalty 10 1000 true = some 300 ∧ 10 < 34 := by
  decide

lemma classify_a : classify .a = true := by
  decide

example : zeroRule 0 = 5_000_000 ∧ zeroRule 1 = 5 := by
  decide

end Demo
"""


def _make_synthetic_payload() -> dict:
    """Build a valid minimal 8-department benchmark payload for offline schema & sync tests."""
    modules = []
    all_mutants = []
    ops = smc.OPERATOR_ORDER
    for idx, spec in enumerate(smc.BENCHMARK_MODULES):
        op = ops[idx % len(ops)]
        status = "SURVIVED" if idx == 4 else "KILLED"
        kill_stage = "none" if status == "SURVIVED" else ("downstream" if idx == 1 else "local")
        mut = {
            "mutant_id": f"{spec.dept_slug}-01",
            "fingerprint": f"{idx:012x}",
            "decl_name": f"sampleRule{idx}",
            "line": 10 + idx,
            "operator": op,
            "sub_operator": "lt_to_le" if op == "comparison_flip" else (
                "threshold_inc" if op == "threshold_perturb" else (
                    "and_to_or" if op == "guard_branch_swap" else "some_to_none"
                )
            ),
            "original": "<" if op == "comparison_flip" else "10",
            "replacement": "≤" if op == "comparison_flip" else "11",
            "status": status,
            "kill_stage": kill_stage,
            "reason_category": (
                "all_theorems_passed" if status == "SURVIVED" else (
                    "downstream_proof_rejected" if kill_stage == "downstream" else "proof_rejected"
                )
            ),
            "killed_by_declarations": [f"thm_{idx}"] if kill_stage == "local" else [],
            "killed_by_module": "CnLaw/Semantics/Downstream.lean" if kill_stage == "downstream" else None,
            "downstream_checked": ["CnLaw/Semantics/Downstream.lean"] if idx in (1, 4) else [],
            "diagnostic_excerpt": "" if status == "SURVIVED" else "tactic 'decide' proved false",
            "compile_ms": 1200,
        }
        all_mutants.append(mut)
        modules.append(
            {
                "dept_code": spec.dept_code,
                "dept_slug": spec.dept_slug,
                "dept_zh": spec.dept_zh,
                "dept_en": spec.dept_en,
                "statute_zh": spec.statute_zh,
                "statute_en": spec.statute_en,
                "module_rel": spec.module_rel,
                "module_sha256": f"{idx:064x}",
                "baseline_ok": True,
                "baseline_compile_ms": 1000,
                "mutable_defs_count": 3,
                "proof_decls_count": 5,
                "candidates_generated": 4,
                "downstream_importers": ["CnLaw/Semantics/Downstream.lean"] if idx in (1, 4) else [],
                "summary": smc._summarize_records([mut]),
                "mutants": [mut],
            }
        )

    by_op = {
        op: smc._summarize_records([m for m in all_mutants if m["operator"] == op])
        for op in smc.OPERATOR_ORDER
    }
    return {
        "schema_version": smc.SCHEMA_VERSION,
        "lean_version": "Lean (version 4.36.0, test)",
        "git_head": "deadbeef1234",
        "selection_policy": {
            "strategy": "stratified_deterministic",
            "max_mutants_per_module": 24,
            "check_downstream": True,
        },
        "summary": {
            "departments_covered": 8,
            "modules_benchmarked": 8,
            "candidates_generated": 32,
            **smc._summarize_records(all_mutants),
            "by_operator": by_op,
        },
        "modules": modules,
    }


class ScopeIsolationAndMaskingTests(unittest.TestCase):
    def test_mask_preserves_length_newlines_and_prime_identifiers(self) -> None:
        src = 'def f (x\' : Nat) : Nat := -- a < b\n  /- outer /- nested -/ still comment -/\n  let s := "100 < 200"\n  let c := \'<\'\n  x\' + 1\n'
        masked = smc.mask_lean_source(src)
        self.assertEqual(len(masked), len(src))
        self.assertEqual(
            [i for i, ch in enumerate(masked) if ch == "\n"],
            [i for i, ch in enumerate(src) if ch == "\n"],
        )
        self.assertNotIn("nested", masked)
        self.assertNotIn("200", masked)
        self.assertNotIn("<", masked)
        self.assertIn("x'", masked)

    def test_never_mutates_theorems_lemmas_examples_comments_strings_or_io_helpers(self) -> None:
        decls, mutants = smc.generate_mutants_for_source(SAMPLE_LEAN, "CnLaw/Demo.lean")
        decl_by_name = {d.name: d for d in decls}
        self.assertIn("rate_anchor", decl_by_name)
        self.assertIn("classify_a", decl_by_name)
        self.assertEqual(decl_by_name["rate_anchor"].kind, "theorem")
        self.assertEqual(decl_by_name["classify_a"].kind, "lemma")
        self.assertIsNone(decl_by_name["helperDisplay"].body_start_offset)

        forbidden_ranges = [
            (d.start_offset, d.end_offset)
            for d in decls
            if d.kind not in smc.MUTABLE_DECL_KINDS or d.name == "helperDisplay"
        ]
        self.assertGreater(len(mutants), 0)
        for m in mutants:
            self.assertIn(m.decl_name, {"classify", "ratePenalty", "zeroRule"})
            for lo, hi in forbidden_ranges:
                self.assertFalse(
                    lo <= m.start_offset < hi,
                    f"Mutant {m} illegally touched non-model declaration [{lo}, {hi})",
                )
            # Ensure comments and string literals are never mutated.
            self.assertNotIn("99", m.original)
            self.assertNotIn("200", m.original)

    def test_never_mutates_def_signature_before_body(self) -> None:
        src = (
            "def guarded (n : Nat) (_h : n < 10) : Nat :=\n"
            "  if n < 5 then 1 else 2\n"
        )
        _, mutants = smc.generate_mutants_for_source(src, "CnLaw/Sig.lean")
        for m in mutants:
            self.assertGreaterEqual(m.line, 2, f"Mutated signature on line 1: {m}")
            self.assertNotEqual(m.original, "10")

    def test_proofs_end_mutable_declarations(self) -> None:
        cases = (
            ("theorem", "  theorem test : 10 = 10 := rfl\n", 0),
            ("lemma", "  private lemma test : 10 = 10 := rfl\n", 0),
            ("example", "  example : 10 = 10 := by\n    rfl\n", 0),
            ("example", "  example: 10 = 10 := rfl\n", 0),
            ("example", "  example(n : Nat) : 10 = 10 := rfl\n", 0),
            ("theorem", "  theorem«test» : 10 = 10 := rfl\n", 0),
            ("theorem", "@[simp]theorem test : (10 : Nat) + 0 = 10 := rfl\n", 0),
            ("theorem", "@[simp] theorem test : (10 : Nat) + 0 = 10 := rfl\n", 0),
            ("theorem", "  @[simp]theorem test : (10 : Nat) + 0 = 10 := rfl\n", 0),
            ("theorem", "  @[simp] theorem test : (10 : Nat) + 0 = 10 := rfl\n", 0),
            ("theorem", "  @[simp] private theorem test : (10 : Nat) + 0 = 10 := rfl\n", 0),
            ("theorem", "  @[simp]\n  theorem test : (10 : Nat) + 0 = 10 := rfl\n", 1),
        )
        for def_kind in ("def", "abbrev"):
            for proof_kind, proof, attr_lines in cases:
                with self.subTest(def_kind=def_kind, proof=proof):
                    before = f"{def_kind} x : Nat := 5\n"
                    after = "def y : Nat :=\n  7\n"
                    src = before + proof + after
                    decls, mutants = smc.generate_mutants_for_source(src, "CnLaw/Indented.lean")
                    self.assertEqual([d.kind for d in decls], [def_kind, proof_kind, "def"])
                    x, p, y = decls
                    self.assertEqual((x.name, y.name), ("x", "y"))
                    self.assertEqual((x.end_offset, x.end_line), (len(before), 1))
                    self.assertIsNone(p.body_start_offset)
                    attr_size = sum(len(s) for s in proof.splitlines(keepends=True)[:attr_lines])
                    self.assertEqual(p.start_offset, len(before) + attr_size)
                    self.assertEqual(p.start_line, 2 + attr_lines)
                    self.assertEqual(p.end_offset, len(before + proof))
                    self.assertEqual(y.start_offset, len(before + proof))
                    self.assertEqual(y.start_line, 2 + proof.count("\n"))
                    self.assertEqual(y.end_line, y.start_line + 1)

                    expected = {
                        ("x", "5", "4", before.index("5"), 1),
                        ("x", "5", "6", before.index("5"), 1),
                        ("y", "7", "6", src.rindex("7"), y.end_line),
                        ("y", "7", "8", src.rindex("7"), y.end_line),
                    }
                    self.assertEqual(len(mutants), len(expected))
                    self.assertEqual(
                        {(m.decl_name, m.original, m.replacement, m.start_offset, m.line)
                         for m in mutants},
                        expected,
                    )
                    for m in mutants:
                        self.assertEqual(m.end_offset, m.start_offset + 1)
                        self.assertEqual(src[m.start_offset:m.end_offset], m.original)

    def test_indented_definitions_do_not_expand_mutation_scope(self) -> None:
        src = (
            "  def hidden : Nat := 9\n"
            "  abbrev hiddenAlias : Nat := 11\n"
            "  theorem test : 10 = 10 := rfl\n"
        )
        decls, mutants = smc.generate_mutants_for_source(src, "CnLaw/Indented.lean")
        self.assertEqual([d.kind for d in decls], ["theorem"])
        self.assertEqual(mutants, [])

    def test_indented_proof_prefix_identifiers_are_not_boundaries(self) -> None:
        for name in ("theorem'", "lemma?", "example!", "theorem.foo", "theorem℘"):
            with self.subTest(name=name):
                src = (
                    f"def {name} (x : Nat) : Nat := x\n"
                    "def x : Nat :=\n"
                    f"  {name} 42\n"
                )
                decls, mutants = smc.generate_mutants_for_source(src, "CnLaw/Indented.lean")
                self.assertEqual([d.kind for d in decls], ["def", "def"])
                self.assertEqual(decls[1].end_line, 3)
                pos = src.index("42")
                self.assertEqual(len(mutants), 2)
                self.assertEqual(
                    {(m.decl_name, m.original, m.replacement,
                      m.start_offset, m.end_offset, m.line) for m in mutants},
                    {("x", "42", replacement, pos, pos + 2, 3)
                     for replacement in ("41", "43")},
                )

class MutationOperatorTests(unittest.TestCase):
    def test_all_four_operator_families_generated_on_sample(self) -> None:
        _, mutants = smc.generate_mutants_for_source(SAMPLE_LEAN, "CnLaw/Demo.lean")
        ops = {m.operator for m in mutants}
        self.assertEqual(ops, set(smc.OPERATOR_ORDER))

        sub_ops = {(m.decl_name, m.operator, m.sub_operator, m.original, m.replacement) for m in mutants}
        # comparison_flip
        self.assertIn(("ratePenalty", "comparison_flip", "lt_to_le", "<", "≤"), sub_ops)
        # threshold_perturb (pct_shift, zero_to_one, large underscore format)
        self.assertIn(("ratePenalty", "threshold_perturb", "pct_shift", "3", "4"), sub_ops)
        self.assertIn(("zeroRule", "threshold_perturb", "zero_to_one", "0", "1"), sub_ops)
        self.assertIn(("zeroRule", "threshold_perturb", "threshold_inc", "5_000_000", "5_000_001"), sub_ops)
        self.assertIn(("zeroRule", "threshold_perturb", "threshold_dec", "5_000_000", "4_999_999"), sub_ops)
        # guard_branch_swap
        self.assertIn(("ratePenalty", "guard_branch_swap", "and_to_or", "&&", "||"), sub_ops)
        self.assertTrue(
            any(m.decl_name == "zeroRule" and m.sub_operator == "if_branch_swap" for m in mutants)
        )
        # option_branch_omit (some_to_none, or_pattern_drop, match_arm_collapse)
        self.assertIn(("ratePenalty", "option_branch_omit", "some_to_none", "some ((3 * x' * fine) / 100)", "none"), sub_ops)
        self.assertTrue(
            any(m.decl_name == "classify" and m.sub_operator == "or_pattern_drop" for m in mutants)
        )
        self.assertIn(("classify", "option_branch_omit", "match_arm_collapse", "true", "false"), sub_ops)

    def test_zero_to_one_ignores_arrows_and_assignments(self) -> None:
        src = (
            "def f : List Nat → Nat\n"
            "  | [] => 0\n"
            "  | x :: xs => x + f xs\n"
            "def g : Nat := 0\n"
        )
        _, mutants = smc.generate_mutants_for_source(src, "CnLaw/Zero.lean")
        self.assertFalse(any(m.sub_operator == "zero_to_one" for m in mutants))

    def test_tuple_projections_are_not_mutated_as_thresholds(self) -> None:
        src = "def fstPlus (p : Nat × Nat) : Nat := p.1 + p.2\n"
        _, mutants = smc.generate_mutants_for_source(src, "CnLaw/Tuple.lean")
        self.assertEqual(mutants, [])

    def test_apply_mutant_is_pure_and_reversible(self) -> None:
        _, mutants = smc.generate_mutants_for_source(SAMPLE_LEAN, "CnLaw/Demo.lean")
        for m in mutants:
            mutated = smc.apply_mutant(SAMPLE_LEAN, m)
            self.assertNotEqual(mutated, SAMPLE_LEAN)
            # Applying to a corrupted source raises ValueError.
            with self.assertRaises(ValueError):
                smc.apply_mutant(" " * len(SAMPLE_LEAN), m)

    def test_stratified_selection_is_deterministic_and_balanced(self) -> None:
        _, candidates = smc.generate_mutants_for_source(SAMPLE_LEAN, "CnLaw/Demo.lean")
        sel_a = smc.select_stratified_mutants(candidates, 8, id_prefix="demo")
        sel_b = smc.select_stratified_mutants(candidates, 8, id_prefix="demo")
        self.assertEqual(sel_a, sel_b)
        self.assertEqual(len(sel_a), 8)
        self.assertEqual({m.operator for m in sel_a}, set(smc.OPERATOR_ORDER))
        self.assertEqual([m.mutant_id for m in sel_a], [f"demo-{i:02d}" for i in range(1, 9)])


class ClassificationTests(unittest.TestCase):
    def setUp(self) -> None:
        self.decls, self.mutants = smc.generate_mutants_for_source(SAMPLE_LEAN, "CnLaw/Demo.lean")
        self.rate_mut = next(m for m in self.mutants if m.decl_name == "ratePenalty" and m.operator == "comparison_flip")
        self.thm_line = next(d.start_line for d in self.decls if d.name == "rate_anchor")

    def test_classify_survived(self) -> None:
        status, stage, reason, decls, excerpt = smc.classify_compile_result(
            0, "", self.rate_mut, self.decls
        )
        self.assertEqual((status, stage, reason, decls, excerpt), ("SURVIVED", "none", "all_theorems_passed", [], ""))

    def test_classify_killed_local_theorem(self) -> None:
        out = f"/tmp/Mutant.lean:{self.thm_line + 1}:2: error: tactic 'decide' proved that the proposition is false\n"
        status, stage, reason, decls, excerpt = smc.classify_compile_result(
            1, out, self.rate_mut, self.decls
        )
        self.assertEqual(status, "KILLED")
        self.assertEqual(stage, "local")
        self.assertEqual(reason, "proof_rejected")
        self.assertEqual(decls, ["rate_anchor"])
        self.assertIn("decide", excerpt)

    def test_classify_killed_downstream(self) -> None:
        status, stage, reason, _, excerpt = smc.classify_compile_result(
            0,
            "",
            self.rate_mut,
            self.decls,
            killed_downstream_rel="CnLaw/Downstream.lean",
            downstream_output="CnLaw/Downstream.lean:42:2: error: omega could not prove the goal\n",
        )
        self.assertEqual(status, "KILLED")
        self.assertEqual(stage, "downstream")
        self.assertEqual(reason, "downstream_proof_rejected")
        self.assertIn("omega", excerpt)

    def test_classify_invalid_when_error_inside_mutated_def(self) -> None:
        out = f"/tmp/Mutant.lean:{self.rate_mut.line}:4: error: type mismatch\n"
        status, stage, reason, decls, _ = smc.classify_compile_result(
            1, out, self.rate_mut, self.decls
        )
        self.assertEqual(status, "INVALID")
        self.assertEqual(stage, "none")
        self.assertEqual(reason, "def_elaboration_or_syntax_error")
        self.assertEqual(decls, [])

    def test_classify_invalid_on_syntax_error_or_timeout(self) -> None:
        out = f"/tmp/Mutant.lean:{self.thm_line}:1: error: expected token\n"
        status, _, _, _, _ = smc.classify_compile_result(1, out, self.rate_mut, self.decls)
        self.assertEqual(status, "INVALID")

        status_t, _, reason_t, _, _ = smc.classify_compile_result(124, "timeout", self.rate_mut, self.decls)
        self.assertEqual(status_t, "INVALID")
        self.assertEqual(reason_t, "timeout")

    def test_classify_downstream_missing_olean_as_invalid_never_killed(self) -> None:
        status, stage, reason, _, _ = smc.classify_compile_result(
            0,
            "",
            self.rate_mut,
            self.decls,
            killed_downstream_rel="CnLaw/Downstream.lean",
            downstream_output=(
                "CnLaw/Downstream.lean:1:0: error: object file "
                "'/tmp/x/olean/CnLaw/Kernel/Basic.olean' of module CnLaw.Kernel.Basic does not exist\n"
            ),
        )
        self.assertEqual(status, "INVALID")
        self.assertEqual(stage, "none")
        self.assertEqual(reason, "downstream_syntax_or_elab_error")


class ReportSyncAndCheckTests(unittest.TestCase):
    def setUp(self) -> None:
        self.temp_dir = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.json_file = self.temp_dir / "benchmark.json"
        self.report_file = self.temp_dir / "semantic_mutation_benchmark.md"
        self.payload = _make_synthetic_payload()
        smc.write_benchmark_outputs(self.payload, json_path=self.json_file, report_path=self.report_file)
        self.enterContext(patch.object(smc, "OUT_JSON", self.json_file))
        self.enterContext(patch.object(smc, "OUT_REPORT", self.report_file))

    def _run_check(self, expected_rc: int, diagnostic: str = "") -> None:
        before = [
            (self.json_file.read_bytes(), self.json_file.stat().st_mtime_ns),
            (self.report_file.read_bytes(), self.report_file.stat().st_mtime_ns),
        ]
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()) as stderr:
            rc = smc.main(["--check"])
        self.assertEqual(rc, expected_rc, stderr.getvalue())
        if diagnostic:
            self.assertIn(diagnostic, stderr.getvalue())
        else:
            self.assertEqual(stderr.getvalue(), "")
        after = [
            (self.json_file.read_bytes(), self.json_file.stat().st_mtime_ns),
            (self.report_file.read_bytes(), self.report_file.stat().st_mtime_ns),
        ]
        self.assertEqual(after, before)

    def test_valid_synthetic_sync_passes_without_mutation(self) -> None:
        self._run_check(0)
        report_text = self.report_file.read_text(encoding="utf-8")
        self.assertIn("87.5%", report_text)  # 7/8 killed
        self.assertIn("social-01", report_text)  # survivor listed
        self.assertIn("跨模块下游拦截记录", report_text)

    def test_report_drift_encoding_and_newlines_rejected(self) -> None:
        orig = self.report_file.read_bytes()
        cases = (
            (orig.replace(b"87.5%", b"99.9%", 1), "out of sync"),
            (b"# truncated\n", "out of sync"),
            (b"\xef\xbb\xbf" + orig, "UTF-8 (no BOM)"),
            (orig.replace(b"\n", b"\r\n"), "LF line endings"),
            (orig[:-1], "trailing newline"),
            (b"\xff" + orig, "Invalid UTF-8"),
        )
        for sample, diag in cases:
            with self.subTest(diag=diag):
                self.report_file.write_bytes(sample)
                self._run_check(1, diag)

    def test_schema_and_aggregate_invariants_enforced(self) -> None:
        # 1. Wrong schema version
        bad = copy.deepcopy(self.payload)
        bad["schema_version"] = "wrong.v0"
        self.json_file.write_text(json.dumps(bad) + "\n", encoding="utf-8", newline="\n")
        self._run_check(1, "schema_version")

        # 2. Tampered kill_rate arithmetic
        bad = copy.deepcopy(self.payload)
        bad["summary"]["kill_rate"] = 0.5
        self.json_file.write_text(json.dumps(bad) + "\n", encoding="utf-8", newline="\n")
        self._run_check(1, "kill_rate")

        # 3. Missing one of the 8 departments
        bad = copy.deepcopy(self.payload)
        bad["modules"].pop()
        self.json_file.write_text(json.dumps(bad) + "\n", encoding="utf-8", newline="\n")
        self._run_check(1, "Department coverage mismatch")

        # 4. Duplicate mutant_id
        bad = copy.deepcopy(self.payload)
        bad["modules"][1]["mutants"][0]["mutant_id"] = bad["modules"][0]["mutants"][0]["mutant_id"]
        self.json_file.write_text(json.dumps(bad) + "\n", encoding="utf-8", newline="\n")
        self._run_check(1, "Duplicate mutant_id")

        # 5. Invalid JSON
        self.json_file.write_bytes(b"{not-json\n")
        self._run_check(1, "Invalid benchmark.json")


class CommittedBenchmarkSyncTests(unittest.TestCase):
    def test_committed_artifacts_exist_and_pass_check(self) -> None:
        self.assertTrue(smc.OUT_JSON.is_file(), f"Missing committed {smc.OUT_JSON}")
        self.assertTrue(smc.OUT_REPORT.is_file(), f"Missing committed {smc.OUT_REPORT}")
        errors = smc.check_committed_outputs()
        self.assertEqual(errors, [])


if __name__ == "__main__":
    unittest.main()
