# Repairing local model proposals with Lean counterexamples

[中文](../semantic-llm-repair.md) · [Script](../../scripts/semantic_llm_repair.py) · [Tests](../../scripts/tests/test_semantic_llm_repair.py) · [Semantic mutation testing](semantic-mutation-testing.md)

[Discussion #1739](https://github.com/lean-cn-law/lean-cn-law/discussions/1739) asks whether existing proofs catch changes to a rule's boundaries. This experiment asks the inverse question. Given a range of outputs, exactly which inputs qualify? It generates universal theorems for review and leaves existing definitions and proofs unchanged.

For example, assuming the other eligibility conditions hold, which credited service months give 10 days in the annual leave model? The model initially confused output 10 with input 10. Lean proved successively that the interval must include 120, exclude 119 and include 239. The fourth proposal passed.

```lean
theorem inverse_leave (x : Nat) :
    (10 ≤ bandDays x ∧ bandDays x ≤ 10) ↔ (120 ≤ x ∧ x ≤ 239) := by
  unfold bandDays
  (repeat' split) <;> omega
```

## Offline verification

Run from the root of a trusted checkout with the project's Python and Lean toolchains. Build the imports first. Replay reconstructs proofs from numeric proposals and checks module hashes, prompt digests, witnesses, theorems, axiom audits and totals. It never executes code from a report.

```sh
lake build CnLaw.Semantics.Social.LaborContract.AnnualLeaveTransfer \
  CnLaw.Semantics.CivilCommercial.Tort.PersonalInjuryYears \
  CnLaw.Semantics.CivilCommercial.ConsumerProtection.Fraud \
  CnLaw.Semantics.Social.Employment.Subsidy \
  CnLaw.Semantics.Social.LaborContract.Basic \
  CnLaw.Semantics.CivilCommercial.Company.ReservesWaterfall \
  CnLaw.Semantics.Procedural.LaborArbitration.Finality \
  CnLaw.Semantics.Criminal.Sentencing.FixedTermCombination
python scripts/semantic_llm_repair.py --list
python scripts/semantic_llm_repair.py --replay scripts/tests/fixtures/semantic_llm_dev.json
python scripts/semantic_llm_repair.py --replay scripts/tests/fixtures/semantic_llm_recovery.json
```

The four-round evaluation preserves unresolved tasks. This command should reproduce the recorded report and exit 1.

```sh
python scripts/semantic_llm_repair.py --replay scripts/tests/fixtures/semantic_llm_eval.json
```

## Local inference

Specify the port and model alias of a loopback Chat Completions server with JSON object output. The client connects only to `127.0.0.1` and reads no keys. Check that your server performs inference locally. The first request sends numeric observations and the question. Later requests can include the target definition stripped of comments, earlier structured proposals and counterexample feedback.

```sh
python scripts/semantic_llm_repair.py --live --port 18762 --model local-qwen --suite dev --rounds 4 > dev.json
python scripts/semantic_llm_repair.py --replay dev.json
```

- The two goal families describe the preimage of an output window and the inverse bound of a rounded function. The second requires `y ≤ f x ↔ c * y ≤ a * x + b` for all natural `x, y`. The model supplies only integer parameters or `null` for an unbounded interval. The script fixes proof strategies and module names.
- Use 1 to 6 rounds per task, default 4. Duplicate and malformed proposals consume the budget. Each request asks for at most 128 output tokens, with a 32 KiB response limit and 45-second socket timeout. Each Lean invocation has a 60-second timeout.
- If `omega` fails, the search covers inputs 0 through 40000 for windows or 0 through 256 for rounding. Only a concrete counterexample proved with `decide` counts as a refutation. Every accepted counterexample and theorem passes separate checks and axiom audits against the imported module and the current source. An empty search yields `unresolved` and implies nothing about the truth of the claim.
- Exit 0 means all tasks were proved. Exit 1 indicates budget exhaustion or infrastructure problems, reported as `exhausted` or `inconclusive`. Exit 2 indicates invalid arguments, preflight or replay mismatch. Reports omit raw conversations and retain only the category of malformed responses. Replay checks consistency and proofs but cannot authenticate model identity.

## One local experiment

Base `e5283db6`, Lean 4.36.0, llama.cpp b13171 CPU, Qwen2.5-Coder-1.5B-Instruct Q4_K_M (alias `local-qwen`, weights SHA-256 `cc324af070c2ecbfd324a30884d2f951a7ff756aba85cb811a6ec436933bb046`), temperature 0. Each row records a separate run. No first attempt passed.

| Cohort | Round limit | Requests | Proved | Proved after a checked refutation |
|---|---:|---:|---:|---:|
| Development, 3 tasks | 4 | 8 | 3 | 3 |
| Fixed-policy evaluation, 5 other tasks | 4 | 19 | 2 | 2 |
| Same 5 tasks after inspecting failures | 6 | 23 | 5 | 4 |

The four-round evaluation left `term`, `reserve` and `arbitration` open. Rounds five and six added shorter context, format examples and boundary hints. The rerun solved `arbitration` after format errors alone. The two runs also produced different proposals. The rerun is a development result. The experiment cannot isolate the contribution of counterexample feedback.

These claims cover only selected natural-number functions and two goal families. Generated theorems can overlap existing proofs. Independent review against statutory sources remains necessary to detect missing legal conditions shared by the model and its proofs.
