## Company Law Art. 54 Timing of Establishing Inability to Pay Due Debts

Corpus source: `corpus/company_law.md` (Art. 54); the model is `CnLaw/Semantics/CivilCommercial/Company/CompanyAcceleratedCapitalTiming.lean`. Computational verification of the timing gate for establishing the company's inability to pay its due debts under two readings (12 public theorems including `timing_readings_disagree`); adds no `SEMANTIC_FAULTS` or amendment proposals. Neither reading is stated in the text; they are alternative hypotheses, with an open question to maintainers in claim Issue #1297.

| Statutory provision / verification purpose | Model symbols | Theorems |
|---|---|---|
| Strict reading: an effective ruling terminating enforcement is required, and the claim day is not earlier than the ruling's effective day; claims made before the ruling takes effect fail | `canClaimStrict`, `rulingEffectiveBy` | `canClaimStrict_iff`, `canClaimStrict_before`, `canClaimStrict_withoutRuling` |
| Substantive reading: the company's objective lack of capacity to pay must already be established, and the ruling is only one basis for that finding | `canClaimSubstantive`, `insolvencyEstablished` | `canClaimSubstantive_of_proven`, `canClaimSubstantive_of_ruling` |
| Relation between the readings: a ruling terminating enforcement effective no later than the claim day is treated as establishing insolvency, so whatever the strict reading allows the substantive reading also allows | `strict_implies_substantive` | `strict_implies_substantive` |
| A company with sufficient assets that merely refuses to pay (inability does not include unwillingness) may not be claimed against under either reading | `solvent_company` | `solvent_company` |
| Acceptance examples (ruling first, no ruling at claim time, solvent company) | `example1Gate`, `example2Gate` | `acceptance_example1`, `acceptance_example2_proven`, `acceptance_example2_unproven`, `acceptance_example3` |

**Scope boundaries:** Dates are integer day ordinals; the gate uses the verified effective day. The handling of applications to add an unmatured shareholder as an enforcement target, assets recovered after termination of enforcement, and the temporal effect for facts before 1 July 2024 are outside this module. Recovery amounts after the finding is established are computed in `CompanyAcceleratedCapital.lean`.

Both readings are hypotheses. Insufficient evidence does not establish solvency.
