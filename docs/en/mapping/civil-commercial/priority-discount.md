# Construction Price Priority: Exercise by an Agreed Discount

## Task and model

- Board item: [340259904](https://github.com/orgs/lean-cn-law/projects/1/views/1?pane=issue&itemId=340259904)
- Branch: `feat/construction-priority-interpretation`
- Baseline: `1e9ac5401196910fbbfefbfcd7d756d805a5a406`
- Module: [PriorityDiscount.lean](../../../../CnLaw/Semantics/CivilCommercial/Contracts/PriorityDiscount.lean)
- Namespace: `CnLaw.Semantics.PriorityDiscount`

This module examines the conditions under Article 18 of
Judicial Interpretation No. 12 of 2026 for supporting a
contractor's assertion that construction price priority
has already been exercised through a discount agreement
concluded with the employer.

It does not duplicate Article 17's identification of the
construction project and relevant price amount, recalculate
priority rankings or distributions, or determine the general
exercise period.

It does not establish or deny other methods of exercise.

## 1. Sources and editions

| Source | Edition | Effective date | Source declaration |
|---|---|---|---|
| Judicial Interpretation No. 12 of 2026, Art. 18 | 2026-03-17 | 2026-06-30 | `art18Source` |
| Same interpretation, Art. 23(1) | 2026-03-17 | 2026-06-30 | `art23p1Source` |
| Same interpretation, Art. 23(2) | 2026-03-17 | 2026-06-30 | `art23p2Source` |
| Same interpretation, Art. 23(3) | 2026-03-17 | 2026-06-30 | `art23p3Source` |
| Civil Code, Art. 807 | 2020-05-28 | 2021-01-01 | `art807Source` |
| Judicial Interpretation No. 25 of 2020, Art. 35 | 2020-12-25 | 2021-01-01 | `interp1Art35Source` |
| Same interpretation, Art. 38 | 2020-12-25 | 2021-01-01 | `interp1Art38Source` |
| Same interpretation, Art. 39 | 2020-12-25 | 2021-01-01 | `interp1Art39Source` |

Official sources:

- [Supreme People's Court: Construction Contract Interpretation II](https://www.court.gov.cn/zixun/xiangqing/504221.html)
- [Civil Code of the People's Republic of China](https://ipc.court.gov.cn/zh-cn/news/view-371.html)
- [Supreme People's Court: Construction Contract Interpretation I](https://www.court.gov.cn/zixun/xiangqing/282111.html)

Interpretation II was adopted on 17 March 2026,
promulgated on 29 June 2026, and became effective
on 30 June 2026.

The edition follows the adoption date recorded in the
repository corpus. Edition, promulgation, and effectiveness
must not be conflated.

The Civil Code uses the registered identifier `cn_03_001`.

The judicial interpretations use the following pending
source identifiers:

- `construction_contract_interp2`
- `construction_contract_interp1`

These corpus keys are not registered national-library
identifiers. They do not establish an independent Norm
location or semantic agreement result.

## 2. Scenarios, sources, boundaries and theorems

| Scenario | Source | Model and boundary | Theorem navigation |
|---|---|---|---|
| S1: All four conditions established | Art. 18 | `assess`, `conditionsEvidence`; established claimant, agreement and applicability | `art18_all_conditions_support` |
| S1: Missing or refuted quality condition | Art. 18(1); Interpretation I, Arts. 38–39 | `conditionEvidence`; completion is not an additional requirement | `every_condition_required` |
| S1: Project unsuitable for discount | Art. 18(2); Civil Code Art. 807 | Discountability is distinct from combined discount-or-auction suitability | `every_condition_required` |
| S1: No demand, payment made, or deadline not elapsed | Art. 18(3) | `overdueAfterDemandEvidence` | `no_contractor_demand_fails_condition`, `payment_within_deadline_fails_condition` |
| S1: Discount amount not substantially equivalent | Art. 18(4) | `valueEvidence`; no numerical tolerance | `missing_or_refuted_condition_cannot_support` |
| S2: Demand and payment cutoff | Art. 18(3) | `demandTiming`; payment is still permitted at the inclusive cutoff | `demand_timing_true_iff`, `demand_deadline_itself_not_elapsed` |
| S2: Value at discount versus another time | Art. 18(4) | `valueEvidence`; valuation reference time, not report issuance date | `value_at_discount_uses_external_finding`, `value_at_other_time_unknown` |
| S2: Missing evidence or inconsistent chronology | Art. 18 | Unknown evidence is distinct from refuted facts | `missing_demand_deadline_unknown`, `demand_inconsistent_chronology_unknown`, `missing_valuation_time_unknown` |
| S2: Transitional applicability | Art. 23 | `temporalScope`; newly accepted first-instance cases, including 30 June 2026 | `art23_valid_acceptance`, `art23_invalid_acceptance`, `art23_not_new_first_instance` |
| Other exercise methods | Civil Code Art. 807 | An auction request is outside this assessment, not a denial of priority | `auction_outside_discount_assessment` |

All theorem names belong to the namespace
`CnLaw.Semantics.PriorityDiscount`.

## 3. Source, interpretation and actual model binding

`discountModel.expected` directly uses `assess`.

The theorem `bound_model_is_actual_assessment` fixes
this association.

`art18Reading` records literal and systematic interpretation,
supporting provisions, modelling assumptions, and external
factual findings.

`temporalModel.expected` directly uses `temporalScope`.
Its actual result enters `scopeEvidence` and controls
the final assessment.

Substantive decisions, representation types, and intermediate
legal functions are covered by `legal_model` associations.

Only the general three-valued evidence conjunction and its
logical specification are classified as `legal_auxiliary`.

Substantive legal requirements and effects are not classified
as auxiliary computations.

### Non-action statutory enumeration

`DiscountCondition` is marked `legal_non_action`.

| Statutory condition | Typed representation |
|---|---|
| Qualified construction quality | `qualifiedQuality` |
| Construction project capable of discount | `discountableProject` |
| Overdue payment, demand, and continued non-payment upon expiry of the reasonable period | `overdueAfterDemand` |
| Substantial equivalence to the actual construction value at discount | `substantialValueEquivalence` |

`conditionMapping` uses the original Chinese expressions
from Article 18 and proves nonempty entries, distinct
terms and values, and complete coverage of
`conditionList.expected`.

`conditionsEvidence` traverses that actual condition list
and evaluates each condition through `conditionEvidence`.

### Statutory action enumeration

`ExerciseRoute` is marked `legal_action`.

| Express route under Art. 807 | Local representation | Shared action component |
|---|---|---|
| Agreed discount of the construction project with the employer | `agreementDiscount` | `conclude` |
| Request for the people's court to auction the project according to law | `courtAuctionRequest` | `request` |

`routeMapping` binds the original statutory expressions.

`routeActionAdapter` is the unique local shared-action
adapter and uses the same versioned source as the mapping.

Shared action components represent abstract concepts.
They do not replace the particular legal meaning of
an agreed discount or a request for judicial auction.

Demand for payment is an antecedent act, not a third
construction-realization route in this enumeration.

The two express routes do not exclude other legally
available methods of exercising priority.

## 4. Evidence and legal effects

The model returns:

`(applicability, Article 18 support conditions)`

| Result | Meaning |
|---|---|
| `(some true, some true)` | Article 18 support conditions are established |
| `(some true, some false)` | At least one relevant condition is refuted |
| `(some true, none)` | Evidence is insufficient |
| `(some false, none)` | Outside the scope of this assessment |
| `(none, none)` | Applicability is undetermined |

A known negative fact is not erased by missing evidence
concerning a different condition.

Unknown evidence is not a refuted fact.

The model does not allocate burdens of proof or directly
convert missing evidence into a judicial decision rejecting
a claim.

Failure to establish Article 18 conditions does not
necessarily extinguish construction price priority or
invalidate another method of exercise.

## 5. Timing and valuation boundaries

The acceptance date uses the shared Gregorian `Ymd` type
and its validity check.

Missing or invalid dates do not default to the current
interpretation.

Demand, the last permitted payment instant, and discount
time use one ordered integer time coordinate with sufficient
precision.

The reasonable period and its legally applicable cutoff
must be determined externally.

No uniform reasonable period or fixed number of days
is imposed.

The discount instant must be strictly later than the last
permitted payment instant for this timing condition to hold.

Where events occur on the same day or the closing instant
is disputed, the evidence must provide sufficient temporal
precision. Otherwise the matter remains undetermined.

Inconsistent or missing chronology cannot establish
completion of the demand procedure.

Substantial equivalence between the discount amount and
actual construction value is an external factual and legal
finding.

The model imposes no fixed monetary difference, percentage,
or valuation formula.

The valuation reference time is the time as of which the
construction is valued, not the date when a valuation
report was issued.

A later report retrospectively assessing value at the
discount time is not excluded.

Evidence of value at another time cannot directly substitute
for value at discount.

If such evidence has been lawfully used to establish value
as of the discount time, the resulting assessment can be
supplied using the discount time as its reference time.

## 6. Non-vacuous counterexamples

Anonymous Lean `example` declarations contain synthetic
fact patterns covering:

- A positive case satisfying all four requirements.
- Separately missing or refuted quality, discountability,
  overdue payment, demand, continued non-payment at the
  deadline, and substantial equivalence.
- Missing or refuted claimant and agreement facts.
- Discount before demand, at demand, at the payment cutoff,
  and after the cutoff.
- Valuation at, before, or after discount, and unknown
  valuation reference time.
- Missing demand timing and inconsistent chronology.
- Acceptance on 29 June, 30 June, and 1 July 2026.
- Cases outside newly accepted first-instance proceedings,
  unknown proceeding status, invalid dates and missing dates.
- Auction requests outside this assessment.
- Established unqualified quality together with unknown
  valuation evidence.

Synthetic coordinates such as 10, 20 and 21 do not
represent legally prescribed numbers of days.

These counterexamples establish distinctions within the
model, not a classification of defects in legislation.

## 7. Cross-provision and existing-model boundaries

Civil Code Article 807 provides the statutory basis for
agreed discount and requests for judicial auction.

Interpretation I, Articles 35, 38 and 39 provide context
concerning eligible contractors and qualified construction.

Completion of construction is not an additional condition
in this model.

The existing `ConstructionPricePriority` module addresses
other priority issues.

Its combined discount-or-auction suitability, approximate
exercise period, and priority distributions do not replace
the Article 18 assessment.

The general exercise period and restrictions on waiver under
Interpretation I, Articles 41 and 42 remain subject to
separate assessment.

Article 23(3) of Interpretation II addresses inconsistencies
with previously issued judicial interpretations. It does
not repeal all earlier interpretations.

This module does not undertake a comprehensive conflict
analysis beyond Article 18.

## 8. Cases and review status

The [six accompanying typical cases released by the Supreme People's Court on 29 June 2026](https://www.court.gov.cn/zixun/xiangqing/504211.html)
were checked.

No case directly addressing all four Article 18 conditions
for exercise through a discount agreement was identified.

A case concerning compensation for construction value
does not directly establish exercise of construction price
priority through a discount agreement.

Reasonable periods and substantial equivalence remain open
legal standards requiring individual assessment.

Their openness is not classified as a legislative defect.

The author checked the official provisions, publicly
available interfaces at the pinned baseline, and bilingual
semantic correspondence.

The delivery environment lacks the full repository checkout
and the Lean toolchain.

An independent Python semantic mirror was executed for
729 three-valued combinations and 36 scenario checks.
These results do not establish Lean compilation, kernel
verification or architecture conformance.

The target build, public-theorem axiom audit, architecture
gate, independent Norm agreement check and non-author
review remain outstanding.

No legal adoption or independent review convergence is
claimed.
