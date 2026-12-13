# Construction Price Priority: Commencement Date

## 1. Task and Scope

- Task: JG21.
- PR: [1997](https://github.com/lean-cn-law/lean-cn-law/pull/1997)
- Branch: `feat/construction-priority-proceeds-time`
- Baseline: `1e9ac5401196910fbbfefbfcd7d756d805a5a406`
- Module: [PriorityDueDate.lean](../../../../CnLaw/Semantics/CivilCommercial/Contracts/PriorityDueDate.lean)
- Namespace: `CnLaw.Semantics.PriorityDueDate`

This module formalizes the two commencement-date rules
in Article 21 of Judicial Interpretation No. 12 of 2026.

It does not duplicate Article 17 on project and amount
identification, Article 18 on agreed discount realization,
Article 19 on assignee review, or Article 20 on substitute
proceeds.

It does not calculate priority ranking, allocation, period
length, expiration dates, or the overall establishment
or extinction of the construction price priority right.

## 2. Sources and Editions

| Source | Edition | Effective date | Declaration |
|---|---|---|---|
| Interpretation II, Art. 21(1) | 2026-03-17 | 2026-06-30 | `art21p1Source` |
| Interpretation II, Art. 21(2) | 2026-03-17 | 2026-06-30 | `art21p2Source` |
| Interpretation II, Art. 23(1) | 2026-03-17 | 2026-06-30 | `art23p1Source` |
| Interpretation II, Art. 23(2) | 2026-03-17 | 2026-06-30 | `art23p2Source` |
| Interpretation II, Art. 23(3) | 2026-03-17 | 2026-06-30 | `art23p3Source` |
| Civil Code, Art. 807 | 2020-05-28 | 2021-01-01 | `art807Source` |
| Interpretation I, Art. 41 | 2020-12-25 | 2021-01-01 | `interp1Art41Source` |

Official sources:

- [SPC Construction Contract Interpretation II](https://www.court.gov.cn/zixun/xiangqing/504221.html)
- [SPC Construction Contract Interpretation I](https://www.court.gov.cn/zixun/xiangqing/282111.html)
- [Civil Code of the People's Republic of China](https://www.court.gov.cn/zixun/xiangqing/233181.html)

Interpretation II was adopted on 17 March 2026,
published on 29 June 2026, and became effective
on 30 June 2026.

The edition dates follow the corpus manifest at the
specified repository baseline.

Edition, publication, and effective dates are distinct.

The Civil Code uses the registered identifier `cn_03_001`.

The judicial interpretations use pending identifiers:

- `construction_contract_interp2`
- `construction_contract_interp1`

Neither interpretation was found as a registered
instrument in the national-law index at the baseline.

Corpus identifiers are not national-law registration
identifiers. Pending sources do not establish an
independent Norm match or verification result.

## 3. Scenarios and Theorem Navigation

| Scenario | Source | Boundary | Theorem |
|---|---|---|---|
| S1: consensual change for objective reasons | Art. 21(1) | Actual revised payment date | `art21p1_support` |
| S1: unilateral notice without mutual agreement | Art. 21(1) | Special support conditions not met | `art21p1_unilateral_change` |
| S1: objective cause refuted | Art. 21(1) | Special conditions not met | `art21p1_no_objective_cause` |
| S1: objective cause unverified | Art. 21(1) | Unknown | `art21p1_unknown_cause` |
| S1: agreement unverified | Art. 21(1) | Unknown | `art21p1_unknown_agreement` |
| S1: corresponding claim absent | Art. 21(1) | No automatic date selection | `art21p1_no_claim` |
| S1: invalid revised date | Art. 21(1) | Invalid-date reason | `art21p1_invalid_changed_date` |
| S1: identical original and revised dates | Art. 21(1) | No actual date change demonstrated | `art21p1_same_date_not_changed` |
| S2: original date absent or unclear | Art. 21(2) | Common settlement branch | `art21p2_branch` |
| S2: payment date expressly agreed in settlement | Art. 21(2) | Agreed payment date | `art21p2_support` |
| S2: signature date changed | Art. 21(2) | Commencement date unchanged | `settlement_signature_irrelevant` |
| S2: no explicit payment date | Art. 21(2) | Special conditions not met | `art21p2_no_explicit_date` |
| S2: date unavailable | Art. 21(2) | Unknown | `art21p2_missing_date` |
| S2: invalid payment date | Art. 21(2) | Invalid-date reason | `art21p2_invalid_date` |
| S2: agreement unverified | Art. 21(2) | Unknown | `art21p2_unknown_agreement` |
| S2: corresponding claim absent | Art. 21(2) | No automatic date selection | `art21p2_no_claim` |
| Original contractual state unverified | Art. 21 | No presumption of absent agreement | `unknown_original_term_no_default` |
| Contractor status refuted | Art. 21 | No support under this article | `refuted_contractor_no_support` |
| Valid acceptance date | Art. 23 | Effective-date comparison | `art23_valid_acceptance` |
| Invalid acceptance date | Art. 23 | Invalid-date reason | `art23_invalid_acceptance` |
| Missing acceptance date | Art. 23 | Unknown | `art23_missing_acceptance` |
| Not a newly accepted first-instance case | Art. 23 | Outside scope | `art23_not_new_first_instance` |
| Inapplicable or uncertain temporal scope | Art. 23 | No merits date determination | `outside_scope_no_start`, `unknown_scope_no_start` |

## 4. Source-Bound Legal Models

### 4.1 Original Contractual State

`OriginalTerm` is a non-action legal representation
marked with `legal_model` and `legal_non_action`.

| Source expression | Representation |
|---|---|
| Payment date agreed in the construction contract | `specified` |
| Payment date not agreed | `notAgreed` |
| Agreement unclear | `unclear` |

`originalTermModel` contains the enumerated values.

`originalTermMapping` associates each value with
its exact Chinese source expression.

Expressions from Article 21(2) are supplied through
the same-instrument, same-edition supporting source.

The actual `assessWithinScope` function uses the
represented contractual state to select the applicable
paragraph.

An unverified original contractual state is represented
by `none : Option OriginalTerm`.

It is not a fourth statutory contractual category.

### 4.2 Legal Actions

`DueDateAction` represents the specific actions
expressed in the two paragraphs.

| Local action | Shared action components | Evidence field |
|---|---|---|
| `negotiateChange` | `conclude`, `change` | `changedByAgreement` |
| `specifyInSettlement` | `conclude` | `settlementDateAgreed` |
| `claimChangedStart` | `request` | `claimChangedStart` |
| `claimSettlementStart` | `request` | `claimSettlementStart` |

`actionMapping` preserves the exact Chinese source
expressions for these actions.

`actionAdapter` is the unique source-bound adapter
to the shared action vocabulary for this local type.

Shared action components do not substitute for the
specific statutory requirements.

`actionEvidence` connects each action to actual
case evidence.

Both `changedEvidence` and `settlementEvidence`
use this bridge in their executable judgments.

### 4.3 Actual LegalModel Bindings

- `temporalModel`: Article 23 applicability.
- `startDateModel`: integrated Article 21 determination.
- `originalTermModel`: enumerated contractual states.
- `actionModel`: enumerated specific actions.
- `actionAdapter`: shared action adaptation.

`startDateModel.expected` directly uses `assess`.

Article 21(2) is an explicit supporting source
within the integrated model and supplies an
independent executable branch.

The implementation does not register several
same-shaped bindings for the same integrated judgment.

## 5. Evidence and Legal Effects

`Option Bool` represents evidence status:

- `some true`: positively established.
- `some false`: negatively established.
- `none`: unverified or unresolved.

An objective cause includes the established relation
between the cause and the change of payment date.

An extension of the construction period is an example,
not an exhaustive list of objective causes.

Unilateral notice does not itself establish consensual
modification.

The existence of a settlement agreement does not itself
establish an expressly agreed payment date.

Both paths require the contractor's corresponding
commencement-date claim.

A general assertion of construction price priority
does not automatically establish either specific claim.

The result type is:

`TimeOutcome Bool × Option (TimeOutcome (Option Ymd))`

| Result | Meaning |
|---|---|
| `(determined true, some (determined (some d)))` | Support for commencement on date d |
| `(determined true, some (determined none))` | Special support conditions not met |
| `(determined true, some (unknown r))` | Commencement date unresolved |
| `(determined false, none)` | Outside Interpretation II's scope |
| `(unknown r, none)` | Applicability unresolved |

`determined none` does not mean that the entire
underlying claim must be dismissed.

An established negative condition prevents positive
support under this particular rule.

Otherwise, missing evidence remains unknown.

The model does not allocate burdens of proof or decide
the procedural consequences of insufficient evidence.

## 6. Calendar and Temporal Boundaries

Substantive candidate payment dates and acceptance
dates use the shared `CnLaw.TimePeriod.Ymd`.

`Ymd.valid` verifies Gregorian date validity.

`Ymd.toDay` compares valid acceptance dates
with the effective-date boundary.

The effective date, 30 June 2026, is included.

Court acceptance is distinct from filing, contract
execution, settlement execution, and judgment.

Under Article 21(1):

- The actual revised payment date is selected.
- No mandatory postponement direction is imposed.
- Equal original and revised dates do not demonstrate
  an actual change.
- Missing original or revised dates remain unknown.

Under Article 21(2):

- The expressly agreed settlement payment date is used.
- The settlement signature date is not a substitute.
- The objective-cause requirement of paragraph 1
  is not imported.
- Missing date information differs from an established
  absence of an explicit agreement.
- Invalid dates do not produce determined commencement.

The signature date itself is not a date-selection input.

Formation, validity, and relevant legal effects of the
agreement remain external legal findings.

No automatic fallback to the original contractual date,
completion date, acceptance date, signature date,
or filing date is introduced.

## 7. Non-Vacuous Counterexamples

All examples are synthetic case facts, not actual
court judgments.

### JG21-S1

The original payment date is 1 July 2026.
The parties consensually change it to 1 August 2026
for an established objective cause.

| Variation | Expected outcome |
|---|---|
| All conditions established | 1 August |
| Mutual agreement refuted | Special conditions not met |
| Mutual agreement unverified | Unknown |
| Objective cause refuted | Special conditions not met |
| Objective cause unverified | Unknown |
| Corresponding claim absent | No positive support |
| Corresponding claim unverified | Unknown |
| Revised date missing | Unknown |
| 32 August | Invalid date |
| Revised date remains 1 July | Actual change not demonstrated |
| Consensual change to 30 June | Not excluded merely for being earlier |

The last comparison proves that the model does not
impose an additional postponement-only restriction.

It does not establish that every arrangement for
earlier payment has the required legal effect.

### JG21-S2

A settlement agreement is signed on 1 September 2026
and expressly specifies payment on 1 October 2026.

| Variation | Expected outcome |
|---|---|
| Original contract omits payment date | 1 October |
| Original contractual date unclear | 1 October |
| Original contractual state unverified | Unknown |
| Signature moved to 2 September | Still 1 October |
| Signature date unavailable | No automatic change |
| Explicit settlement date absent | Special conditions not met |
| Settlement agreement unverified | Unknown |
| Payment date unavailable | Unknown |
| 29 February 2026 | Invalid date |
| Corresponding claim absent | No positive support |
| Objective cause refuted | Paragraph 2 remains available |
| Original contract specifies payment date | No automatic paragraph 2 result |

### Temporal and Contractor Boundaries

- 29 June 2026: outside Interpretation II's scope.
- 30 June 2026: within its scope.
- Missing acceptance date: unknown.
- 31 June 2026: invalid date.
- First-instance acceptance status unknown: unknown.
- Established absence of a newly accepted first-instance
  case: outside scope.
- Unverified contractor status differs from refuted status.

## 8. Related Provisions and Open Interpretive Questions

Civil Code Article 807 provides the substantive
foundation of construction price priority.

Interpretation I Article 41 establishes the general
exercise-period framework and its payment-date basis.

This module addresses only the special commencement-date
paths expressly provided in Interpretation II Article 21.

The existing `ConstructionPricePriority` module uses
a 540-day arithmetic approximation for period length.

This module does not invoke that approximation, modify
the existing module, or treat it as exact calendar-month
arithmetic.

Article 23(3) does not imply wholesale repeal of all
earlier judicial interpretations.

Questions retained for legal review include:

1. How objective causes and their relation to a payment
   date modification should be established.
2. Whether an earlier exercise period already expired,
   whether third-party interests are affected, and
   whether statutory periods are being circumvented.
3. How conditional or installment-based payment
   arrangements should be resolved into particular dates.
4. Whether other reliable evidence can establish an
   actual date modification when the original concrete
   date is unavailable to the model.

The fourth issue is treated as an evidence-granularity
limitation. Missing the original date produces an
unknown result rather than a substantive legal denial.

The model does not require the objective cause to
be attributable to the employer.

It does not import the first paragraph's objective-cause
condition into the second paragraph.

It does not prescribe a particular form of settlement
agreement.

These questions remain subject to external assessment.

No additional default commencement date, legislative
defect finding, or interpretive conflict is asserted.

## 9. Official Cases

Reviewed:

[Six accompanying SPC typical cases, 29 June 2026](https://www.court.gov.cn/zixun/xiangqing/504211.html).

No accompanying case directly illustrating the two
Article 21 commencement-date rules was identified.

The quality-guarantee retention repayment case concerns
a different legal issue and is not a direct witness
for Article 21.

No related case is represented as a direct Article 21
judicial precedent.

## 10. Verification and Review Status

Author-side source checks covered:

- Official text, paragraph numbers, and editions.
- AGENTS.md at the specified baseline.
- LegalModel, EnumerationMapping, and attributes.
- Shared ActionVocabulary.
- Shared TimePeriod.Ymd and TimeOutcome.
- Existing ConstructionPricePriority.
- Public implementation in PR #1978.
- Public Discovery and Conformance implementations.

Independent Python semantic checks actually executed:

- 108 combinations of three-valued gates with
  three and four conditions.
- Four acceptance-date boundary checks.

These checks do not establish Lean compilation,
kernel proof validity, or full execution of the
module's Lean scenarios.

The current environment lacks the complete repository
and the Lean/Lake toolchain.

Outstanding verification:

- Target-module build.
- Axiom audit for all public theorems.
- Incremental architectural conformance.
- Independent Norm discovery and generation checks.
- Full repository verification.
- Independent non-author review.

This is an author-side source candidate, not an
independently converged or legally adopted result.
