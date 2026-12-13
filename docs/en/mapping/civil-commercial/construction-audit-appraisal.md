# Construction Price: Audit, Fiscal Review and Judicial Appraisal

## 1. Task and Scope

- Task: JG13.
- PR: [2004](https://github.com/lean-cn-law/lean-cn-law/pull/2004)
- Branch: `feat/construction-settlement-rules`
- Baseline: `f9dcd6bc908a8b45fbc9f2315cadbc388396db5b`
- Module: [ConstructionAuditAppraisal.lean](../../../../CnLaw/Semantics/CivilCommercial/Contracts/ConstructionAuditAppraisal.lean)
- Namespace: `CnLaw.Semantics.ConstructionAuditAppraisal`

This module models Article 13 of SPC Judicial
Interpretation No. 12 of 2026 and the temporal
application boundary under Article 23.

It does not duplicate the proportional pricing rule
under Article 10, the reference rules under Article 11,
the compensation agreements under Article 12, or
the quality retention rules under Article 14.

It does not determine the final construction price,
the ultimate acceptance of appraisal opinions, or
the final disposition of substantive claims.

Failure to trigger a special rule is not equivalent
to losing the underlying civil action.

## 2. Sources and Editions

| Provision | Edition | Effective date | Declaration |
|---|---|---|---|
| Interpretation II, Art. 13(1) | 2026-03-17 | 2026-06-30 | `art13p1Source` |
| Interpretation II, Art. 13(2) | Same | Same | `art13p2Source` |
| Interpretation II, Art. 13(3) | Same | Same | `art13p3Source` |
| Interpretation II, Art. 23(1) | Same | Same | `art23p1Source` |
| Interpretation II, Art. 23(2) | Same | Same | `art23p2Source` |
| Interpretation II, Art. 23(3) | Same | Same | `art23p3Source` |
| Civil Code, Art. 202 | 2020-05-28 | 2021-01-01 | `art202Source` |
| Civil Code, Art. 203(1) | Same | Same | `art203p1Source` |
| Civil Code, Art. 509(1) | Same | Same | `art509p1Source` |
| Civil Code, Art. 795 | Same | Same | `art795Source` |
| Civil Code, Art. 799(1) | Same | Same | `art799p1Source` |
| Interpretation I, Art. 28 | 2020-12-25 | 2021-01-01 | `interp1Art28Source` |
| Interpretation I, Art. 29 | Same | Same | `interp1Art29Source` |
| Interpretation I, Art. 32(1) | Same | Same | `interp1Art32p1Source` |
| Interpretation I, Art. 33 | Same | Same | `interp1Art33Source` |

Official sources:

- [SPC Construction Contract Interpretation II](https://www.court.gov.cn/zixun/xiangqing/504221.html)
- [SPC Construction Contract Interpretation I](https://www.court.gov.cn/zixun/xiangqing/282111.html)
- [Civil Code of the People's Republic of China](https://www.court.gov.cn/zixun/xiangqing/233181.html)
- [SPC accompanying typical cases](https://www.court.gov.cn/zixun/xiangqing/504211.html)

Interpretation II was adopted on 17 March 2026,
published on 29 June 2026, and became effective
on 30 June 2026.

The adoption, edition and effective dates are
distinguished according to the official publication
and the baseline corpus manifest.

The Civil Code uses the registered identifier
`cn_03_001`.

The judicial interpretations use pending identifiers:

- `construction_contract_interp2`
- `construction_contract_interp1`

A read-only check of the baseline
`reports/national_300_skeleton_index.json`
did not find either interpretation identifier.

A corpus manifest key is not a registered national
statute identifier.

No independent Norm extraction match is claimed
for these pending sources.

## 3. Scenarios and Theorem Navigation

| Scenario | Source | Boundary | Theorem |
|---|---|---|---|
| S1: Delay not attributable to contractor | Art. 13(1) | Independent permission path | `art13p1_delay_support` |
| S1: Evidenced manifest inconsistency | Same | No concurrent delay requirement | `art13p1_mismatch_support` |
| S1: Complete conditions | Same | Alternative grounds | `art13p1_support_iff` |
| S1: No appraisal application | Same | No automatic permission | `art13p1_no_application` |
| S1: Application unverified | Same | Unknown result | `art13p1_unknown_application` |
| S1: Contractor-caused delay only | Same | Special permission rule not triggered | `art13p1_contractor_cause_only` |
| S1: Cause unverified | Same | No presumed attribution | `art13p1_unknown_cause` |
| S2: Agreed deadline | Art. 13(2) | Apply agreed date | `agreed_deadline_controls` |
| S2: Independent agreed deadline | Same | No mechanical court ceiling | `agreed_deadline_independent` |
| S2: Missing agreed date | Same | No automatic fallback | `missing_agreed_deadline_no_fallback` |
| S2: Deadline agreement unverified | Same | No presumed absence | `unknown_deadline_agreement_no_default` |
| S2: Calendar-year ceiling | Same | Corresponding-day calculation | `court_ceiling_calendar_year` |
| S2: Court date within ceiling | Same | Accept candidate | `court_deadline_within_ceiling` |
| S2: Court date exceeds ceiling | Same | Reject candidate without truncation | `court_deadline_over_ceiling` |
| S2: Submission date missing | Same | Unknown | `court_deadline_requires_submission_date` |
| S2: Invalid candidate date | Same | Invalid-date reason | `court_deadline_invalid_candidate` |
| S2: Ceiling exceeded before date selection | Art. 13(1–2) | Ceiling establishes delay | `overdue_beyond_ceiling_without_selected_date` |
| S2: Ceiling not exceeded | Same | Timeliness not established | `within_ceiling_not_proof_of_timeliness` |
| S2: No basis agreement and employer request | Art. 13(3) | Reject specific request | `art13p3_rejection_iff` |
| S2: No employer request | Same | Special rule not triggered | `art13p3_no_request` |
| S2: Basis agreement unverified | Same | Unknown | `art13p3_unknown_agreement` |
| S2: Deadline independence | Same | No delay prerequisite | `employer_request_independent_of_deadline` |
| S2: Alternative agreed basis | Same | No presumed absence of both bases | `other_basis_agreement_not_no_agreement` |
| S2: Open judicial factors | Art. 13(2) | Preserve additional considerations | `court_factors_preserved` |
| Valid acceptance date | Art. 23 | Effective-date comparison | `art23_valid_acceptance` |
| Invalid acceptance date | Same | Invalid-date reason | `art23_invalid_acceptance` |
| Missing acceptance date | Same | Unverified fact | `art23_missing_acceptance` |
| Not a newly accepted first-instance case | Same | Outside temporal scope | `art23_not_first_instance` |
| Outside or unknown temporal scope | Same | No Article 13 assessment | `outside_scope_no_assessment`, `unknown_scope_no_assessment` |

## 4. Enumerations and Actual Model Bindings

### 4.1 Settlement Bases

`PriceBasis` is a non-action legal object type.

| Source expression | Typed representation |
|---|---|
| 审计机关的审计结果 | `audit` |
| 财政评审机构的评审结论 | `fiscalReview` |

`priceBasisModel` records the enumerated objects.

`priceBasisMapping` maps each exact statutory
expression to its corresponding value.

`basisAgreed` connects the typed basis to the
actual appraisal decision.

The model does not exclude contracts that specify
both bases.

### 4.2 Judicial Assessment Factors

`CourtFactor` is a non-action legal factor type.

| Source expression | Typed representation |
|---|---|
| 工程规模 | `scale` |
| 工程造价金额 | `costAmount` |
| 复杂程度 | `complexity` |

`courtFactorModel` and `courtFactorMapping` represent
the expressly listed factors.

The statutory enumeration remains open.
Additional considerations are retained in
`otherFactors`.

`assessWithinScope` preserves both the enumerated
and additional factors in the court-determined
deadline branch.

No fixed scoring formula or mandatory weight is
invented.

`courtDetermined` represents an external judicial
finding, rather than an automated appraisal of
project complexity or price.

### 4.3 Legal Actions

| Specific action | Shared action | Actual evidence |
|---|---|---|
| `applyAppraisal` | `request` | `contractorApplication` |
| `requestPriceByReport` | `request` | `employerRequest` |
| `determineDeadline` | `decide` | `courtDetermined` |

`AuditAction` is a specific legal action type.

`actionMapping` binds each action to the relevant
source expression.

`actionAdapter` provides one shared action adapter.

`actionEvidence` connects these actions to the
actual case facts.

The contractor's appraisal application and the
employer's price determination request share an
abstract request concept, but their legal objects,
actors and effects remain distinct.

Contractual arrangements, report status and
submission dates are represented as legal facts,
rather than an invented additional action list.

### 4.4 Actual Legal Models

- `temporalModel`: Article 23 applicability.
- `deadlineModel`: Article 13(2) deadline assessment.
- `settlementModel`: combined Article 13(1) and 13(3)
  assessment.
- `priceBasisModel`: enumerated settlement bases.
- `courtFactorModel`: enumerated judicial factors.
- `actionModel`: specific legal actions.
- `actionAdapter`: shared action adaptation.

The two substantive effects under paragraphs 1 and 3
are projections of a single combined assessment.

No duplicate same-type binding is introduced for
the combined assessment.

`settlementModel.expected` directly uses `assess`.

Universal theorems and concrete examples refer to
the actual bound model.

## 5. Evidence and Legal Effects

`Option Bool` distinguishes:

- `some true`: positively established.
- `some false`: negatively established.
- `none`: unverified.

`agreedBases = none` means the existence or contents
of the relevant agreement remain unverified.

`agreedBases = some []` means neither specified basis
was agreed.

`deadlineAgreed` separately represents an agreement
concerning the reasonable period.

The Article 13(1) permission rule requires:

1. An agreed settlement basis relevant to the report;
2. A contractor's application for judicial appraisal;
3. Delay not attributable to the contractor, or
   evidenced manifest inconsistency with the contract.

The third condition is disjunctive.

Manifest inconsistency includes an actual report
and the contractor's evidence. Mere disagreement
is not treated as sufficient.

Article 13(3) requires:

1. Established absence of both specified settlement
   basis agreements;
2. The employer's corresponding request.

No additional delay condition is imposed.

The combined result has type:

`TimeOutcome Bool × Option Assessment`

| Field or outcome | Meaning |
|---|---|
| `determined false, none` | Outside Interpretation II |
| `unknown r, none` | Applicability unverified |
| `appraisalRequired = some true` | Special permission rule applies |
| `appraisalRequired = some false` | Special permission rule not triggered |
| `appraisalRequired = none` | Evidence insufficient |
| `employerRequestRejected = some true` | Specific request not supported under paragraph 3 |
| `employerRequestRejected = some false` | Special rejection rule not triggered |
| `employerRequestRejected = none` | Evidence insufficient |

Failure to establish paragraph 1 does not require
the court to reject appraisal on every other basis.

Failure to trigger paragraph 3 does not require
the court to determine the price according to the
audit or fiscal review.

Inputs concern the same disputed construction price
and established findings. Contradictory evidentiary
materials require external resolution and are not
resolved merely by assigning Boolean fields.

## 6. Reasonable Period and Calendar Calculation

### 6.1 Agreed Period

A legally established deadline agreement controls.

The agreed deadline is supplied as a concrete date
after external interpretation of the relevant terms.

Submission of final settlement documents is not
imposed as the universal starting point for an
agreed period.

The one-year ceiling applicable to the court-
determined path is not mechanically imposed on all
agreed periods.

This does not establish that every agreement
exceeding one year is legally valid.

Questions concerning standard terms, mandatory
rules and good faith remain subject to review.

Missing or invalid agreed dates produce unknown
results rather than a default court deadline.

### 6.2 Court-Determined Period

Where the parties have not agreed a period, the
court determines it using relevant circumstances.

`courtCeiling` uses the shared calendar operation
`Ymd.addYearsClamped? 1`.

Examples:

- Submission on 2026-07-01: ceiling 2027-07-01.
- Submission on 2023-07-01: ceiling 2024-07-01,
  spanning 366 days.
- Submission on 2024-02-29: ceiling 2025-02-28.

One calendar year is not a fixed 365-day interval.

`deadlineModel.expected` returns:

| Outcome | Meaning |
|---|---|
| `determined (some d)` | Candidate passes the relevant check |
| `determined none` | Court candidate exceeds the ceiling |
| `unknown r` | Missing evidence, invalid date or chronology problem |

The ceiling is not a default reasonable period.

An excessive candidate is not automatically
truncated and presented as the court's actual
determination.

### 6.3 Ceiling and Delay

An established valid deadline controls.

Where no period agreement exists and the court
has not determined a specific deadline:

- Exceeding the calendar-year ceiling establishes
  that the reasonable period has been exceeded.
- Remaining within the ceiling does not establish
  that the actual reasonable period has not expired.

The latter preserves the possibility of a shorter
court-determined period.

An issued report is assessed using its issue date.
An unissued report is assessed using an established
observation date.

The deadline day itself is not treated as an
automatic overdue day.

Intraday cutoff times are outside this module.

The special ceiling uses the unadjusted calendar
anniversary. The relationship between the ceiling
and the general holiday rollover rule under Civil
Code Article 203 remains subject to doctrinal review.

## 7. Concrete Synthetic Scenarios

### JG13-S1: Delay Not Attributable to the Contractor

Assume a legally agreed audit deadline of 1 August.
No report exists on 2 August, and the contractor
applies for appraisal.

| Changed fact | Expected result |
|---|---|
| Non-contractor cause established | Permission required |
| Contractor cause established | Special rule not triggered |
| Cause unverified | Unknown |
| No application | Special rule not triggered |
| Application unverified | Unknown |
| Observation moved to 1 August | No premature overdue finding |
| Observation date missing | Unknown |
| Basis consistently changed to fiscal review | Same permission result |

### JG13-S1: Manifest Inconsistency

Assume a fiscal review conclusion issued on 1 July,
before the agreed deadline of 1 August.

| Changed fact | Expected result |
|---|---|
| Manifest inconsistency proved and application made | Permission required |
| Manifest inconsistency refuted | Special rule not triggered |
| Inconsistency unverified | Unknown |
| No application | Special rule not triggered |
| Application unverified | Unknown |
| Issue date and deadline missing | Established inconsistency path remains available |
| Basis consistently changed to audit | Same permission result |

The manifest-inconsistency branch does not require
concurrent delay not attributable to the contractor.

### JG13-S2: Employer Request

| Changed fact | Expected result |
|---|---|
| Neither basis agreed; employer requests audit pricing | Request not supported |
| Request changed to fiscal review | Request not supported |
| No employer request | Paragraph 3 not triggered |
| Request unverified | Unknown |
| Agreement unverified | Unknown |
| Audit basis agreed | Paragraph 3 not automatically triggered |
| Fiscal review agreed but audit requested | Absence of both bases not established |

No mandatory audit or fiscal review deadline is
generated for the disputed price merely because
neither settlement basis was agreed.

### JG13-S2: Calendar-Year Ceiling

Assume submission on 2026-07-01.

| Changed fact | Expected result |
|---|---|
| Court date 2027-06-30 | Within ceiling |
| Court date 2027-07-01 | Within ceiling |
| Court date 2027-07-02 | Excessive candidate |
| Legally agreed date 2027-07-02 | Agreed-period branch |
| Agreement unverified | Unknown |
| Submission date missing | Unknown |
| Candidate 2027-02-29 | Invalid date |
| Candidate before submission | Chronology violation |

Where no specific court deadline has been selected:

- No report on 2027-07-02: ceiling exceeded.
- No report on 2027-06-30: actual delay unverified.
- Court determines 2027-06-01: overdue on 30 June.

These are synthetic specification examples, not
fabricated judicial decisions.

### Article 23 Boundaries

- 2026-06-29: Interpretation II does not apply.
- 2026-06-30: Interpretation II applies.
- Missing acceptance date: unknown.
- 2026-06-31: invalid date.
- First-instance acceptance status unverified: unknown.
- Established absence of newly accepted first-instance
  status: outside scope.

## 8. Official Case Review

The SPC published six accompanying typical cases
on 29 June 2026.

Case 4 directly illustrates the delayed audit branch
under Article 13(1):

A construction company versus a township government
and a transport commission, concerning a construction
contract dispute.

[Official case publication](https://www.court.gov.cn/zixun/xiangqing/504211.html)

Publicly reported facts include:

- The parties agreed to use a national audit result
  for the final construction settlement.
- The project passed completion acceptance in March 2022.
- The contractor submitted materials and requested
  audit and payment in April 2022.
- The audit result remained unavailable for an
  extended period.
- The contractor commenced litigation in June 2024
  and subsequently applied for judicial appraisal.
- The court permitted appraisal and awarded payment
  and interest after reviewing the appraisal opinion.

This case directly supports the delayed audit
interpretation.

However, litigation commenced before Interpretation II
became effective. It does not establish applicability
under the new first-instance acceptance boundary.

The publication does not provide every exact date
required by the executable model.

No exact submission day, appraisal application day
or court-determined deadline is invented.

Among the six accompanying cases, no separate direct
example was identified for the manifest-inconsistency
branch, an independent fiscal review branch, the
absence-of-agreement request rule, or exact anniversary
boundary calculations.

## 9. Related Rules and Open Review Questions

Civil Code Articles 509, 795 and 799 provide related
rules on contractual performance, construction
pricing and settlement.

Article 202 provides corresponding-day calendar
calculation.

Interpretation I, Articles 28 and 29 address appraisal
restrictions involving fixed-price contracts and
existing settlement agreements.

Articles 32 and 33 address appraisal applications,
evidentiary consequences, scope and examination of
appraisal materials.

Permission to conduct appraisal does not automatically
establish the reliability or admissibility of every
appraisal opinion.

Article 23 does not repeal Interpretation I in its
entirety.

Questions requiring independent doctrinal review:

1. How should Article 13 interact with Article 28
   where a contract contains both fixed-price and
   audit settlement arrangements?
2. How should a final settlement agreement be
   distinguished from an interim document awaiting
   audit confirmation?
3. How should the validity of unusually long agreed
   deadlines be assessed?
4. Does the general holiday rollover rule under
   Article 203 affect the special one-year ceiling?
5. What evidence may establish unreasonable delay
   before the ceiling expires and before a specific
   judicial deadline has been determined?
6. How should mixed causes of delay affect the
   contractor-attribution assessment?
7. How should disputed portions of the price and
   corresponding appraisal scope be matched where
   only part of the price is subject to audit?
8. Where fiscal review was agreed but the employer
   requests a different audit basis, should paragraph 3
   be interpreted by reference to the specific basis?

The eighth question admits a possible distinction
between a global absence-of-agreement reading and
a basis-specific reading.

The current model adopts a conservative literal
global-absence branch, without inferring the absence
of both bases from the absence of one.

These questions are not automatically classified as
legislative defects.

No independent convergence verdict or doctrinal
adoption is claimed.
