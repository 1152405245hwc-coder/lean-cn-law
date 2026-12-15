---

## Civil Code Article 950: Transitional Property Services

### 1. Legal sources and versions

- Civil Code of the People's Republic of China, Article 950.
- Adopted on 2020-05-28; effective from 2021-01-01.
- Official text published on the Supreme People's Court
  website on 2020-06-01:
  https://www.court.gov.cn/zixun/xiangqing/233181.html
- Related provisions: Articles 944, 946, 948 and 949.
- Source verification date: 2026-12-13.

Article 950 establishes the former provider's continuing
service duty and the normative basis for claiming fees
during the period between contract termination and
actual takeover by a qualifying successor.

Related judicial interpretation: Interpretation of the
Supreme People's Court on Issues Concerning the Application
of Law in the Trial of Property Service Disputes,
Articles 2 and 3, as amended under Fa Shi [2020] No. 17.
The amendment decision was adopted on 2020-12-23 and dated
2020-12-29 (posted on the Supreme People's Court website on 2020-12-31).
The revised version is effective from 2021-01-01.

Official amendment decision, Part XIV:
https://www.court.gov.cn/zixun/xiangqing/282621.html

Amended Article 2 addresses unlawful charging and refunds.
Article 3 addresses refunds of prepaid fees for periods
during which services have not been provided.

Article 10 of the original 2009 interpretation was deleted
and is not treated as an independent current provision.

Practical corroboration: Typical Case No. 3 concerning
property service contract disputes, published by the
Supreme People's Court on 2025-12-08, addresses refusal
to vacate, obstruction of handover, and denial of
post-termination property service fees.

https://www.court.gov.cn/zixun/xiangqing/483521.html

The typical case is corroborative judicial practice,
not an additional generally binding rule or interpretation.

### 2. Module and inputs

Module:
`CnLaw.Semantics.CivilCommercial.Contracts.PropertyTransition`

Namespace:
`CnLaw.Semantics.PropertyTransition`

| Input | Meaning |
| --- | --- |
| `termination` | Established effective termination instant |
| `Takeover.pending` | Established absence of qualifying actual takeover |
| `Takeover.newProvider` | Actual takeover by a new provider selected by owners or the owners' assembly |
| `Takeover.selfManaged` | Actual takeover by owners who decided on self-management |
| `actualService` | Established compensable actual services for the claimed period |
| `breach949` | Externally established Article 949 bar applicable to this claim |
| `assessedFeeFen` | Externally assessed amount for the relevant period, in fen |

`termination = none` means no effective termination,
not insufficient evidence.

`pending` means no actual takeover has occurred,
not uncertainty about the takeover facts.
Selection, signing and preparations do not automatically
constitute actual takeover.

`actualService` and `breach949` represent established
facts and legal assessments. Insufficient evidence must
not automatically be converted to false or true.
Unresolved termination, takeover, service or bar facts require review
before evaluation; neither established non-termination, pending takeover
nor a Boolean value may stand for unknown evidence. This module does not
return a three-valued evidentiary judgment. An unassessed amount may still
be represented by the existing `assessedFeeFen = none`.

### 3. Formalization

Let T be the effective termination instant and H the
qualifying actual takeover instant.

The continuing service duty applies when T ≤ t < H.
Where takeover remains pending, no takeover upper bound
has yet been established.

Time values represent ordered effective instants rather
than calendar-day billing rules. T is the earliest instant
at which the contract has already terminated.
Including T does not authorize pre-termination fees
or fees for an entire calendar day. Excluding H and later instants
does not itself determine whole-day billing on the day of takeover.

For a nonempty half-open claimed interval [a,b):

1. a < b;
2. T ≤ a;
3. b ≤ H if actual takeover has occurred;
4. compensable actual services exist for that interval;
5. no Article 949 bar applies to the claim.

An interval may end at H because H itself is excluded.

A whole interval crossing termination or takeover fails
this module's eligibility test. This does not deny
potential claims for qualifying subperiods, which must
be separately identified and assessed.

Nonperformance and the statutory fee bar are evaluated
independently. The Article 949 fee bar does not by itself
extinguish the Article 950 continuing service duty.

### 3a. Versioned sources and actual model associations

`art950Source`, `art948ContinuationSource`, `art949HandoverSource`,
and `art949BarSource` locate Civil Code Article 950 paragraph 1,
Article 948 paragraph 1, and Article 949 paragraphs 1 and 2, respectively.
The national registered identity is `cn_03_001`; the edition key
`2020-05-28` denotes adoption; commencement is `2021-01-01`.
This matches `NormSemanticsPilot.civilCode` and its commencement check in
`CnLaw/Generated/CivilCommercial/NormVerify.lean` at the fixed main
`b87ece69ba37b53ddc4fd0ae3b78a38a76542f92`.

`feeDefenseSource` and `prepaidRefundSource` locate Article 2 paragraph 1
and Article 3 paragraph 1 of the property service disputes interpretation,
revision date 2020-12-23 and commencement date 2021-01-01.
`property_service_interp` is the actual corpus key in `corpus/manifest.json`;
`LawIdentity.pending` does not assert an established national registry ID.
The quotations are checked against the official amendment decision above
and `corpus/property_service_interp.md`. Fa Shi [2020] No. 17 identifies
the amendment decision, not an invented number for the interpretation.
Part XIV, items 5, 6 and 8 of the amendment decision revise former Articles
5 and 9 and reorder the provisions. The anchors use the resulting Article 2
paragraph 1 and Article 3 paragraph 1, not the former article numbers.

| Actual `LegalModel` | `expected` and actual dependencies | Reading and scope |
| --- | --- | --- |
| `takeoverModel` | `[Takeover.newProvider 0, Takeover.selfManaged 0]` | Article 950's enumerated successors; the zero payload is a representative constructor value, not a statutory or factual instant |
| `dutyModel` | `dutyAt`, depending on `afterTermination`, `beforeTakeover`, `TransitionCase` and `Takeover` | `transitionReading`: duty after effective termination and before actual takeover; Article 948 continuing contracts are a related boundary |
| `windowModel` | `periodWithin`, depending on `afterTermination` and `endsByTakeover` | Same reading, nonempty half-open claim slices and splitting at boundaries |
| `feeModel` | `feeEligible`, depending on `periodWithin`, service and bar inputs | `feeReading`: Articles 950 and both paragraphs of 949; interpretation Article 2 paragraph 1 and Article 3 support the reading without replacing independent defenses and refund assessment |
| `amountModel` | `claimAmountFen`, depending on `feeEligible` | Same reading, preserving externally assessed integer fen without calculating a rate |

`takeoverMapping : LegalModel.EnumerationMapping takeoverModel` maps the
enumerated Article 950 phrases separately:

| Exact statutory phrase | Actual model value |
| --- | --- |
| 业主或者业主大会选聘的新物业服务人 | `[Takeover.newProvider 0]` |
| 决定自行管理的业主 | `[Takeover.selfManaged 0]` |

The mapping checks nonempty phrases, distinct phrases and values, and
exact coverage of the modeled slice. The architecture auditor computes
whether the terms occur in the actual source quotation.
`Takeover` represents successor roles and factual states (`legal_non_action`),
not a list of legal authority or procedural actions. `pending` is not a third
statutory successor; it is classified only as a non-enumerated state constructor.
Its temporal effect remains in the bound rules. `sample` is synthetic input
only. Neither auxiliary classification exempts substantive judgments or theorems.
The other substantive types, rules and intermediate functions are bound
through the actual `expected` dependencies above. The original theorem
statements below refer directly to the bound model definitions, not merely
in their proof bodies.

### 4. Theorem mapping

All theorems use namespace
`CnLaw.Semantics.PropertyTransition`.

| Theorem | Provision | Verified proposition |
| --- | --- | --- |
| `art950_duty_iff` | 950 | Termination and takeover conditions for the continuing duty |
| `art950_window_iff` | 950 | Boundaries of a nonempty claimed interval |
| `art950_fee_iff` | 950, 949 | Joint conditions of interval, actual service and absence of the bar |
| `art950_no_termination` | 950, 948 | No transitional rule without effective termination |
| `art950_takeover_boundary` | 950 | Duty ends at actual takeover by either qualifying successor |
| `art950_takeover_kinds_equivalent` | 950 | Both takeover categories have identical temporal effects at the same instant |
| `art950_invalid_slice` | 950 | Empty and reversed intervals are ineligible |
| `art950_breach_blocks_fee` | 950, 949 | The statutory bar independently excludes transitional fees |
| `art950_no_service_blocks_fee` | 950 | Absence of compensable actual service prevents eligibility |
| `art950_duty_independent` | 950, 949 | Duty is independent of performance and the fee bar |
| `art950_amount_preserved` | 950 | An eligible claim preserves the externally assessed amount |
| `art950_ineligible_amount` | 950 | Ineligible claims produce no claimable amount |
| `art950_temporal_examples` | 950 | Termination, takeover, crossing intervals and successor examples |
| `art950_single_change_examples` | 950, 949 | Single changes in breach or performance alter fee eligibility |
| `art950_abnormal_examples` | 950 | Empty, reversed, absent transition and unterminated cases |
| `art950_amount_examples` | 950 | Unknown and zero amounts distinguished from eligibility |
| `art950_pending_handover_examples` | 950, 949 | With takeover pending and services continuing, changing only the established handover bar excludes fees without extinguishing the duty |

### 5. Counterexamples and interpretive boundaries

Normal scenario: effective termination at instant 10,
actual takeover at instant 20, actual services performed,
and no applicable statutory bar. The interval [10,20)
qualifies under this model.

Changing only `breach949` to true preserves the duty
but excludes the fee claim.

Changing only `actualService` to false preserves the duty
but excludes a fee claim based solely on that duty.

The new `art950_pending_handover_examples` compares the same terminated
contract, pending takeover and actual services, changing only the Article 949
bar (for example, established refusal to hand over). The claim for [20,21)
changes from 12345 fen to ineligible while the duty at instant 21 remains.
Pending takeover does not itself establish refusal, and the example does not
eliminate the independent unlawful-charging defense under interpretation
Article 2, which requires separate assessment.

The takeover instant and subsequent instants are outside
the Article 950 continuing duty.
Selection alone does not establish actual takeover.

Whether an Article 949 breach exists, whether the exit
period is reasonable, delays attributable to owners,
and partial or staged takeover require external assessment.
They are not inferred mechanically from elapsed time.

Whether a later breach bars fees for previously compliant
service periods, and how partial performance affects
amounts, remain matters for independent legal review.

The module does not finally resolve contract-wide versus
period-specific forfeiture. The applicable scope of the
bar is supplied through external assessment.

`actualService` does not require mechanically perfect
performance of every service. Partial performance,
quality defects and fee adjustments require separate
assessment.

### 6. Integration with the existing module

`CoOwnerTerminatePropertyMgmt` already addresses
Articles 946 and 949.

This module accepts effective termination and the
Article 949 finding without reproducing rules governing
dismissal procedures, notice periods, exit and handover
obligations, or damages.

A positive result from the existing
`postTerminationFeeAllowedFen` function is not sufficient
to establish an Article 950 claim. Actual takeover timing
and services during the corresponding interval must also
be evaluated.

Other lawful grounds of termination are supported.
Article 946 dismissal is not the exclusive entry condition.

The continuing contract governed by Article 948 is
outside this module. This module does not determine
whether a contract has become indefinite under Article 948.
The Article 948 paragraph 1 anchor here and the renewal module
`PropertyRenewal` (Articles 947–948) concern the same Civil Code version:
`2020-05-28`, effective `2021-01-01`. The original head's
`indefiniteContinuation`, `art948_s2` and
`art948_missing_renewal_decision` state the continuation conditions and
the missing-evidence boundary. Insufficient evidence of a renewal decision
is not established absence of such a decision, and does not establish
effective termination. This module neither replaces that assessment nor
automatically derives the effective termination instant from its result.

No existing module is modified.
Article 949 is not registered again.

### 7. Amounts and coverage registration

Amounts are nonnegative integers in fen.
No fee rate, daily fee, proportional allocation or damages
calculation is performed.

`none` indicates that no amount is returned.
Consult `feeEligible` to distinguish ineligibility
from an amount that has not yet been assessed.

`some 0` represents an externally assessed zero amount.
It is not a missing value and creates no positive
monetary claim.

Only Article 950 is registered for this module.
The representative theorem is `art950_fee_iff`.

Articles 944, 946, 948 and 949 and judicial interpretation
provisions are not registered by this module.
