# Review of Construction-Price Priority Claims by Assignees

## Sources and editions

- Module:
  `CnLaw.Semantics.CivilCommercial.Contracts.PriorityAssignee`
- Namespace: `CnLaw.Semantics.PriorityAssignee`
- Project item: 340260684
- Baseline: `1e9ac5401196910fbbfefbfcd7d756d805a5a406`

| Source | Edition | Effective date | Purpose |
| --- | --- | --- | --- |
| Civil Code, Art. 807 | 2020-05-28 | 2021-01-01 | Basis of construction-price priority |
| Construction Interpretation I, Arts. 35, 38 and 39 | 2020-12-25 | 2021-01-01 | Contractor and construction-quality rules |
| Construction Interpretation II, Art. 19 | 2026-03-17 | 2026-06-30 | Comprehensive adjudication of assignee claims |
| Construction Interpretation II, Art. 23 | 2026-03-17 | 2026-06-30 | Transitional applicability |

Official sources:

- [Interpretation II, Fa Shi [2026] No. 12](https://www.court.gov.cn/zixun/xiangqing/504221.html)
- [Interpretation I, Fa Shi [2020] No. 25](https://www.court.gov.cn/zixun/xiangqing/282111.html)
- [Civil Code of the People's Republic of China](https://www.court.gov.cn/zixun/xiangqing/233181.html)
- [Official explanation of Interpretation II](https://www.court.gov.cn/zixun/xiangqing/504201.html)
- [Accompanying typical cases](https://www.court.gov.cn/zixun/xiangqing/504211.html)

The Civil Code uses the registered identifier `cn_03_001`.

The judicial interpretations use the pending identifiers
`construction_contract_interp1` and
`construction_contract_interp2`, respectively.

Corpus inclusion does not establish registration
in the national structured source collection.

Interpretation II was adopted on 17 March 2026,
published on 29 June 2026 and took effect on 30 June 2026.
The edition, publication and effective dates are distinct.

## Article 19: comprehensive adjudication

Article 19 requires comprehensive judicial consideration
of relevant factors when an assignee claims priority
over construction discount or auction proceeds.

The model preserves the following expressly listed factors:

| Factor | Typed representation | Actual evidence field |
| --- | --- | --- |
| Successful completion acceptance | `Factor.completionAcceptance` | `completionAcceptance` |
| Settlement of the construction price | `Factor.priceSettlement` | `priceSettlement` |
| Validity of the assignment contract | `Factor.assignmentValidity` | `assignmentValidity` |
| Payment of reasonable assignment consideration | `Factor.reasonableTransferPayment` | `reasonableTransferPayment` |

`factorModel` represents the expressly listed factors.
`factorMapping` maps each factor to its exact Chinese
source expression.

`factorEvidence` connects every factor to actual input.
`review` generates its review information from the same
typed list, rather than maintaining an unused enumeration
solely for structural coverage.

The statutory enumeration is open-ended.
`otherFactors` preserves additional externally supplied
factors and their evidence statuses.

An empty list does not establish the absence of other factors.

No uniform weight, score, voting rule, conjunction or
numerical threshold is introduced.

The four listed factors are not modeled as jointly
necessary or jointly sufficient conditions for entitlement
to construction-price priority.

## Proceeds and action classification

| Chinese source term | Typed representation | Category |
| --- | --- | --- |
| 折价 | `Proceeds.discount` | Non-action: claimed proceeds |
| 拍卖 | `Proceeds.auction` | Non-action: claimed proceeds |
| 主张优先受偿 | `Action.request` | Assignee's claim |
| 作出裁判 | `Action.decide` | Court's adjudication |

`proceedsMapping` and `actionMapping` map the respective
source terms to the actual typed lists.

Actions directly reuse the shared
`ActionVocabulary.Action` type.

The two actions have distinct actors.
The assignee's claim does not itself establish adjudicative
authority, authority to dispose of the construction project,
or an independent entitlement to request an auction.

`proceedsEvidence` and `claimApplicability` connect the
claimed proceeds to the actual claim-scope assessment.

Discount and auction proceeds are not modeled as necessarily
mutually exclusive claim objects.

## Article 23: transitional applicability

| Verified circumstances | Applicability status |
| --- | --- |
| First-instance case accepted on 29 June 2026 | negated |
| First-instance case newly accepted on 30 June 2026 | established |
| First-instance case newly accepted on 1 July 2026 | established |
| Acceptance date unknown, other temporal conditions established | undetermined |
| Not a newly accepted first-instance case | negated |
| Not a construction-contract dispute | negated |

Positive statuses presuppose the corresponding case-category
facts have been established.

`temporalApplicability` receives the verified date of
acceptance by the people's court.

The model validates Gregorian dates before comparison. Missing or invalid dates leave the date condition undetermined.

Filing, contract formation, assignment and judgment dates
do not substitute for the court's acceptance date.

The model does not convert months or calculate periods.
External evidence establishes the actual acceptance date. The model checks calendar validity.

A negative applicability status under Article 23 is not a
decision dismissing the substantive claim.

## S1: preservation of review information

Actual model: `reviewModel.expected`.

The four listed factors, two proceeds categories and
additional relevant factors are preserved separately.

`assertedAssignee` identifies a claim brought in the asserted
capacity of an assignee. It does not predetermine the validity
of the assignment contract.

Evidence statuses:

- `established`: the proposition has been affirmatively established;
- `negated`: the proposition has been negatively established;
- `undetermined`: insufficient evidence, unresolved dispute,
  or a determination that has not yet been made.

The result field `comprehensiveReviewRequired` records
the applicability of Article 19's comprehensive
adjudication requirement.

It is not a finding of entitlement to priority.

A negative or undetermined assignment-validity or payment
status does not, by itself, prevent comprehensive review
under Article 19.

## S2: independent variation of factors

Hold case acceptance, claim capacity and proceeds
information constant.

Change assignment validity or reasonable assignment
consideration payment independently.

| Assignment validity | Reasonable payment | Model behavior |
| --- | --- | --- |
| established | established | Preserves both affirmative statuses |
| negated | established | Changes validity information |
| undetermined | established | Preserves unresolved validity |
| established | negated | Changes payment information |
| established | undetermined | Preserves unresolved payment |

Changing either factor's evidence status changes
the corresponding actual review result.

Unknown evidence is distinct from negative evidence.

The model does not independently determine contract validity
or the standard of reasonable assignment consideration.

None of these combinations directly entails a judgment
granting or denying priority.

## Theorem navigation

All named theorems use the namespace
`CnLaw.Semantics.PriorityAssignee`.

| Theorem | Verified property specified in the source |
| --- | --- |
| `listed_factors_preserved` | Preservation of all listed factors |
| `claimed_proceeds_preserved` | Preservation of both proceeds categories |
| `other_factors_preserved` | Preservation of additional factors |
| `review_scope_exact` | Actual temporal and claim-scope connection |
| `invalid_acceptance_date` | Invalid calendar dates leave the date condition undetermined |
| `acceptance_before_effective` | Exclusion of pre-effective acceptance |
| `acceptance_on_or_after_effective` | Inclusive effective-date boundary |
| `acceptance_unknown_preserved` | Unknown acceptance date remains unknown |
| `not_new_first_instance` | Non-new-first-instance boundary |
| `review_scope_independent_of_factors` | Factors do not gate comprehensive review |
| `assignment_validity_changes_review` | Sensitivity to assignment-validity changes |
| `reasonable_payment_changes_review` | Sensitivity to payment-status changes |
| `unknown_validity_not_negated` | Distinction between unknown and negative validity |
| `unknown_payment_not_negated` | Distinction between unknown and negative payment |
| `applicable_review_actions` | Connection to shared action categories |

Anonymous examples provide non-vacuous synthetic comparisons,
including mixed factors, both proceeds categories, temporal
boundaries and independent changes of validity and payment.

## Cross-provision review and limitations

Civil Code Article 807 provides the underlying
construction-price priority framework.

Article 35 of Interpretation I addresses contractors
that entered into construction contracts with employers.

Articles 38 and 39 address qualifying construction quality,
including qualifying unfinished construction.

Article 19 specifically addresses comprehensive
adjudication of assignee claims.

The existing contractor-only subject test must not be
mechanically applied to reject assignee claims.

The existing `ConstructionPricePriority` module is unchanged.

This module does not duplicate Article 17's identification
of the relevant project and priority amount, priority ranking,
proceeds allocation, exercise periods or waiver restrictions.

Successful completion acceptance is not equated with
every possible finding of qualifying construction quality.

The model does not independently determine assignment
contract validity or define a numerical amount, ratio
or payment period for reasonable assignment consideration.

The judicial discretion preserved by Article 19 is not
classified here as a legislative defect or normative conflict.

## Cases and verification status

The six accompanying typical construction-contract cases
published by the Supreme People's Court on 29 June 2026
were reviewed.

No case directly explaining the Article 19 assignee-priority
rule was identified in that collection.

All model comparisons are synthetic and are not represented
as actual judicial decisions.

The target module builds with Lean 4.36.0. Compilation alone does not establish agreement with the source text or independent legal approval.
