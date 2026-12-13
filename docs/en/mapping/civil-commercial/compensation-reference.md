# Contractual References for Compensation under Invalid Construction Contracts

## 1. Task and scope

- Task: JG11.
- PR: [2004](https://github.com/lean-cn-law/lean-cn-law/pull/2004).
- Branch: `feat/construction-settlement-rules`.
- Baseline: `f9dcd6bc908a8b45fbc9f2315cadbc388396db5b`.
- Module: [CompensationReference.lean](../../../../CnLaw/Semantics/CivilCommercial/Contracts/CompensationReference.lean).
- Namespace: `CnLaw.Semantics.CompensationReference`.

This module formalizes Article 11 of SPC Interpretation II
on Construction Contract Disputes, Judicial Interpretation
No. 12 of 2026, concerning the contractual references used
for compensation under Civil Code Article 793(1).

JG11-S1 examines each of the five expressly listed
categories independently.

JG11-S2 preserves other relevant contractual terms,
the open-ended enumeration, and the distinction between
contract invalidity and compensation by reference.

The module does not duplicate the proportional valuation
method under Article 10, compensation agreements under
Article 12, quality retention rules under Article 14,
or calculations under the quality retention measures.

## 2. Legal sources and editions

| Source | Edition | Effective date | Declaration |
|---|---|---|---|
| Interpretation II, Art. 11 | 2026-03-17 | 2026-06-30 | `art11Source` |
| Interpretation II, Art. 23(1) | 2026-03-17 | 2026-06-30 | `art23p1Source` |
| Interpretation II, Art. 23(2) | 2026-03-17 | 2026-06-30 | `art23p2Source` |
| Interpretation II, Art. 23(3) | 2026-03-17 | 2026-06-30 | `art23p3Source` |
| Civil Code, Art. 793(1) | 2020-05-28 | 2021-01-01 | `art793p1Source` |
| Civil Code, Art. 155 | 2020-05-28 | 2021-01-01 | `art155Source` |
| Interpretation I, Art. 24(1) | 2020-12-25 | 2021-01-01 | `interp1Art24p1Source` |
| Interpretation I, Art. 24(2) | 2020-12-25 | 2021-01-01 | `interp1Art24p2Source` |

Official sources:

- [SPC: Construction Contract Interpretation II](https://www.court.gov.cn/zixun/xiangqing/504221.html).
- [SPC: Construction Contract Interpretation I](https://www.court.gov.cn/zixun/xiangqing/282111.html).
- [National Bureau of Statistics: Civil Code](https://www.stats.gov.cn/gk/tjfg/xgfxfg/202503/t20250312_1958939.html).

Interpretation II was adopted on 17 March 2026,
published on 29 June 2026, and became effective
on 30 June 2026.

Edition dates follow the metadata in the fixed baseline.
Adoption, publication and commencement are distinguished.

The Civil Code uses the registered identifier
`cn_03_001`.

The judicial interpretations use pending identifiers:

- `construction_contract_interp2`
- `construction_contract_interp1`

The baseline `corpus/manifest.json` and
`reports/national_300_skeleton_index.json` were
examined through read-only public access.

No formal registration under these two corpus keys
was identified.

Corpus inclusion does not itself constitute national
statute registration or establish an independently
verified Norm correspondence.

## 3. Interpretive position

Civil Code Article 793(1) permits compensation of the
contractor by reference to contractual provisions
concerning construction prices where the construction
contract is invalid but the construction has passed
acceptance inspection.

Article 11 identifies the amount of the construction
price, pricing method, payment time, adjustment method,
settlement method and other relevant contractual terms
as possible reference content.

The model adopts literal and systematic interpretation:

1. All five listed categories fall within the express
   reference scope.
2. They are not cumulative mandatory prerequisites.
3. Other relevant terms remain possible reference content.
4. Reference does not require mechanical enforcement
   of every contractual provision.
5. Reference does not restore the validity of an
   invalid construction contract.
6. Failure to qualify under this particular provision
   does not establish failure of the substantive claim.

Contract invalidity, acceptance inspection and the
existence of individual terms are externally assessed facts.

The model does not determine the burden of proof or the
procedural consequences of failure to discharge that burden.

## 4. Source-bound representations

### 4.1 Reference categories

| Chinese source term | ReferenceKind | Evidence field |
|---|---|---|
| 工程价款金额 | `priceAmount` | `priceAmount` |
| 计价方式 | `pricingMethod` | `pricingMethod` |
| 支付时间 | `paymentTime` | `paymentTime` |
| 调整方法 | `adjustmentMethod` | `adjustmentMethod` |
| 结算方法 | `settlementMethod` | `settlementMethod` |

`ReferenceKind` is classified as `legal_model`
and `legal_non_action`.

`referenceKindModel` represents the express enumeration.

`referenceKindMapping` associates each source term with
its corresponding typed value, proving distinct terms,
distinct values and complete coverage.

`namedEvidence` connects each category to actual
case evidence.

`referencePlan` uses the actual expected value of the
enumeration model to construct candidate references
with their individual evidence states.

The five categories are reference objects, not five
independent grants of legal authority.

Other relevant terms use the open input representation
`OtherTermEvidence`.

No fictitious sixth statutory enumeration item is introduced.

### 4.2 Legal action

| Source expression | Domain action | Shared abstraction |
|---|---|---|
| 参照合同关于工程价款的约定 | `referPriceTerms` | `assess` |

`ReferenceAction` is classified as `legal_model`
and `legal_action`.

`referenceActionMapping` uses the actual source expression.

`actionAdapter` provides the unique shared action adapter.

The shared ActionVocabulary does not contain a dedicated
reference action. The abstraction therefore represents
assessment of the contractual compensation basis.

It does not represent an award of compensation.

The actual `referencePlan.actions` field uses both the
domain action model and its shared adapter, rather than
leaving the adapter as disconnected metadata.

### 4.3 Actual LegalModel bindings

| Declaration | Meaning |
|---|---|
| `referenceKindModel` | Five express reference categories |
| `referenceActionModel` | Article 11 reference action |
| `actionAdapter` | Shared action adaptation |
| `temporalModel` | Article 23 applicability |
| `compensationReferenceModel` | Combined reference assessment |

`compensationReferenceModel.expected` directly binds
the actual `assess` function.

`assess` invokes the temporal model and the substantive
`compensationBasis`, producing a `referencePlan`
when the substantive basis is affirmatively established.

`CaseFacts`, `OtherTermEvidence`, `ReferencePlan`,
`ReferenceAssessment`, `namedEvidence` and
`otherEvidence` are substantive representations or
judgments, not auxiliary legal declarations.

Only the generic three-valued evidence conjunction
and the synthetic test input are classified as
`legal_auxiliary`.

The combined judgment is not duplicated through
multiple same-shaped LegalModel bindings.

## 5. Evidence and legal effects

The evidence representation is `Option Bool`.

| Value | Meaning |
|---|---|
| `some true` | Affirmatively established |
| `some false` | Negatively established |
| `none` | Unverified or unresolved |

An expressly refuted necessary fact prevents production
of a reference plan under this provision.

Otherwise, missing necessary evidence remains unknown.

Evidence for the five reference categories is retained
independently. Absence of one category does not defeat
the entire compensation reference basis.

For other contractual terms:

- Established agreement and relevance produce an
  evidentially supported candidate.
- Established absence or irrelevance refutes the candidate.
- Unresolved agreement or relevance remains unknown.

Candidate identifiers preserve correspondence and are
not interpreted as automatic legal classifications.

An empty list means no other candidates were supplied.
It does not establish that no other relevant terms exist.

The combined result has type:

`TimeOutcome Bool × Option ReferenceAssessment`

| Applicability | Assessment | Meaning |
|---|---|---|
| `determined true` | `basis = some true, plan = some ...` | Candidate reference review |
| `determined true` | `basis = some false, plan = none` | Article 793(1) basis not established |
| `determined true` | `basis = none, plan = none` | Substantive facts unresolved |
| `determined false` | `none` | Interpretation II inapplicable |
| `unknown reason` | `none` | Applicability unresolved |

`ReferencePlan` is not a final judgment.

It does not contain an output declaring the contract
valid, determining the compensation amount, or granting
the entire substantive claim.

## 6. Scenario and theorem navigation

| Scenario | Boundary | Theorem |
|---|---|---|
| JG11-S1 | Invalidity and qualified acceptance | `art793_basis_iff` |
| JG11-S1 | Independent reference categories | `art11_named_items` |
| JG11-S1 | Refuted invalidity | `art793_refuted_invalidity` |
| JG11-S1 | Refuted qualified acceptance | `art793_refuted_acceptance` |
| JG11-S1 | Unknown invalidity | `art793_unknown_invalidity` |
| JG11-S1 | Unknown acceptance | `art793_unknown_acceptance` |
| JG11-S2 | No cumulative five-item requirement | `art11_eligible_any_terms` |
| JG11-S2 | Reference does not establish validity | `art11_plan_requires_invalidity` |
| JG11-S2 | Open reference scope | `art11_open_other_terms` |
| JG11-S2 | Confirmed other term | `other_term_confirmed` |
| JG11-S2 | Irrelevant other term | `other_term_not_related` |
| JG11-S2 | Absent other term | `other_term_not_agreed` |
| JG11-S2 | Unknown relevance | `other_term_unknown_relevance` |
| JG11-S2 | Unknown agreement | `other_term_unknown_agreement` |
| Both | Actual action adaptation | `art11_action_bridge` |
| Both | Unconfirmed substantive basis | `art11_unconfirmed_basis_no_plan` |
| Article 23 | Valid acceptance date comparison | `art23_valid_acceptance` |
| Article 23 | Missing acceptance date | `art23_missing_acceptance` |
| Article 23 | Invalid acceptance date | `art23_invalid_acceptance` |
| Article 23 | Outside first-instance case class | `art23_not_new_first_instance` |
| Article 23 | No assessment outside scope | `outside_scope_no_assessment` |
| Article 23 | No assessment under unknown scope | `unknown_scope_no_assessment` |

## 7. Non-vacuous synthetic comparisons

### JG11-S1

Hold contract invalidity, qualified acceptance and
temporal applicability fixed.

Change only one express category's evidence at a time.

| Sole affirmatively established category | Expected result |
|---|---|
| Construction price amount | Supported amount candidate |
| Pricing method | Supported pricing candidate |
| Payment time | Supported payment-time candidate |
| Adjustment method | Supported adjustment candidate |
| Settlement method | Supported settlement candidate |

Refutation of the other four express categories does
not prevent candidate reference review.

A mixed-evidence example independently preserves
affirmative, negative and unresolved evidence.

### JG11-S2

Hold all five express categories negatively established.

An independently established relevant contractual term
can still appear in the reference plan.

| Other candidate variation | Expected result |
|---|---|
| Established and relevant | Evidentially supported candidate |
| Established but irrelevant | Refuted candidate |
| Established with unknown relevance | Unknown |
| Relevant with unknown agreement | Unknown |
| Established absence | Refuted candidate |
| No other candidate supplied | Empty candidate list |

The last comparison does not generate a default
compensation amount.

### Substantive and temporal boundaries

| Variation | Expected result |
|---|---|
| Contract invalidity refuted | Article 793(1) basis not satisfied |
| Qualified acceptance refuted | Article 793(1) basis not satisfied |
| Invalidity evidence missing | Unknown |
| Acceptance evidence missing | Unknown |
| New first-instance acceptance: 2026-06-29 | Interpretation II inapplicable |
| New first-instance acceptance: 2026-06-30 | Interpretation II applicable |
| Acceptance date missing | `unverifiedFact` |
| Acceptance date 2026-06-31 | `invalidDate` |
| Acceptance date 2026-02-29 | `invalidDate` |
| First-instance case classification unknown | Unknown |
| Confirmed outside the case class | Inapplicable |

These are synthetic specification comparisons,
not reported judicial decisions.

## 8. Calendar and cross-provision relationships

The actual court acceptance date uses the shared
`CnLaw.TimePeriod.Ymd` type.

`Ymd.valid` checks calendar validity before
`Ymd.toDay` is used for commencement comparison.

The relevant date is not the contract date,
construction inspection date, filing date supplied
by a party, or judgment date.

Article 23(3) governs inconsistencies with earlier
judicial interpretations. It does not repeal every
earlier interpretation.

Civil Code Article 155 establishes the absence of
binding legal force of invalid juridical acts from
the outset.

The reference mechanism in Article 793(1) concerns
compensation and does not restore general contractual
validity.

Article 793(2), including subsequent qualified
acceptance after repair and repair expenses,
remains outside the substantive judgment of this module.

Failure under this particular route is not a substitute
for an Article 793(2) assessment.

Article 24 of Interpretation I addresses selection
of the reference contract where multiple construction
contracts are invalid.

This module does not duplicate selection of the
actually performed contract or the last signed contract.

It does not combine favorable terms from different
contracts without an independent legal basis.

Where the correct reference contract remains unresolved,
its particular terms must not be presumed established.

## 9. Alternative readings and neutral review questions

The model adopts a candidate-reference review approach,
rather than treating reference as mechanical enforcement
of every contractual provision.

The following questions remain open for legal review:

1. How should agreed payment times interact with the
   maturity of compensation obligations?
2. To what extent may adjustment terms with independent
   illegality or a punitive character be referenced?
3. Whether and how may settlement procedures, including
   consequences of failure to respond, be referenced?
4. How should the reference contract be identified
   where performance of multiple invalid contracts
   remains disputed?
5. What criteria establish the relevance of additional
   contractual terms?
6. How should qualified acceptance after repair interact
   with Article 793(2)?

Two possible application approaches are distinguished:

- Refer in principle to established and relevant
  construction-price provisions.
- Determine the specific reference treatment after
  further review of the cause of invalidity, the nature
  of each term and other mandatory legal provisions.

The module proves the candidate-review stage preceding
these approaches.

It neither proves that the two approaches produce
identical judgments nor excludes either reasonable
interpretation in advance.

These questions concern interpretation, evidence and
case-specific judicial assessment.

They are not presented as established legislative defects.

## 10. Official case review

The SPC's six accompanying typical cases, published
on 29 June 2026, were examined:

[Official construction contract typical cases](https://www.court.gov.cn/zixun/xiangqing/504211.html).

No accompanying typical case directly addressing the
five reference categories and open-ended scope of
Article 11 was identified.

Case 1 concerns borrowed construction qualifications
and compensation liability, rather than the direct
scope of Article 11 reference content.

Case 3 concerns proportional valuation after termination
of a fixed-price contract and is not a direct case on
Article 11.

Case 4 concerns auditing and judicial valuation.
Case 5 concerns quality retention.

Neither substitutes for direct judicial evidence
concerning Article 11.

This review does not establish that no relevant
judgment exists in any Chinese court.

Synthetic examples are not represented as actual cases.
