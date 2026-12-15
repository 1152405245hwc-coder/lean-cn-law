# Construction Qualification Lending and Value Compensation

- Lean module: `CnLaw.Semantics.CivilCommercial.Contracts.QualificationLending`
- Principal authority: Judicial Interpretation No. 12 [2026],
  Articles 3 and 23.
- Promulgation: 2026-06-29.
- Effective date: 2026-06-30.
- National Norm registration: the Civil Code (`cn_03_001`) and the Construction Law (`cn_05_029`) are registered; Construction Contract Interpretations I and II remain pending registration.

## Authorities and Editions

| Authority | Edition | Official text |
|---|---|---|
| Construction Contract Interpretation II, Arts. 3 and 23 | 2026-03-17 | [Supreme People's Court](https://www.court.gov.cn/zixun/xiangqing/504221.html) |
| Civil Code, Arts. 153, 157 and 793 | 2020-05-28 | [Official government publication](https://www.cac.gov.cn/2020-06/01/c_15925617772683192.htm) |
| Construction Law, Art. 26 | Amendment of 2019-04-23 | [Beijing Municipal Government](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202307/t20230719_3165353.html) |
| Construction Contract Interpretation I, Art. 1 | 2020-12-25 | [Supreme People's Court](https://www.court.gov.cn/zixun/xiangqing/282111.html) |

## JG3-S1: Contract Invalidity and Fee Claims

**Verification question:** Where a construction enterprise lends its
qualification or otherwise permits another party to undertake construction
in its name, how should contract validity and the two categories of
agreed fee claims be assessed separately?

### Models and Interpretation

- `lendingStatus`: the two conduct predicates are disjunctive,
  not cumulative.
- `contractBinding`: invalidity of the corresponding qualification
  lending or name-use contract.
- `feeBinding`: separate assessment of the enterprise's claims
  for the two categories of agreed fees.
- `LendingAct` and `FeeKind`: statutory categories.
- `lendingActMapping` and `feeKindMapping`: source-bound mappings
  between statutory terms and typed values.
- `lendingActionConcepts`: adaptation to the shared action vocabulary,
  without deriving lawful authorization.

### Theorems and Counterexamples

- `either_lending_act_suffices`
- `both_lending_acts_refuted`
- `unverified_lending_not_refuted`
- `art3p1_contract_invalid`
- `art3p1_agreed_fee_denied`
- `art3p1_unclaimed_fee`
- `art3p1_fee_agreement_unverified`
- `art3p1_fee_agreement_refuted`
- `art3p1_contract_independent_of_quality_and_fees`

Synthetic comparisons cover qualification lending alone, permission
to use the enterprise's name alone, affirmative refutation of both,
unverified conduct and independent claims for the two fee categories.

### Interpretive Boundaries

Invalidity of the qualification lending contract does not automatically
invalidate every related transaction.

The true character of a fee requires factual and legal assessment.
Independent consideration for lawful services, restitution of fees
already paid and damages are outside this model.

## JG3-S2: Value Compensation for the Qualification Borrower

**Verification question:** Where construction quality is satisfactory,
how should unclear payment terms or unverified construction quality
affect the qualification borrower's claim for value compensation
against the construction enterprise?

### Models and Interpretation

- `compensationBinding`: executable value-compensation assessment.
- `BorrowerKind` and `borrowerKindMapping`: organizations and individuals.
- `CompensationAssessment.route`: recognition of the compensation
  route in principle.
- `CompensationAssessment.specificReference`: determinacy of the
  particular contractual terms to be referenced.
- `statutoryResultMapping`: contract invalidity, denial of the agreed
  fee claim and support for value compensation.

Where a payment agreement exists but its contents are unclear,
the model preserves the compensation route in principle while leaving
the particular terms for interpretation and evidentiary assessment.

Where no payment agreement exists, other possible compensation bases
remain open for review. Where its existence is unverified, the model
reports missing evidence.

### Theorems and Counterexamples

- `art3p2_compensation_supported`
- `art3p2_unclear_payment_terms`
- `art3p2_missing_payment_terms`
- `art3p2_no_payment_agreement`
- `art3p2_quality_unverified`
- `art3p2_quality_refuted`
- `art3p2_route_independent_of_fee_claims`

Positive witnesses cover both organizations and individuals.

Single-factor comparisons distinguish unclear payment terms,
absence of an agreement, unverified agreement, unverified quality
and affirmatively unsatisfactory quality.

A further witness establishes that contract invalidity and recognition
of the value-compensation route in principle can coexist.

### Other Reasonable Readings

Where payment terms remain unclear, two levels of assessment
can be distinguished:

1. Recognize the compensation route in principle and determine
   the particular reference terms separately.
2. Withhold a specific determination supporting the claim until
   the relevant payment terms have been established.

The two projections of a single model result preserve these
different levels of assessment. The second does not imply
the substantive compensation entitlement is necessarily absent.

Neither reading is represented as having received uniform
judicial endorsement.

Construction quality is an externally established fact.
Repair, subsequent acceptance, technical quality assessment and
other liabilities arising from deficient quality remain outside scope.

## Article 23: Temporal Applicability

**Verification question:** Do the effective date and newly accepted
first-instance requirement actually constrain every Article 3 judgment?

- `applicabilityBinding`
- `art23_before_effective`
- `art23_on_or_after_effective`
- `art23_missing_date`
- `art23_invalid_date`
- `art23_non_first_instance`
- `art23_unknown_case_scope`
- `art3_outside_scope`

Calendar validity is checked using the shared `TimePeriod.Ymd` type.

| Input | Model assessment |
|---|---|
| Newly accepted first-instance case, 2026-06-29 | Outside this interpretation |
| Newly accepted first-instance case, 2026-06-30 | Applicable |
| Newly accepted first-instance case, 2026-07-01 | Applicable |
| Unknown acceptance date, qualifying case type ruled out | Outside scope |
| Unknown acceptance date, qualifying case type not ruled out | Missing evidence |
| 2026-06-31 | Invalid date |
| Year zero | Invalid date |
| Relevant case scope affirmatively refuted | Outside this interpretation |
| Relevant case scope unverified | Missing evidence |

Inapplicability does not imply dismissal on the merits,
nor does it preclude assessment under other applicable
current or historical authorities.

## Calibration Against Published Cases

Case 1 in the Supreme People's Court's
[typical construction contract cases](https://www.court.gov.cn/zixun/xiangqing/504211.html),
published on 2026-06-29, concerns qualification lending, contract
invalidity and a value-compensation claim against the project owner.

It provides contextual calibration for contract invalidity.
Its direct claim against the project owner belongs to Article 4,
rather than the complete Article 3(2) claim against the
qualification-lending enterprise.

The accompanying
[official questions and answers](https://www.court.gov.cn/zixun/xiangqing/504201.html)
further explains the distinction between value compensation
following invalidity and ordinary benefits of valid contractual
performance.

No independent published judgment covering every modeled condition
of both paragraphs of Article 3 has been verified here.

The counterexamples are synthetic and are not represented
as facts from reported judgments.

## Exclusions

Independent claims under Articles 4, 5, 6 and 7 are excluded.

The model does not calculate compensation amounts, determine
administrative penalties or confiscation, establish construction-price
priority, or allocate the specific burdens of proof.

Formal verification concerns the stated model under explicit inputs.
It does not replace legal review, evidentiary assessment
or adjudication of individual disputes.

Within scope, an unverified lending route cannot override a refuted claim, fee agreement or quality condition. See `art3_refuted_with_unknown_lending`.
