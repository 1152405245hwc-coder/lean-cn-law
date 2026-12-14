# Employer Liability in Construction Qualification Borrowing

- Lean module: `CnLaw.Semantics.CivilCommercial.Contracts.QualificationEmployer`
- Namespace: `CnLaw.Semantics.QualificationEmployer`
- Scenarios: JG4-S1 and JG4-S2

## 1. Legal sources and editions

| Source | Provisions | Edition | Effective date |
|---|---|---|---|
| [Construction Contract Interpretation II, Fa Shi [2026] No. 12](https://www.court.gov.cn/zixun/xiangqing/504221.html) | Articles 4 and 23 | 2026-03-17 | 2026-06-30 |
| [Civil Code of the People's Republic of China](https://www.court.gov.cn/zixun/xiangqing/233181.html) | Articles 465(2) and 793(1) | 2020-05-28 | 2021-01-01 |
| [Construction Contract Interpretation I, Fa Shi [2020] No. 25](https://www.court.gov.cn/zixun/xiangqing/282111.html) | Article 1(1), particularly item 2 | 2020-12-25 | 2021-01-01 |

Interpretation II was adopted on 17 March 2026 and published
on 29 June 2026. Interpretation I was adopted on 25 December
2020 and published on 29 December 2020.

The Civil Code uses the registered identifier `cn_03_001`.

The interpretations use the pending identifiers
`construction_contract_interp2` and
`construction_contract_interp1`, respectively.
These identifiers do not establish confirmed registration
or edition matching in the national statutory database.

## 2. JG4-S1: Employer neither knew nor ought to have known

### Neutral question

Where a qualification borrower concludes a construction
contract in the qualification lender's name, how does
Article 4(1) address a compensation claim against an employer
who neither knew nor ought to have known of the borrowing
when concluding the contract, if the claim relies on the
contract directly binding the borrower and the employer?

### Model and interpretation

`art4p1Binding.expected` executes `rejectDirectClaim`.

The evaluation separately examines:

1. Applicability under Article 23.
2. Qualification borrowing and conclusion of the construction
   contract in the lender's name.
3. A claim for value-based compensation against the employer.
4. Reliance on the contract directly binding the borrower
   and the employer.
5. The absence of both actual and constructive knowledge
   at contract formation.

The two knowledge bases are represented by `knowledgeList`,
`knowledgeMapping` and `knowledgeFact`, and enter the actual
evaluation through `knowledgeEvidence`.

`some true` means that the specific rejection rule is triggered.
`some false` means that this rule is not triggered.
`none` means that its application remains undetermined.

Failure to establish knowledge does not itself establish
ignorance. Actual ignorance does not itself establish
the absence of constructive knowledge.

### Theorems and counterexamples

| Theorem | Verification |
|---|---|
| `knowledge_evidence_exact` | Enumerated knowledge bases agree with the actual three-valued disjunction |
| `both_knowledge_bases_refuted` | Both knowledge bases are affirmatively refuted |
| `knowledge_missing_not_refuted` | Missing actual-knowledge evidence is not refutation |
| `constructive_missing_not_refuted` | Missing constructive-knowledge evidence is not refutation |
| `ignorant_employer_direct_claim_rejected` | Article 4(1) is triggered when all modeled premises hold |
| `different_claim_ground_not_rejected_by_p1` | Rejection does not extend to different claim grounds |
| `unknown_knowledge_not_deemed_ignorance` | Unknown knowledge is not automatically treated as innocence |
| `actual_ignorance_alone_counterexample` | Actual ignorance with constructive knowledge |
| `missing_as_refuted_counterexample` | Incorrectly replacing missing evidence with refutation |
| `unrestricted_rejection_counterexample` | Incorrectly broadening the rejection rule |

### Alternative readings and boundaries

Courts may ultimately resolve evidential uncertainty through
applicable rules on the burden of proof.

This model operates at the rule-assessment layer between
factual determination and final adjudication.
It does not equate undetermined evidence with a final
dismissal on the merits.

Article 4(1) addresses the specified ground of claim.
Other grounds require independent legal assessment.

The model does not determine the routes governed by Articles
6 and 7 of Interpretation II.

## 3. JG4-S2: Employer knew or ought to have known

### Neutral question

Where the borrower establishes that the employer knew or
ought to have known of the qualification borrowing at contract
formation, and claims value-based compensation for its own
construction work, how should the court address participation
of the qualification lender and assessment of employer liability?

### Model and interpretation

`art4p2Binding.expected` executes `reviewEmployer`.

Either established knowledge basis satisfies the knowledge
condition. Article 4(2) does not additionally require
the particular direct-binding claim ground in Article 4(1).

Once the rule is triggered, `ResponsibilityReview` records:

- The requirement to involve the qualification lender as
  a third party in the proceedings.
- The requirement to determine employer liability in light
  of payment and construction circumstances.

The expressly identified participation routes are:

| Statutory route | Typed value | Shared action |
|---|---|---|
| Court notification of the lender to participate as a third party | `courtNotification` | `convey` |
| Court approval of the lender's application to participate as a third party | `grantApplication` | `approve` |

`participationList`, `participationMapping` and
`participationActionAdapter` connect the statutory expressions
to the typed routes and shared actions.

The routes are alternatives, not cumulative requirements.
An established application, a refuted application and an
unverified application remain distinguishable.
Availability of notification does not establish that the
court has already notified the lender.

The expressly identified assessment domains are:

| Statutory factor | Typed value | Evidence projection |
|---|---|---|
| Employer's payment of construction price | `employerPayment` | Payment to the lender and payment to the borrower |
| Circumstances concerning the borrower's construction work | `constructionCircumstances` | Construction by the borrower and construction by the lender |

`factorList`, `factorMapping` and `factorEvidence` participate
in the actual computation of `reviewInstructions`.

These projections do not constitute an exhaustive list
of admissible evidence.

Occurrence of payment does not establish full payment.
Occurrence of construction does not establish completion
of all work or satisfactory quality.

Amounts, construction scope, quality, settlement and other
legally relevant facts remain subject to factual assessment.

### Theorems and counterexamples

| Theorem | Verification |
|---|---|
| `actual_knowledge_suffices` | Established actual knowledge satisfies the knowledge condition |
| `constructive_knowledge_suffices` | Established constructive knowledge satisfies the knowledge condition |
| `proven_knowledge_triggers_review` | Established knowledge and relevant claim conditions trigger review |
| `unknown_knowledge_preserves_pending_review` | Missing knowledge evidence remains undetermined |
| `refuted_knowledge_does_not_trigger_review` | Refuted knowledge does not trigger Article 4(2) |
| `own_work_claim_required` | The claim must concern the borrower's own construction work |
| `triggered_review_requires_participation_and_assessment` | Both procedural and liability-assessment requirements are retained |
| `participation_routes_preserve_application_evidence` | Both routes and the application evidence are retained |
| `assessment_preserves_both_fact_domains` | Both statutory fact domains enter the actual review |
| `direct_ground_does_not_gate_p2` | Article 4(1)'s particular claim ground is not an additional Article 4(2) prerequisite |
| `application_does_not_change_substantive_factors` | Application evidence does not alter substantive assessment inputs |
| `payment_does_not_change_participation_routes` | Changes in payment evidence do not alter participation routes |
| `construction_does_not_change_participation_routes` | Changes in construction evidence do not alter participation routes |
| `application_insensitive_counterexample` | Counterexample to ignoring application evidence |
| `payment_insensitive_counterexample` | Counterexample to ignoring payment evidence |
| `construction_insensitive_counterexample` | Counterexample to ignoring construction evidence |

### Alternative readings and boundaries

Selection between participation routes, treatment of an entity
already participating in proceedings, and actual procedural
compliance require further procedural factual assessment.

Unresolved construction evidence does not cancel an already
triggered comprehensive assessment. This does not imply
entitlement to compensation for unproven construction work.

Knowledge does not establish contract validity or full
employer liability.

The relevant quality conditions under Civil Code Article 793
and other substantive requirements remain applicable.

No monetary calculation, joint and several liability rule,
or fixed liability ceiling is established by this model.

## 4. Temporal applicability under Article 23

`temporalBinding.expected` executes `applicable`, using the
shared Gregorian calendar functions
`CnLaw.TimePeriod.Ymd.valid` and `Ymd.lt`.

| Input | Applicability result |
|---|---|
| Newly accepted first-instance case on 2026-06-29 | Outside scope |
| Newly accepted first-instance case on 2026-06-30 | Applicable |
| Newly accepted first-instance case on 2026-07-01 | Applicable |
| Established non-first-instance status after commencement | Outside scope |
| Unknown acceptance date, qualifying case type ruled out | Outside scope |
| Unknown acceptance date, qualifying case type not ruled out | Undetermined |
| Invalid date such as 2026-06-31 | Undetermined: invalid date |
| Unknown first-instance status | Undetermined |

The relevant date is the court's acceptance date, not the
date of contract formation.

Being outside the temporal scope of Interpretation II
does not establish failure of the substantive claim.

Relevant theorems:

- `before_effective_date`
- `on_or_after_effective_date`
- `non_first_instance_outside_scope`
- `unknown_instance_status`
- `missing_acceptance_date`
- `invalid_acceptance_date`
- `outside_scope_neither_rule_triggered`
- `unknown_scope_neither_rule_determined`
- `effective_date_boundary_counterexample`
- `nonvacuous_distinct_scenarios`

## 5. Public case calibration

[Supreme People's Court, Typical Construction Contract Dispute
Cases, 29 June 2026, Case 1](https://www.court.gov.cn/zixun/xiangqing/504211.html):

A construction contract dispute involving a real estate
company, a construction company and an individual surnamed Ge.

The reported facts include direct negotiations between the
employer and borrower, receipt of a performance deposit,
construction organized by the borrower, payments transferred
through the qualification lender, and participation of the
lender in the proceedings.

The court found that the employer knew of the qualification
borrowing at contract formation. It assessed payment and
actual construction circumstances before ordering the employer
to pay value-based compensation.

The reported case is consistent with the assessment structure
of JG4-S2.

The public account does not specify which participation route
was used. It is therefore not classified as either court
notification or approval of an application.

The published facts do not establish a complete monetary
calculation and are not used as a compensation-amount test.

No directly corresponding negative JG4-S1 case was identified
among the six accompanying typical cases.
The negative examples are constructed formal witnesses based
on Article 4(1), not reported judicial decisions.

See also the [official explanatory interview with the head of
the SPC First Civil Division](https://www.court.gov.cn/zixun/xiangqing/504201.html).

## 6. Limits of conclusions

This module verifies the rejection rule for a specified claim
ground, third-party participation requirements where knowledge
is established, and the structure of comprehensive liability
assessment.

Formal proofs do not replace factual determination, legal
assessment or individual adjudication.

No new statutory defect is asserted. The module does not
duplicate the assessment of Articles 3, 5, 6 or 7.
