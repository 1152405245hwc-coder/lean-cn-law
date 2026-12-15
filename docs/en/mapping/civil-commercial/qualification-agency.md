# Construction Qualification Borrowing: Counterparties and Apparent Agency

## Model and Review Questions

- Topic: JG5.
- Module: [QualificationAgency.lean](../../../../CnLaw/Semantics/CivilCommercial/Contracts/QualificationAgency.lean).
- Namespace: `CnLaw.Semantics.QualificationAgency`.

When a qualification borrower transacts in the name of a
construction enterprise, under what conditions may the
counterparty seek civil liability against that enterprise?

How should defects in agency authority, reasonable reliance,
and unresolved evidence be distinguished?

## 1. Legal Sources and Editions

| Source | Edition date | Effective date | Declaration |
|---|---|---|---|
| Judicial Interpretation No. 12 of 2026, Article 5 | 2026-03-17 | 2026-06-30 | `art5Source` |
| Same interpretation, Article 23(1) | 2026-03-17 | 2026-06-30 | `art23p1Source` |
| Same interpretation, Article 23(2) | 2026-03-17 | 2026-06-30 | `art23p2Source` |
| Same interpretation, Article 23(3) | 2026-03-17 | 2026-06-30 | `art23p3Source` |
| Civil Code, Article 172 | 2020-05-28 | 2021-01-01 | `art172Source` |
| Judicial Interpretation No. 6 of 2022, Article 28(1) | 2021-12-30 | 2022-03-01 | `generalArt28p1Source` |
| Same interpretation, Article 28(2) | 2021-12-30 | 2022-03-01 | `generalArt28p2Source` |

Official texts:

- [Construction Contract Judicial Interpretation II](https://www.court.gov.cn/zixun/xiangqing/504221.html)
- [Civil Code of the People's Republic of China](https://www.court.gov.cn/zixun/xiangqing/233181.html)
- [Judicial Interpretation on the General Provisions of the Civil Code](https://www.court.gov.cn/zixun/xiangqing/347221.html)

Construction Interpretation II was adopted on 17 March 2026,
published on 29 June 2026, and became effective on 30 June 2026.

The General Provisions Interpretation was adopted on
30 December 2021, promulgated on 24 February 2022,
and became effective on 1 March 2022.

Edition dates follow the adoption dates recorded in the corpus
metadata and are distinct from promulgation and effective dates.

The Civil Code uses the registered identifier `cn_03_001`.

The judicial interpretations use pending-registration keys:

- `construction_contract_interp2`
- `civil_code_general_interp`

Registration references:

- [National statute index](https://github.com/lean-cn-law/lean-cn-law/blob/d3f8cb27fe1615457c188b341a5dfe42ee421fc2/reports/national_300_skeleton_index.json)
- [Construction Interpretation II corpus](https://github.com/lean-cn-law/lean-cn-law/blob/d3f8cb27fe1615457c188b341a5dfe42ee421fc2/corpus/construction_contract_interp2.md)
- [General Provisions Interpretation corpus](https://github.com/lean-cn-law/lean-cn-law/blob/d3f8cb27fe1615457c188b341a5dfe42ee421fc2/corpus/civil_code_general_interp.md)

Pending registration does not imply that a legal instrument
is ineffective. Nor does it establish completed independent
verification against an extracted Norm.

## 2. JG5-S1: Transactions and Liability Claims

### Neutral Question

How do purchases of construction materials, components,
equipment, and equipment leases enter the Article 5 assessment?

Does the provision necessarily exclude transactions not
expressly enumerated?

### Enumerated Parties and Actions

| Source expression | Typed representation |
|---|---|
| Qualification-borrowing organization | `BorrowerKind.organization` |
| Individual | `BorrowerKind.individual` |
| Purchase construction materials | `TransactionAction.purchaseMaterials` |
| Construction components | `TransactionAction.purchaseComponents` |
| Equipment | `TransactionAction.purchaseEquipment` |
| Lease equipment | `TransactionAction.leaseEquipment` |
| Request that the construction enterprise bear civil liability | `ClaimAction.requestEnterpriseResponsibility` |

The purchase actions concerning components and equipment
derive their meaning from the shared verb in the original
Chinese sentence. The object nouns do not independently
constitute legal actions.

`borrowerList`, `transactionList`, and `claimList`, together
with their respective `EnumerationMapping` declarations,
bind the explicitly enumerated values to their sources.

`BorrowerKind` is a non-action type.

`TransactionAction` and `ClaimAction` are action types.

`transactionAdapter` maps the abstract conclusion of the
relevant transaction to the shared `Action.conclude`.

`claimAdapter` maps the liability request to `Action.request`.

These adapters do not replace the transaction-specific objects,
claim objects, or legal consequences.

### Open Enumeration

Article 5 uses an open-ended expression. Its four expressly
enumerated transactions are not treated as an exhaustive list.

`transactionEvidence` distinguishes:

| Input | Assessment |
|---|---|
| Established enumerated transaction | Confirmed |
| Other transaction legally assessed as within Article 5 | Confirmed |
| Other transaction legally assessed as outside Article 5 | Refuted |
| Other transaction with unresolved legal classification | Unknown |
| Transaction category not established | Unknown |

Other transactions are not fabricated additional statutory
enumeration constructors.

A connection with construction work does not automatically
establish that a transaction falls within Article 5.

The assessment additionally requires:

- An established qualification-borrowing relationship;
- A transaction in the name of the same lending enterprise;
- A claimant who is the counterparty to that transaction;
- A liability claim directed against that enterprise;
- Satisfaction of the apparent-agency requirements.

### Models and Theorems

- `every_listed_borrower_recognized`
- `every_listed_transaction_recognized`
- `other_transaction_external_assessment`
- `art5_claim_scope_iff`
- `art5_all_listed_combinations`
- `art5_open_transaction_result`
- `no_counterparty_no_art5_support`
- `wrong_enterprise_name_no_art5_support`

`art5_all_listed_combinations` covers all combinations of
the two enumerated borrower categories, four enumerated
transactions, and three defects of agency authority.

Other necessary facts are fixed as established.

This does not establish that all real-world transactions
in these categories are necessarily effective.

## 3. JG5-S2: Apparent-Agency Requirements

### Neutral Question

Where a person acts without authority, exceeds authority,
or continues acting after authority terminates, does
qualification borrowing alone establish reasonable reliance?

### Civil Code Article 172

| Source expression | Typed representation |
|---|---|
| Absence of agency authority | `AuthorityDefect.absent` |
| Excess of agency authority | `AuthorityDefect.exceeded` |
| After termination of agency authority | `AuthorityDefect.terminated` |

`AuthorityDefect` is a non-action type representing
legal states of agency authority.

`authorityList` and `authorityMapping` bind the statutory list.
`authorityEvidence` consumes that list in the actual assessment.

Unresolved authority is not treated as established lack
of authority.

Where actual authority exists, this apparent-agency route
does not apply. This does not invalidate authorized agency.

### General Provisions Interpretation Article 28

| Enumerated condition | Typed representation |
|---|---|
| Appearance of agency authority | `RelianceCondition.appearance` |
| Counterparty unaware of the absence of authority when the act occurred and without fault | `RelianceCondition.goodFaithWithoutFault` |

`RelianceCondition` is a non-action type.

`relianceEvidence` consumes `relianceList.expected`
and evaluates the conjunction of the two conditions.

The second condition additionally distinguishes:

- `unawareAtAct`: lack of knowledge when the act occurred;
- `withoutFault`: absence of fault.

An appearance of authority does not automatically establish
good faith without fault.

Qualification borrowing, use of the enterprise's name,
a seal, or a particular transaction object does not alone
establish reasonable reliance.

### Burden of Proof

Under Article 28(2):

- The counterparty bears the burden concerning the appearance
  of authority.
- The principal bears the burden of establishing that the
  counterparty does not satisfy the good-faith-without-fault
  condition.

Inputs represent factual findings following legally appropriate
evaluation, rather than records of which party submitted evidence.

The model does not reallocate these burdens or require
the counterparty to establish matters assigned to the
principal's burden of rebuttal.

The consequences of failure to discharge a burden and the
resulting factual findings remain external legal determinations.

### Counterexamples and Theorems

- `every_authority_defect_recognized`
- `art5_each_authority_defect`
- `reliance_components`
- `reliance_support_iff`
- `art172_support_iff`
- `appearance_refuted`
- `knowledge_of_no_authority_refutes`
- `counterparty_fault_refutes`
- `unknown_fault_with_other_conditions`
- `unknown_appearance_cannot_establish`
- `supported_requires_reasonable_reliance`

With other conditions unchanged, the examples independently
vary the appearance of authority, the counterparty's knowledge,
fault, and unresolved evidence.

An established negative fact defeats the relevant condition.
Missing findings do not themselves establish a negative fact.

## 4. Temporal Application Under Article 23

The model validates calendar dates using the shared
`CnLaw.TimePeriod.Ymd.valid` function.

It uses the actual date of acceptance by the court,
rather than the date of contract formation, transaction,
filing, or judgment.

Assuming all remaining conditions are established:

| Acceptance date of a qualifying new first-instance case | Article 23 scope | Article 5 conditions |
|---|---|---|
| 2026-06-29 | Outside | Not assessed |
| 2026-06-30 | Within | Confirmed |
| 2026-07-01 | Within | Confirmed |
| Unknown date | Unknown | Not assessed |
| 2026-06-31 | Unknown | Not assessed |
| 2026-02-29 | Unknown | Not assessed |
| 2026-13-01 | Unknown | Not assessed |

Where the case is established not to be a newly accepted
first-instance construction contract dispute, the Article 23
scope condition is refuted.

Relevant theorems:

- `art23_valid_acceptance`
- `art23_invalid_acceptance`
- `art23_missing_acceptance`
- `art23_scope_iff`
- `outside_scope_no_merits`
- `unknown_scope_no_merits`
- `art172_independent_of_acceptance`

The temporal scope of Construction Interpretation II is
distinct from the assessment of Civil Code Article 172.

## 5. Bound Models and Assessment Limits

| Binding | Executed assessment |
|---|---|
| `temporalModel` | `temporalScope` |
| `apparentAgencyModel` | `apparentAgencyEvidence` |
| `qualificationAgencyModel` | `assess` |

`qualificationAgencyModel.expected` returns:

| Result | Meaning |
|---|---|
| `(some true, some true)` | Article 5 support conditions established |
| `(some true, some false)` | A necessary Article 5 condition refuted |
| `(some true, none)` | A necessary Article 5 finding unresolved |
| `(some false, none)` | Outside Article 23 scope |
| `(none, none)` | Article 23 scope unresolved |

Principal universal theorems:

- `art5_support_iff`
- `supported_requires_borrowing`
- `supported_requires_counterparty`
- `supported_requires_reasonable_reliance`
- `qualified_scope_preserves_agency_result`
- `bound_model_is_actual_assessment`

This model does not determine subcontracting or unlawful
subcontracting under Article 6, subrogation under Article 7,
debt amounts, liability shares, or ultimate payment outcomes.

Failure to establish this particular apparent-agency route,
or exclusion from its scope, does not establish that the
underlying civil claim must fail.

## 6. Other Reasonable Interpretations and Practice Limits

1. The open enumeration in Article 5 may be interpreted
   more narrowly by reference to construction-related
   transaction categories, or more broadly by reference
   to transaction security.

   The model preserves external legal classification and
   does not automatically include loans, debt acknowledgments,
   or every transaction connected with construction.

2. Assessment of the appearance of authority may require
   consideration of how that appearance arose, its connection
   with the principal, and the particular transaction.

   No single document or credential is modeled as an
   automatically sufficient condition.

3. Direct application of Construction Interpretation II
   to independent sale or lease disputes requires examination
   of Article 5's purpose, Article 23's scope, and the specific
   classification of the dispute.

   The model does not automatically classify every
   construction-related transaction dispute as a newly
   accepted first-instance construction contract dispute.

4. Actual authority, ratification, and other liability
   grounds may independently produce legal consequences.
   This model does not exclude those routes.

These limits are not established legislative defects.
Nor do they establish an actual normative conflict between
reasonable interpretations.

## 7. Public Case Calibration

Case 4, Zhao Yancheng v. Chaoyang Construction Group
Co., Ltd. and Bai Peng, concerning private lending,
appears in the Supreme People's Court Second Circuit's
[2017 Typical Cases on Revitalization of Northeast China's Old Industrial Bases](https://www.court.gov.cn/xunhui2/xiangqing/83142.html).

The historical case distinguishes transactions occurring
at different times and examines party relationships,
agency authority, and the counterparty's knowledge.

It provides limited calibration for:

- Assessing reasonable reliance at the time of the
  particular transaction;
- Avoiding automatic attribution of authority based on
  project-management status;
- Avoiding automatic retrospective establishment of
  agency conditions through subsequent acknowledgments.

The case predates the Civil Code and concerns lending.
It does not establish that loans fall within Article 5
of Construction Interpretation II.

Its evidentiary treatment must not displace the current
burden-of-proof allocation under Article 28 of the General
Provisions Interpretation.

The Supreme People's Court's
[six accompanying construction contract typical cases](https://www.court.gov.cn/zixun/xiangqing/504211.html)
do not appear to contain a case directly addressing the
apparent-agency requirements of Article 5.

No corresponding published final judgment directly applying
the current Article 5 with sufficiently complete factual
findings has been verified for this model.

The Lean `witness` and counterexamples are synthetic inputs,
not reported judicial decisions or empirical judgment rates.
