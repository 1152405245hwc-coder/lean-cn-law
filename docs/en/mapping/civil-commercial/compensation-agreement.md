# Compensation Agreements Following Invalid Construction Contracts

## 1. Task and model

- Task: JG12.
- PR: [2004](https://github.com/lean-cn-law/lean-cn-law/pull/2004).
- Branch: `feat/construction-settlement-rules`.
- Baseline: `f9dcd6bc908a8b45fbc9f2315cadbc388396db5b`.
- Module: [CompensationAgreement.lean](../../../../CnLaw/Semantics/CivilCommercial/Contracts/CompensationAgreement.lean).
- Namespace: `CnLaw.Semantics.CompensationAgreement`.
- Architectural reference: [PR #1997](https://github.com/lean-cn-law/lean-cn-law/pull/1997).

This module models bilateral and tripartite compensation agreements
under Article 12 of Judicial Interpretation No. 12 of 2026,
together with its temporal scope under Article 23.

It does not reimplement the fixed-price proportional calculation
under Article 10, contractual reference rules under Article 11,
construction quality retention calculations, or other settlement rules.

## 2. Sources and editions

| Source | Edition | Effective date | Declaration |
|---|---|---|---|
| Interpretation II, Article 12(1) | 2026-03-17 | 2026-06-30 | `art12p1Source` |
| Interpretation II, Article 12(2) | 2026-03-17 | 2026-06-30 | `art12p2Source` |
| Interpretation II, Article 23(1) | 2026-03-17 | 2026-06-30 | `art23p1Source` |
| Interpretation II, Article 23(2) | 2026-03-17 | 2026-06-30 | `art23p2Source` |
| Interpretation II, Article 23(3) | 2026-03-17 | 2026-06-30 | `art23p3Source` |
| Civil Code, Article 793(1) | 2020-05-28 | 2021-01-01 | `civil793p1Source` |
| Civil Code, Article 465(1) | 2020-05-28 | 2021-01-01 | `civil465p1Source` |
| Interpretation I, Article 1(2) | 2020-12-25 | 2021-01-01 | `interp1Art1p2Source` |
| Interpretation I, Article 24(1) | 2020-12-25 | 2021-01-01 | `interp1Art24p1Source` |
| Interpretation I, Article 24(2) | 2020-12-25 | 2021-01-01 | `interp1Art24p2Source` |

Official sources:

- [Construction Contract Judicial Interpretation II](https://www.court.gov.cn/zixun/xiangqing/504221.html)
- [Civil Code of the People's Republic of China](https://www.court.gov.cn/zixun/xiangqing/233181.html)
- [Construction Contract Judicial Interpretation I](https://www.court.gov.cn/zixun/xiangqing/282111.html)

Interpretation II was adopted on 17 March 2026,
published on 29 June 2026,
and entered into force on 30 June 2026.

The edition identifier follows the adoption date recorded
in the repository corpus, not the publication or effective date.

The Civil Code uses the registered identifier `cn_03_001`.

Neither construction contract interpretation was found
in the national statute index at the specified baseline.
The corresponding source identifiers are therefore:

- `.pending "construction_contract_interp2" ...`
- `.pending "construction_contract_interp1" ...`

Repository evidence:

- [National statute index](https://github.com/lean-cn-law/lean-cn-law/blob/f9dcd6bc908a8b45fbc9f2315cadbc388396db5b/reports/national_300_skeleton_index.json)
- [Interpretation II corpus](https://github.com/lean-cn-law/lean-cn-law/blob/f9dcd6bc908a8b45fbc9f2315cadbc388396db5b/corpus/construction_contract_interp2.md)
- [Interpretation I corpus](https://github.com/lean-cn-law/lean-cn-law/blob/f9dcd6bc908a8b45fbc9f2315cadbc388396db5b/corpus/construction_contract_interp1.md)

A corpus key is not a registered national statute identifier.

Pending registration does not imply that the interpretation
is not legally in force, nor that independent Norm localization
and consistency verification have been completed.

## 3. Interpretation and scope

`art12Reading` adopts literal and systematic interpretation.

Article 12(1) concerns a compensation agreement between
the employer and contractor where the construction contract
is invalid and the construction work satisfies quality requirements.

Article 12(2) extends the corresponding rule to an agreement
involving the employer, contractor and an entity or individual
receiving a transferred contract or unlawful subcontract.

The model reads paragraph 2 as incorporating the invalidity,
qualified construction quality and relevant claim conditions
of paragraph 1.

The additional party in paragraph 2 changes the required
agreement composition, not the number of parties required
to advance the relevant claim.

Invalidity of the original construction contract does not
automatically invalidate the compensation agreement.

Conversely, the compensation agreement does not validate
the original invalid construction contract.

The legal availability of the compensation agreement as a basis
for determining rights and obligations remains subject to review.

Civil Code Article 793(1) provides the underlying compensation rule.
Article 465(1) provides the systematic basis for legal protection
of lawfully formed contracts.

Interpretation I, Article 1(2), concerns invalidity arising
from transferred contracts and unlawful subcontracts.

Article 24 concerns alternative compensation routes involving
multiple invalid construction contracts.

Those general rules are not reimplemented here.

Failure of the special agreement route under Article 12
does not exclude another compensation basis.

## 4. Source-bound enumerations and shared actions

### Agreement composition

| Source expression | Typed representation |
|---|---|
| 发包人和承包人 | `AgreementPath.bilateral` |
| 发包人、承包人与接受转包或者违法分包的单位或者个人 | `AgreementPath.tripartite` |

`pathModel` declares the two agreement compositions.
`pathMapping` binds the source expressions.
`partyEvidence` uses the listed compositions in actual assessment.

`AgreementPath` is a non-action type.

### Third-party qualification

| Source expression | Typed representation |
|---|---|
| 接受转包 | `RecipientKind.transferRecipient` |
| 违法分包 | `RecipientKind.unlawfulSubcontractRecipient` |

The second expression is interpreted in its full statutory context
as receiving an unlawful subcontract, not granting one.

Both entities and individuals are included in each category.
No additional restriction based on organizational form is imposed.

`recipientKindModel`, `recipientKindMapping`,
`recipientFact` and `recipientEvidence`
connect the source-bound enumeration to factual assessment.

The two qualification grounds are alternatives, not cumulative
requirements.

### Legal actions

| Source expression | Local representation | Shared action |
|---|---|---|
| 达成协议 | `AgreementAction.concludeAgreement` | `conclude` |
| 主张按照该协议确定双方权利义务 | `AgreementAction.claimAgreement` | `request` |

`AgreementAction` is a legal-action type.

`actionModel` and `actionMapping` declare the source-bound actions.
`actionAdapter` supplies the shared action vocabulary mapping.

`actionFact` and `actionsEvidence` actually use the action list
to assess agreement formation and advancement of the relevant claim.

Under paragraph 2, the claim concerns rights and obligations
under the corresponding tripartite agreement.

The shared request action does not imply judicial support.

## 5. Evidence and legal outcomes

`Option Bool` has the following meaning:

| Value | Meaning |
|---|---|
| `some true` | Established |
| `some false` | Refuted |
| `none` | Unverified |

Refuted facts are distinguished from missing evidence.

In a conjunction of necessary conditions, a known negative
takes precedence over an unknown value.

In a disjunction of alternative conditions, a known positive
takes precedence over an unknown value.

`sameCompensationAgreement` represents actual agreement
on the same compensation arrangement.

The individual assent fields do not require personal handwritten
signatures and do not exclude legally recognized manifestations
of assent or representation.

Failure to establish one party's assent to a tripartite agreement
does not automatically establish a separate bilateral agreement.

An independent bilateral agreement, if any, must be assessed
on its own facts.

`agreementLegallyUsable` represents the external legal assessment
of whether the particular compensation agreement may lawfully
serve as a basis for determining the claimed rights and obligations.

This is not an additional factual requirement expressly enumerated
by Article 12, but a review of its qualification that support
must be given in accordance with law.

No prior judgment confirming the agreement's validity is required.

The model separately reports the express statutory conditions
and the conditions for lawful support.

The actual model entry point is `compensationModel.expected`.

Its result is:

    (temporal scope, express conditions, lawful support conditions)

| Result | Meaning |
|---|---|
| `(some true, some true, some true)` | Conditions for lawful support are established |
| `(some true, some true, none)` | Express conditions established; legal availability unverified |
| `(some true, some true, some false)` | Express conditions established; legal availability refuted |
| `(some true, some false, some false)` | At least one express necessary condition refuted |
| `(some true, none, none)` | Express conditions and lawful support remain unverified |
| `(some true, none, some false)` | Express conditions unverified; a legal obstacle established |
| `(some false, none, none)` | Outside the temporal scope of Interpretation II |
| `(none, none, none)` | Temporal applicability remains unverified |

Negative results concern only the special route under Article 12.
They do not determine the ultimate failure of all substantive claims.

The model does not infer a particular amount, payment date,
joint and several liability, third-party liability or effects
against persons outside the agreement.

## 6. Scenario, boundary and theorem navigation

All theorems are in
`CnLaw.Semantics.CompensationAgreement`.

| Scenario | Source | Theorem |
|---|---|---|
| JG12-S1: complete bilateral express conditions | Article 12(1) | `art12p1_explicit_iff` |
| JG12-S1: assent of both parties | Article 12(1) | `bilateral_party_evidence` |
| JG12-S1: claim by either party | Article 12(1) | `bilateral_claim_iff` |
| JG12-S2: complete tripartite express conditions | Article 12(2) | `art12p2_explicit_iff` |
| JG12-S2: alternative third-party qualifications | Article 12(2) | `recipient_qualification_iff` |
| JG12-S2: assent of all three parties | Article 12(2) | `tripartite_party_evidence` |
| JG12-S2: claim by any agreement party | Article 12(2) | `tripartite_claim_iff` |
| JG12-S2: absence of any required assent | Article 12(2) | `tripartite_missing_party_refutes` |
| JG12-S2: unverified recipient assent | Article 12(2) | `tripartite_unknown_recipient_assent` |
| Absence of the relevant claim | Article 12 | `no_claim_refutes_special_path` |
| Invalid construction contract required | Article 12; Civil Code 793 | `construction_invalidity_required` |
| Qualified construction quality required | Article 12 | `qualified_quality_required` |
| Express conditions and separate legal review | Article 12; Civil Code 465 | `explicit_conditions_preserve_legal_review` |
| Complete conditions for lawful support | Article 12 | `lawful_support_iff` |
| Unverified legal availability | Article 12 | `unknown_agreement_effect_not_support` |
| Valid acceptance date | Article 23 | `art23_valid_acceptance` |
| Invalid acceptance date | Article 23 | `art23_invalid_acceptance` |
| Missing acceptance date | Article 23 | `art23_missing_acceptance` |
| Complete temporal scope | Article 23 | `art23_scope_iff` |
| Not a newly accepted first-instance case | Article 23 | `art23_not_new_first_instance` |
| Outside temporal scope without merits rejection | Article 23 | `outside_scope_no_merits` |
| Unknown temporal scope without merits decision | Article 23 | `unknown_scope_no_merits` |
| Actual model connection | Article 12 | `bound_model_is_actual_assessment` |

## 7. Non-vacuous counterexamples

All the following scenarios are synthetic facts, not judicial findings.

### JG12-S1

With the remaining conditions established:

| Changed condition | Express conditions | Lawful support |
|---|---|---|
| Employer alone advances the relevant claim | Established | Established |
| Contractor alone advances the relevant claim | Established | Established |
| Neither party advances the claim | Refuted | Refuted |
| One party does not claim and the other's claim is unverified | Unknown | Unknown |
| Original construction contract is not invalid | Refuted | Refuted |
| Construction quality does not qualify | Refuted | Refuted |
| Construction quality is unverified | Unknown | Unknown |
| No common compensation agreement reached | Refuted | Refuted |
| Agreement formation unverified | Unknown | Unknown |

### JG12-S2

With the remaining conditions established:

| Changed condition | Express conditions | Lawful support |
|---|---|---|
| Third party receives a transferred contract | Established | Established |
| Third party receives an unlawful subcontract | Established | Established |
| Both qualification grounds established | Established | Established |
| Employer's assent absent | Refuted | Refuted |
| Contractor's assent absent | Refuted | Refuted |
| Recipient's assent absent | Refuted | Refuted |
| Recipient's assent unverified | Unknown | Unknown |
| Both recipient qualifications refuted | Refuted | Refuted |
| Recipient qualification unverified | Unknown | Unknown |
| None of the three parties advances the claim | Refuted | Refuted |
| Recipient alone advances the claim | Established | Established |
| One required assent absent and another fact unknown | Refuted | Refuted |

### Independent legal availability

Where the construction contract is invalid, construction quality
qualifies and all express conditions are established:

| Legal assessment of compensation agreement | Express conditions | Lawful support |
|---|---|---|
| Lawfully usable | Established | Established |
| Not lawfully usable | Established | Refuted |
| Unverified | Established | Unknown |

### Temporal boundaries

| First-instance acceptance date | Temporal scope | Merits assessment |
|---|---|---|
| 2026-06-29 | Outside scope | Not evaluated |
| 2026-06-30 | Within scope | Continue assessment |
| 2026-07-01 | Within scope | Continue assessment |
| Missing | Unknown | Not evaluated |
| 2026-06-31 | Invalid date; unknown | Not evaluated |
| 2026-02-29 | Invalid date; unknown | Not evaluated |

The model directly uses the shared `Ymd.valid` and `Ymd.toDay`.
It does not implement a separate calendar or bypass validation
through numeric date comparison.

## 8. Official cases and interpretive materials

- [Supreme People's Court: Typical Construction Contract Cases](https://www.court.gov.cn/zixun/xiangqing/504211.html)
- [Supreme People's Court: Questions and Answers on Interpretation II](https://www.court.gov.cn/zixun/xiangqing/504201.html)

The six accompanying typical cases published on 29 June 2026
were examined.

No directly corresponding case concerning the bilateral
or tripartite compensation agreement under Article 12
was identified in that publication.

Cases concerning borrowed qualifications, fixed-price calculations
or judicial appraisal cannot substitute for evidence establishing
the formation of an agreement or advancement of the relevant claim.

The synthetic scenarios are not presented as actual judicial cases.

No exhaustive search of all judicial decisions is claimed.

## 9. Alternative interpretations and neutral review questions

1. When paragraph 2 incorporates paragraph 1, which specific
   contractual relationship and part of the construction work
   should satisfy the invalidity and qualified-quality conditions?
   The current model leaves that correspondence to factual assessment.

2. Where a tripartite agreement is partially invalid, partially
   rescinded or divisible, how should Article 12 determine
   the applicable scope of the agreement?
   The current model assesses the particular agreement basis
   invoked by the claimant without automatically extending
   the result to all agreement terms.

3. Can an agreement settling a compensation dispute while construction
   quality remains subject to appraisal be supported under general
   civil contract rules?
   The current model only determines the special route under Article 12
   and does not exclude other legal bases.

4. One approach to lawful support is to model only the express
   statutory conditions. Another includes general review of the
   compensation agreement's legal availability.
   The current model preserves both layers of assessment.

5. Does paragraph 2 impose more specific procedural limitations
   when a party seeks determination of individual rights and obligations?
   The current interpretation permits a claim by any relevant
   agreement party while reserving the particular scope of relief,
   procedural standing and third-party effects for review.

These questions are not established legislative defects.
No defect identifier or conclusion of legal inconsistency
is introduced on their basis.
