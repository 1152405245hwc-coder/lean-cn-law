---

## Destination of Estates Without Heirs or Legatees and Claims for Appropriate Allotment

### Legal sources and versions

- Civil Code of the People's Republic of China, Articles 1131 and 1160,
  adopted on 28 May 2020 and effective from 1 January 2021.
  [Official text](https://ipc.court.gov.cn/zh-cn/news/view-371.html).
- Interpretation (I) of the Supreme People's Court on the Application
  of the Succession Book of the Civil Code, Article 41,
  Fa Shi [2020] No. 23, effective from 1 January 2021.
  [Official text](https://www.court.gov.cn/zixun/xiangqing/282091.html).
- Repository corpus: `corpus/civil_code_succession.md` and
  `corpus/civil_code_succession_interp1.md`.
- Provision identifiers: `civil_code_succession#art1131`,
  `civil_code_succession#art1160`, and
  `civil_code_succession_interp1#art41`.
- Baseline: `811827fa4a6ca236cb2ffbad7a9a015a8066f5e6`.
- Module: `CnLaw.Semantics.CivilCommercial.Succession.EstateDestination`.
- Theorem namespace: `CnLaw.Semantics.EstateDestination`.

### Normative structure

Article 1160 requires both the absence of inheritance and the absence
of testamentary beneficiaries receiving the estate. Where the deceased
was not a member of a collectively owned organization during their
lifetime, the estate belongs to the State for public welfare purposes.
Where the deceased was such a member, it belongs to that organization.

Article 1131 permits an appropriate allotment to a person outside
the class of heirs who depended on the deceased for support or
provided substantial support to the deceased.

Article 41 further requires the people's court, in an Article 1160
destination scenario, to make an appropriate allotment according to
the circumstances when an eligible person under Article 1131 brings
a judicial claim to obtain estate property.

The general discretionary rule under Article 1131 is distinct from
the specific judicial duty under Article 41. The appropriate amount
remains subject to assessment of the individual circumstances.

### External facts and model

| Input or output | Meaning |
| --- | --- |
| `Evidence.yes` | Established fact |
| `Evidence.no` | Disproved fact |
| `Evidence.pending` | Fact awaiting determination |
| `noHeir` | Established absence of inheritance for the relevant estate, not merely absence of first-order or statutory heirs |
| `noLegatee` | Established absence of legatees receiving the relevant estate |
| `collectiveMember` | Whether the deceased was a member of a collectively owned organization during their lifetime |
| `nonHeir` | Whether the claimant is outside the class of heirs |
| `reliedOnDecedent` | Whether the claimant depended on the deceased for support |
| `substantiallySupportedDecedent` | Whether the claimant provided substantial support to the deceased |
| `seeksEstateInCourt` | Whether a judicial claim to obtain estate property has been brought |
| `stateForPublicWelfare` | State ownership subject to the public welfare purpose requirement |
| `memberCollective` | Ownership by the collectively owned organization to which the deceased belonged |
| `mustAllotAppropriately` | Judicial duty to make an appropriate allotment according to the circumstances |

`Evidence.both` implements three-valued conjunction: a disproved
condition is decisive; all conditions must be established for an
affirmative result; otherwise the result is pending.

`Evidence.either` implements three-valued disjunction: an established
condition is decisive; all conditions must be disproved for a negative
result; otherwise the result is pending.

`escheatGate` evaluates the common prerequisites of Article 1160.
`destination` determines the statutory destination branch.
`eligibility` and `claimantEligibility` evaluate Article 1131
eligibility. `art41Duty` independently evaluates whether the specific
judicial duty under Article 41 is triggered.

### Theorem-to-law mapping

#### Article 1160

| Lean theorem | Premises and conclusion |
| --- | --- |
| `art1160_gate_yes_iff` | The dual prerequisites hold if and only if both absence of inheritance and absence of legatees are established. |
| `art1160_gate_no_iff` | The dual prerequisites fail if and only if at least one is disproved. |
| `art1160_gate_pending_iff` | The dual prerequisites are pending if and only if neither is disproved and at least one is pending. |
| `art1160_state_iff` | State ownership for public welfare purposes applies if and only if both prerequisites hold and lifetime collective membership is disproved. |
| `art1160_collective_iff` | Ownership by the deceased's collective applies if and only if both prerequisites hold and lifetime collective membership is established. |
| `art1160_not_applicable_iff` | The Article 1160 destination rule is inapplicable if and only if the dual prerequisites fail. |
| `art1160_destination_pending_iff` | The specific destination is pending if and only if the dual prerequisites are pending, or they hold but membership remains pending. |

#### Article 1131

| Lean theorem | Premises and conclusion |
| --- | --- |
| `art1131_eligibility_yes_iff` | Eligibility holds if and only if non-heir status and at least one of the two support grounds are established. |
| `art1131_eligibility_no_iff` | Eligibility fails if and only if non-heir status is disproved or both support grounds are disproved. |
| `art1131_eligibility_pending_iff` | Eligibility is pending if and only if neither non-heir status nor the alternative support condition is disproved, and at least one remains pending. |
| `art1131_dependent_sufficient` | Established non-heir status and dependence on the deceased for support suffice for eligibility regardless of the other support ground. |
| `art1131_supporter_sufficient` | Established non-heir status and substantial support provided to the deceased suffice for eligibility regardless of the other support ground. |
| `art1131_known_compatibility` | Corresponding conversions of the existing Boolean fields produce identical eligibility results; this does not establish that the old fields suffice to determine complete real-world claimant status. |

#### Succession Interpretation (I), Article 41

| Lean theorem | Premises and conclusion |
| --- | --- |
| `art41_required_iff` | The duty to make an appropriate allotment according to the circumstances holds if and only if the dual destination prerequisites, Article 1131 eligibility and a judicial claim to obtain estate property are all established. |
| `art41_not_triggered_iff` | The specific Article 41 duty is not triggered if and only if at least one of these three conditions is disproved. |
| `art41_pending_iff` | The Article 41 duty is pending if and only if none of the three conditions is disproved and at least one is pending. |
| `art41_membership_independent` | For every case and every replacement membership fact, changing membership alone leaves the Article 41 duty result unchanged. |
| `art1131_eligibility_claim_independent` | For every claimant and every replacement claim fact, changing the claim alone leaves Article 1131 eligibility unchanged. |
| `art41_required_implies_escheat_gate` | An established Article 41 duty necessarily entails satisfaction of both Article 1160 prerequisites. |

#### Boundary examples

| Lean theorem | Verified scenario |
| --- | --- |
| `art1160_dual_gate_examples` | Neither absence condition substitutes for the other. A pending condition with an established counterpart produces a pending result; a disproved counterpart makes Article 1160 inapplicable. |
| `art1160_membership_examples` | With both prerequisites established, disproved, established and pending membership produce State ownership, collective ownership and a pending specific destination, respectively. |
| `art1131_eligibility_examples` | Either support ground alone or both together may satisfy the support requirement. Established heir status, pending non-heir status, pending support and two disproved grounds receive distinct treatment. |
| `art41_destination_examples` | With the dual prerequisites, eligibility and claim established, State ownership, collective ownership and pending membership all trigger the common allotment duty. |
| `art41_claim_examples` | With the destination prerequisites and second support ground fixed, an established, disproved or pending judicial claim produces a required, untriggered or pending duty, respectively. Absence of a claim does not extinguish eligibility. |
| `art41_missing_conditions_examples` | Bringing a judicial claim cannot substitute for eligibility or absence of legatees. Pending eligibility or destination facts preserve a pending duty. |

### Modeling boundaries

1. Inputs concern legally identified estate property. The module
   does not investigate heirs, determine testamentary validity,
   calculate legacy acceptance periods or resolve legacy-support
   agreements.
2. Public welfare use is a normative requirement, not evidence of
   actual compliant use. Collective ownership refers to the
   organization to which the deceased belonged, not an arbitrary
   collective or the collective at the deceased's residence.
3. Pending membership does not default to State ownership.
   When both destination prerequisites, eligibility and the claim
   are established, pending membership does not prevent the common
   Article 41 duty because both statutory destinations are covered.
4. An untriggered Article 41 duty does not negate Article 1131
   eligibility, other remedies or general procedural rights.
   Independent standing under Article 21 of Interpretation (I)
   is outside scope.
5. The model determines no fixed share, minimum percentage,
   individual judgment, actual transfer of title, actual compliance
   with public welfare use or final amount received by the State
   or collective.
6. The existing `escheatLabel` and distribution engine in
   `Basic.lean` remain unchanged.
   `TestamentaryBequestDiscretion.lean` retains its existing
   Boolean eligibility and monetary conservation functions.
   This module extends evidential uncertainty and the Article 41
   duty without duplicating monetary calculations or modifying
   the existing allocation engine.
7. This is a formalization of existing legal rules, not a finding
   of a legislative defect.
