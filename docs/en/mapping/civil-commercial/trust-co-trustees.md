## Co-trustees, separate administration, delegation and effects on third parties

[PRC Trust Law](https://www.shanghai.gov.cn/nw4198/20200813/0001-4198_206.html), adopted 28 April 2001 and effective 1 October 2001, Articles 30, 31 and 32(1). The [Lean model](../../../../CnLaw/Semantics/CivilCommercial/Trust/CoTrustees.lean) checks one matter for one trust at one time. Supply a complete roster of current trustees with a unique identifier per person. Exclude trustees of other trusts. Do not substitute an empty list for an unverified roster.

| Provision | Premises and consequences | Theorems |
| --- | --- | --- |
| Article 30, both paragraphs | Either provision for delegation in the instrument or unavoidable circumstances supplies the statutory basis. A trustee who has lawfully delegated still bears responsibility for the agent's conduct | `agency_iff`, `authority_without_use`, `necessity_preserves_responsibility` |
| Article 31(1)–(2) | The person must be on the roster with at least one distinct trustee. Duplicating a record does not increase headcount. Joint administration is the default. Unclear instructions on separate handling leave both routes pending | `membership_iff`, `duplicate_is_not_two`, `two_members`, `assignment_pending` |
| Articles 30 and 31 | A direction for separate handling does not itself supply authority to delegate to another person | `separate_not_agency` |
| Article 31(3) | When trustees actually handling a matter jointly disagree, look first to the instrument. Only in the absence of a provision does the decision pass to the settlor, beneficiary or their interested parties. Unknown instructions leave both routes pending | `disagreement_iff`, `unknown_terms` |
| Article 32(1) | Debts to third parties arising from trust administration engage joint and several liability. A third party's declaration to one co-trustee also binds the others in the same way. These effects require separate findings and are compatible with separate handling | `debt_iff`, `declaration_iff`, `separate_with_external_effect`, `declaration_pending`, `outsider_case` |

Suppose the roster lists A and B and the instrument assigns separate tasks. A third party's effective declaration to A can also take effect for B. A itself and an outsider C fall outside this extension to another trustee. This leaves the original declaration intact. The model does not decide the consequences of unlawful delegation, priority or voting rules for resolving disagreements, compensation under Article 32(2) or the assets chargeable under Article 37.
