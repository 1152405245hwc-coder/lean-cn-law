---

## Appropriate Estate Allotments and Independent Standing of Non-Heirs

### Legal Sources and Module

- [Civil Code of the People's Republic of China](https://ipc.court.gov.cn/zh-cn/news/view-371.html), Article 1131.
- [SPC Interpretation (I) on the Succession Book of the Civil Code](https://www.court.gov.cn/zixun/xiangqing/282091.html), Articles 20 and 21, Fa Shi [2020] No. 23.
- Both instruments took effect on 1 January 2021.
- Repository sources: [Succession Book](../../../../corpus/civil_code_succession.md), [Succession Interpretation (I)](../../../../corpus/civil_code_succession_interp1.md).
- Semantic module: [NonHeirClaim.lean](../../../../CnLaw/Semantics/CivilCommercial/Succession/NonHeirClaim.lean).
- Namespace: `CnLaw.Semantics.Succession.NonHeirClaim`.

### Facts and Legal Effects

The module reuses `Art1131EstateShareCase` and
`isEligibleForArt1131Share` from `TestamentaryBequestDiscretion`,
retaining its externally established heir-status and support criteria.

| Provision | Rule |
|---|---|
| Civil Code Article 1131 | A non-heir satisfying either statutory support ground may receive an appropriate portion of the estate. |
| Interpretation Article 20 | Depending on the circumstances, the allotment may exceed or fall below that of an heir; equality is not mandatory. |
| Interpretation Article 21 | When such a person's lawful right to obtain the decedent's estate is infringed, that person may personally bring an action with independent standing. |

`actualAllotmentFen` records an externally established actual allotment
in integer fen. `none` means an undetermined actual amount;
`some 0` means an established zero amount.
A proposed allotment is not evidence of actual receipt.

`heirReference` identifies a selected heir of the same estate:
an absent comparator, an unresolved comparator or amount,
or a known actual allotment.

The comparison distinguishes less, equal, greater, not applicable,
no comparator, and pending.

`infringement` independently records whether the relevant lawful right
is infringed, not infringed, or unresolved.
Receiving less than an heir does not itself establish infringement.

`meritsOutcome` records an external adjudicative outcome,
rather than an outcome inferred from independent standing.

### Theorem Mapping

| Theorem | Premises and conclusion |
|---|---|
| `known_comparison_iff` | Given eligibility and both actual amounts, less, equal and greater correspond exactly to their respective integer relations. |
| `comparison_not_applicable_iff` | The Article 20 comparison is inapplicable iff Article 1131 eligibility fails. |
| `comparison_no_comparator_iff` | The no-comparator result holds iff eligibility is established and the comparator is explicitly absent. |
| `comparison_pending_iff` | The comparison is pending iff eligibility holds and the comparator is unresolved, or the comparator is not explicitly absent and the actual allotment is undetermined. |
| `standing_right_iff` | Independent standing under Article 21 holds iff Article 1131 eligibility and infringement of the lawful right are established. |
| `standing_not_triggered_iff` | The Article 21 route is not triggered iff eligibility fails or infringement is established not to have occurred. |
| `standing_pending_iff` | Standing under Article 21 is pending iff eligibility holds and infringement is unresolved. |
| `proposal_independent` | Arbitrarily changing the proposed allotment leaves both the actual-amount comparison and standing unchanged. |
| `standing_amounts_merits_independent` | With eligibility and infringement fixed, arbitrary changes to actual allotment, comparator and adjudicative outcome leave standing unchanged. |
| `comparison_evidence_independent` | With eligibility and amounts fixed, arbitrary changes to infringement and adjudicative outcome leave the comparison unchanged. |
| `comparison_examples` | Concrete eligible cases distinguish smaller, equal and larger amounts, explicit zero, undetermined amounts, absent comparators and pending comparators. |
| `less_not_infringement_examples` | With a smaller allotment fixed, negative, positive and pending infringement facts produce different standing results; an absent comparator does not defeat otherwise established standing. |
| `standing_not_success_examples` | Independent standing can coexist with an unresolved or externally supplied non-grant outcome; changing the claimant into a statutory heir excludes both modeled routes. |

### Scope and Limitations

Article 20 permits larger or smaller allotments depending on the
circumstances. It neither validates every unequal allotment
nor excludes equal allotments.

The module compares actual amounts without determining appropriateness,
specific proportions, estate conservation, comparator selection among
multiple heirs, or discretionary allocation.

Pending infringement is neither established absence of infringement
nor a ground for automatic refusal to accept an action.

Filing requirements, burdens of proof, limitation periods and the
conditions for success on the merits remain outside the model.

Constructed adjudicative outcomes demonstrate input independence,
not the legal correctness of any particular judgment.

The module does not duplicate existing eligibility or allocation models,
or the Article 41 claim route for estates without heirs or legatees
already covered by `EstateDestination`.

The proofs establish properties of the formal model, not findings
of individual case facts or exercises of judicial discretion.
