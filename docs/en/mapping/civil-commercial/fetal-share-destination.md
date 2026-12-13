---

## Reservation, recovery and destination of fetal inheritance shares: Civil Code Arts. 16 and 1155; Succession Interpretation (I), Art. 31

### Authorities and module

- Civil Code of the People's Republic of China, Arts. 16 and 1155, effective 1 January 2021. [Official text](https://ipc.court.gov.cn/zh-cn/news/view-371.html).
- Supreme People's Court Interpretation (I) on Book VI (Succession) of the Civil Code, Art. 31, Fa Shi [2020] No. 23, effective 1 January 2021. [Official text](https://www.court.gov.cn/zixun/xiangqing/282091.html).
- Corpus: `corpus/civil_code_general.md`, line 47; `corpus/civil_code_succession.md`, line 181; `corpus/civil_code_succession_interp1.md`, lines 91–93.
- Module: `CnLaw/Semantics/CivilCommercial/Succession/FetalShareDestination.lean`.
- Namespace: `CnLaw.Semantics.FetalShareDestination`.

### Distinct statutory rules

Art. 16 deems a fetus to possess civil-rights capacity for protecting fetal interests in contexts including inheritance. Where delivery results in stillbirth, that capacity is deemed never to have existed.

Art. 1155 requires reservation of the fetal inheritance share when dividing the estate. In the event of stillbirth, the reserved share is handled through statutory succession.

Interpretation (I), Art. 31, paragraph 1, requires recovery of an omitted share from the estate inherited by the heirs. Paragraph 2 distinguishes death following live birth from stillbirth: the former routes the share to the child's heirs, whereas the latter routes it to the original decedent's heirs.

The module independently assesses compliance with the reservation requirement at division, the capacity effect under Art. 16, and the subsequent destination. Omission does not establish destination, and recovery is not equivalent to final distribution.

### Facts and outcomes

The domain consists of inheritance shares legally required to be reserved for fetuses at division. Opening of the original succession, fetal status at division, inheritance eligibility and the required share are externally established.

| Input | Meaning |
|---|---|
| `ReservationEvidence` | Reservation, omission, pending evidence or conflicting evidence at division. For partial omission, recovery concerns only the omitted portion. |
| `BirthEvidence.unborn` | Confirmed unborn at the subsequent assessment time. |
| `liveAlive` | Confirmed live birth and survival at assessment. |
| `liveThenDead` | Confirmed death following live birth. |
| `stillborn` | Confirmed stillbirth. |
| `liveStatusPending` / `liveStatusConflict` | Live birth established, but subsequent survival or death is unresolved or subject to conflicting evidence. |
| `pending` / `conflict` | Necessary birth facts remain unresolved or subject to conflicting evidence. |

`reservationAssessment` evaluates historical reservation facts. `recoverFromInheritedEstate` identifies the recovery route under Art. 31, paragraph 1. It establishes neither completed recovery nor whether actual payment remains necessary in a subsequent settlement.

`capacityEffect` concerns only the deeming and retrospective effects of Art. 16 in inheritance. `liveBirthEstablished` excludes the retrospective negation associated with stillbirth; it does not imply continuing civil-rights capacity after death.

`destination` identifies continued protection before birth, entitlement of the child, succession by the child's heirs, statutory succession of the original decedent, or pending or conflicting evidence. These are normative routes, not completed transfers of assets.

`CaseFacts` indexes independently identified fetuses within the same original decedent's case. Different identifiers are assessed separately. A missing record returns `none`, distinct from every recorded evidence state.

### Theorem mapping

All 21 public theorems belong to the namespace identified above.

| Lean theorem | Premises and conclusion | Authority |
|---|---|---|
| `reserved_iff` | Reservation compliance is returned iff reservation at division is established. | Art. 1155, sentence 1 |
| `recovery_iff` | Recovery from the estate inherited by the heirs is returned iff omission at division is established. | Interpretation Art. 31(1) |
| `reservation_evidence_iff` | Pending and conflicting reservation assessments occur iff the corresponding historical evidence is pending and conflicting, respectively. | Evidence boundaries |
| `deemed_iff` | Deemed fetal capacity for inheritance is returned iff the fetus is confirmed unborn. | Art. 16, sentence 1 |
| `live_birth_capacity_iff` | The established-live-birth capacity effect is returned iff one of the four established-live-birth states applies. | Art. 16 |
| `absent_from_start_iff` | Capacity is deemed never to have existed iff stillbirth is established. | Art. 16, sentence 2 |
| `capacity_evidence_iff` | Pending and conflicting capacity effects occur iff necessary birth facts are pending and conflicting, respectively. | Art. 16; evidence boundaries |
| `hold_iff` | Continued protection of the fetal share is returned iff the fetus is confirmed unborn. | Arts. 16, 1155 |
| `child_iff` | The share is routed to the child iff live birth and survival are established. | Arts. 16, 1155 |
| `child_heirs_iff` | The share is routed to the child's heirs iff death following live birth is established. | Interpretation Art. 31(2) |
| `original_heirs_iff` | Statutory succession of the original decedent is returned iff stillbirth is established. | Art. 1155, sentence 2; Interpretation Art. 31(2) |
| `destination_evidence_iff` | Destination is pending iff birth facts or survival following established live birth are pending; the corresponding equivalence holds for conflicting evidence. | Evidence boundaries |
| `stillbirth_capacity_destination_iff` | The original decedent's statutory succession route is returned iff capacity is deemed never to have existed. | Arts. 16, 1155; Interpretation Art. 31 |
| `reservation_independent` | With reservation facts fixed, arbitrary changes to subsequent birth evidence preserve the reservation assessment. | Temporal and rule separation |
| `destination_independent` | With birth evidence fixed, arbitrary changes to reservation facts preserve destination and capacity effects. | Rule independence |
| `missing_fetus` | An identifier without a record produces no assessment. | Missing-record boundary |
| `updated_fetus` | Updating an identifier produces the assessment of its new facts. | Individual assessment |
| `other_fetus_unchanged` | Updating any identifier preserves the assessments of all distinct identifiers. | Multiple-fetus isolation |
| `omission_boundaries` | With omission fixed, unborn status, survival following live birth, death following live birth and stillbirth produce their distinct destinations and corresponding capacity effects while preserving the recovery assessment. | Arts. 16, 1155; Interpretation Art. 31 |
| `evidence_boundaries` | Four cross-evidence examples preserve independent unresolved states and show that established live birth is not negated by pending or conflicting subsequent survival evidence. | Evidence boundaries |
| `mixed_twins` | Two fetuses in one case have distinct assessments: reservation with death following live birth, and omission with stillbirth. Updating the first preserves the second; a missing third identifier has no assessment. | Individual destination and isolation |

### Scope limitations

- The module neither modifies nor duplicates the share calculations in `Basic.lean`, including `fetusSlot`, `fetusReserveShare` and `statutoryDistribute`. Its existing Boolean fetal slot is not treated as a multiple-fetus allocation algorithm.
- No medical determination of live birth, stillbirth or time of death is made, and no minimum survival duration is imposed.
- Pending or conflicting birth facts are not presumed to establish stillbirth. Death following live birth is not treated as stillbirth.
- Recovery proportions, reservation amounts, multiple-fetus shares, redistribution and final net payments are not calculated.
- The module does not determine the membership, eligibility or priority of either group of heirs, or ultimate disposition where no heirs exist.
- Identifier uniqueness, consistency across observation times and evidentiary adjudication are externally established. The update example tests record isolation rather than implying reversal of an established death.

The module establishes rule effects and boundaries within its factual model. It does not purport to prove a legislative defect.
