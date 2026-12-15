---

## Negotiable Instruments Law · Cheque particulars, authority to complete blanks and restrictions

The [Negotiable Instruments Law as amended on 28 August 2004](https://www.nfra.gov.cn/cn/view/pages/ItemDetail.html?docId=879935) (`cn_03_009`) and the PBOC [Measures for Payment and Settlement](https://www.pbc.gov.cn/zhengwugongkai/attachDir/2025/11/2025111818072979794.pdf) (Yin Fa [1997] No. 393, effective 1 December 1997) must both apply. Check one domestic paper cheque at one point in time. The [model and sources](../../../../CnLaw/Semantics/CivilCommercial/NegotiableInstruments/ChequeCompletion.lean) use `CnLaw.Semantics.ChequeCompletion`.

| Provision | Test | Public theorems |
| --- | --- | --- |
| Art. 84 | Check the word “cheque”, unconditional payment order, definite amount, drawee name, issue date and drawer signature. One confirmed omission triggers the missing-particular condition. All six must be verified to exclude it. A missing payee alone does not trigger it. | `required_gap_iff`, `complete_iff` |
| Art. 85 | The drawer may authorise completion of a blank amount. Use remains barred while it is blank, even if authority is uncertain. | `amount_authority_iff`, `blank_amount` |
| Art. 86(1) | A blank payee requires authority specific to that entry. Naming the payee cannot cure an Art. 84 omission such as a missing drawee. | `payee_authority_iff`, `payee_entry_effect` |
| Measures, Art. 119 | Either blank bars both transfer by endorsement and presentment for payment. After the amount is entered, an uncertain payee entry leaves this restriction unresolved. | `settlement_bar_iff`, `after_amount_entry` |

A blank amount can engage both the omission under Art. 84 and the completion mechanism under Art. 85. The model reports both and leaves ultimate validity before and after completion open. Disputed entries remain unresolved. Removing a particular restriction does not establish entitlement to payment. Presentment periods, recourse and other restrictions require separate checks.
