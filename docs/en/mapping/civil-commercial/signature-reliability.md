---

## Electronic Signature Law · Reliability, compromise and loss involving certification

[2019 text published by the Ministry of Industry and Information Technology](https://www.miit.gov.cn/zwgk/zcwj/flfg/art/2022/art_4ed0e4a46946479c90a9e0f2c76a11ef.html) (`cn_03_019`). The [second amendment](https://www.npc.gov.cn/wxzlhgb/c27214/c36614/201908/P020230313535665809353.pdf#page=44) took effect on publication on 23 April 2019. Article 36 retains the original commencement date. [Model and quotations](../../../../CnLaw/Semantics/CivilCommercial/ElectronicSignature/Reliability.lean) in `CnLaw.Semantics.ElectronicSignature.Reliability`.

| Provision | Test and counterexample | Public theorems |
| --- | --- | --- |
| Article 13(1) | Check that the creation data belong exclusively to the signatory at the time of use, sole control at signing, and the ability to detect any subsequent alteration to the signature and to the content and form of the data message. Even if all else is established, inability to detect changes in form defeats this route. Uncertainty about that ability remains unresolved. | `statutory_iff`, `form_matters` |
| Articles 13(2), 14 | The parties may choose a signature meeting their agreed reliability criteria. Statutory reliability suffices for equivalence to a handwritten signature or seal. Where only agreed criteria are met, a separate finding addresses whether reliability for the claim is established on another basis. | `agreed_use_iff`, `equivalence_iff`, `statutory_suffices`, `agreement_and_pending_basis` |
| Article 15, second sentence | Awareness of possible compromise already triggers both duties. Prompt notice to all relevant parties leaves a separate breach if use of the creation data continues. | `gaps_iff`, `possible_loss_notice_only` |
| Articles 20(1), 27 | Information supplied when applying for a certificate must be truthful, complete and accurate. Any deficiency suffices for a breach. Unrelated loss suffered by a relying party or provider cannot establish the signatory’s liability on this ground. | `gap_iff`, `missing_information`, `signer_iff`, `unrelated_loss` |
| Article 28 | If a signatory or relying party suffers loss from relying on the certification service in a civil activity, the provider is liable when unable to show absence of fault. Pending assessment of proof leaves this conclusion open. | `provider_iff`, `proof_changes_result` |

The model assumes that the provisions apply to the civil activity. Check the signature, document and parties under Articles 2, 3 and 34 and any third-party certification requirement under Article 16. An agreement to use electronic signatures need not specify reliability criteria. The reach of agreed criteria between the parties and against third parties requires separate review. Technical findings cannot determine the validity of the entire transaction.

Check one claimant, defendant and cause of loss at a time. Article 27 is read as allowing each of the two types of injured party to claim separately. Its wording leaves room for debate about the reach of the negative across notification and cessation. The model therefore does not use either Article 15 gap alone to establish liability. Safekeeping, other fault, damages and apportionment remain outside scope.
