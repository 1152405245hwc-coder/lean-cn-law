---

## Securities Investment Fund Law · Prohibited uses of fund property and related-party procedures

Article 73 of the Securities Investment Fund Law as amended in 2015, with Articles 32(1)(iv) and 33 of the [CSRC operational measures](https://www.csrc.gov.cn/csrc/c106256/c1653978/content.shtml). Part of the statute track [#2161](https://github.com/lean-cn-law/lean-cn-law/issues/2161). Registry ID `cn_03_018`. The [model](../../../../CnLaw/Semantics/CivilCommercial/SecuritiesFunds/ProhibitedActs.lean) is `CnLaw.Semantics.SecuritiesFunds.ProhibitedActs`.

| Provision | Test and boundaries | Public theorems |
| --- | --- | --- |
| Law art. 73(1) | Items (i), (iii), (v), (vi) and (vii) are prohibited outright. Item (ii) applies only where lending or guaranteeing violates applicable rules. Item (iv) bars trading other fund units unless the CSRC provides otherwise. | `unconditional_items`, `lending_prohibited_iff`, `other_funds_exception_iff` |
| Law art. 73(1)(iv) and Measures art. 32(1)(iv) | The Measures allow a fund to hold other funds (excluding money market funds) within 10% of NAV and allow funds of funds to hold other funds. If that permission counts as the CSRC providing otherwise, holding within the limit is not prohibited; on a literal reading it remains prohibited. Both readings are modelled and a divergence witness is given, without deciding between them. | `readings_agree_when_csrc_allows`, `readings_disagree_witness` |
| Measures art. 33 | A related-party transaction requires prior custodian consent and disclosure. A major related-party transaction also requires board review and approval by at least two thirds of the independent directors. "At least two thirds" is inclusive: 2 of 3 suffices, 3 of 5 does not. Zero independent directors fails. | `related_requires_prior_consent`, `related_requires_disclosure`, `major_requires_board`, `nonmajor_iff`, `two_thirds_boundary`, `procedure_is_necessary_not_substantive` |

The model does not decide what counts as a major interest or a major related-party transaction, nor the substantive requirements of putting holders' interests first and preventing conflicts of interest. The board's duty to review related-party matters at least every half year is ongoing and not modelled. Measures art. 54 refers punishment for breaching art. 33 to Law art. 130, whose text addresses art. 73(1)(vi); that cross-reference is left for review.
