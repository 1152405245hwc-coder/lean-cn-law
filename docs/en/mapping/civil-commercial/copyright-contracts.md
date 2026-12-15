---

## Copyright Law · Textbooks, partial assignments and remuneration

The [2020 third amendment published by the National Copyright Administration](https://www.ncac.gov.cn/xxfb/flfg/flfg_532/202103/t20210309_50530.html) took effect on 1 June 2021. National entry `cn_03_004`. The [model and quotations](../../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/CopyrightContracts.lean) use `CnLaw.Semantics.CopyrightContracts`. Assess each right in the same work and transaction separately.

| Provision | Scenario and boundary | Public theorems |
| --- | --- | --- |
| Art. 26(1) | Using another person's work requires a licence contract absent a statutory exception. An unresolved exception prevents confirmation. | `licence_due_iff`, `exception_pending` |
| Arts. 25(1), 26(1) | For a textbook compilation, verify statutory purpose, prior publication, work type and extent of use. If all hold, the licence exemption and payment duty coexist even if another exception is unresolved. Another exception can remove the general licence requirement without establishing the Art. 25 duty. | `textbook_fee_iff`, `textbook_no_licence_but_fee`, `textbook_other_exception` |
| Arts. 10(3), 27(1) | Even a partial assignment of rights in Art. 10(1) items 5 through 17 inclusive requires writing. Item 4 falls outside that range. A missing index, 0 or 18 and above leaves classification unresolved. | `transfer_range_iff`, `outside_index`, `writing_iff`, `unknown_index`, `partial_transfer_edges` |
| Art. 29 | Without an express grant or other consent the other party may not exercise that right. A proposed assignment of item 12 requires writing. If the final agreement omits the right and consent is unknown, the bar remains unresolved. | `exercise_bar_iff`, `consent_changes_result`, `writing_and_exercise` |
| Art. 30 | The second sentence requires the joint official remuneration standard when payment is due for use and the agreement is found unclear. Missing evidence alone cannot establish ambiguity. | `mandatory_standard_iff`, `fee_unresolved` |

Article 25 is evaluated at statute level. Attribution, work title and other rights still need checking before publication. Articles 2–3 of the [textbook payment rules](https://www.ncac.gov.cn/xxfb/flfg/bmgz/202410/t20241015_869494.html), effective 1 December 2013, address textbook types, length and prior objections. Their list differs from the amended Act. The model leaves the prior-objection exception in the earlier rules for separate legal review and does not establish lawful use in a particular case.

Article 27 here addresses neither contract validity nor the form of a licence. Removing the Art. 29 bar alone gives no affirmative permission. Article 30 leaves the options in its first sentence open and does not set an assignment price. Articles 2 and 15 of the [written works payment rules](https://www.ncac.gov.cn/xxfb/flfg/bmgz/202410/P020241015611738263184.pdf) separately address absent agreements and textbooks. Verify work type and use before applying them. No amounts are computed.
