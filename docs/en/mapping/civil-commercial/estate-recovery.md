---

## Enterprise Bankruptcy Law · Capital calls and recovery from insiders

[PRC Enterprise Bankruptcy Law](https://xzfy.moj.gov.cn/c/2021-01-06/487747.shtml), adopted 2006-08-27, effective 2007-06-01 (`cn_03_020`), Arts. 35 and 36. Module `CnLaw.Semantics.CivilCommercial.Bankruptcy.EstateRecovery`, namespace `CnLaw.Semantics.Bankruptcy.EstateRecovery`. The administrator must be legally entitled to exercise the relevant powers.

| Provision | Testable boundary | Theorems |
| --- | --- | --- |
| Art. 35 | Court acceptance and investor status must be established. The unpaid balance is callable regardless of maturity. Merely filing is insufficient. | `demand_iff`, `maturity_irrelevant`, `acceptance_required` |
| Art. 35 | For one assessed cash subscription, missing payment evidence cannot be treated as zero. Full payment leaves no balance, excess requires review and a 1-fen shortfall is callable. | `paid_unknown`, `no_positive_balance`, `last_fen` |
| Art. 35 | Of 10,000 fen subscribed and 4,000 paid, 6,000 remain. A further positive payment smaller than this balance reduces the call by that amount. | `partial_payment` |
| Art. 36 | A director, supervisor or senior manager qualifies. Excluding all three removes both grounds here. Check abnormal income obtained through office and misappropriated property separately. | `income_iff`, `property_iff`, `no_office` |
| Art. 36 | A supervisor's misappropriation can be established while the role of office in obtaining income remains unresolved. The former does not prove the latter. | `supervisor_paths`, `income_not_property` |

**Scope.** `none` means no positive call can be determined. Investor status, subscription and paid amount are independent findings. Withdrawn contributions, valuation in kind, setoff and interest are outside scope. For Article 36 the administrator is acting after acceptance. Misappropriation is a separate legal finding. Possession alone is insufficient.

[SPC Bankruptcy Interpretation II](https://www.court.gov.cn/fabu/xiangqing/282631.html), amended 2020, effective 2021-01-01, Art. 20(1) addresses defenses including maturity in contribution litigation. Article 24 requires separate findings under Art. 2(1) of the Law, use of office and type of income. Bonuses and wages are not automatically classified as abnormal. Ranking of claims after restitution is separately addressed in `Bankruptcy.Basic`.
