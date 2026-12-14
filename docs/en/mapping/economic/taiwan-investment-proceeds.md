---

## Investment by Taiwan Compatriots · Disposition, reinvestment and remittance

[Law of the PRC on the Protection of Investment by Taiwan Compatriots, second amendment of 28 December 2019](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_cc91604ef2b44c45a63e8d79d241046f.html) (`cn_05_018`). The amending decision took effect on 1 January 2020 under [Presidential Order No. 41](https://www.cac.gov.cn/2019-12/28/c_1579070944286804.htm).
Module and theorem prefix `CnLaw.Semantics.Economic.CrossStraitInvestment.Proceeds`. Investor status is established separately. Each query concerns the same asset or funds. Categories may overlap. Facts may be established, negated or undetermined.

| Provision | Boundaries tested | Public theorems |
| --- | --- | --- |
| Art. 5 | Invested property, industrial property rights, investment returns and other lawful rights and interests are covered. Transfer and inheritance have separate legal requirements. Excluding the first three categories leaves the result open if the residual category is unresolved. | `disposition_iff`, `unlisted_right`, `independent_paths` |
| Art. 6 ¶¶1–2 | Other forms of contribution require case-specific assessment. The source of investment returns under paragraph 2 can be established while the form under paragraph 1 remains unresolved. | `investment_iff`, `residual_and_returns` |
| Arts. 5 and 6 ¶1 | Both provisions list industrial property rights. Eligibility as a form of contribution does not establish legal compliance for transfer or inheritance. | `industrial_property` |
| Art. 10 | Check lawfully obtained investment returns, other lawful income and funds after liquidation separately. If returns are the sole basis and lawful acquisition is unclear, even an otherwise eligible destination remains unresolved. Starting liquidation alone does not establish post-liquidation funds. | `remittance_iff`, `pending_return`, `liquidation_boundary` |
| Arts. 6 ¶2 and 10 | Funds after liquidation confirmed to be distinct from investment returns can qualify for remittance to Taiwan without qualifying as returns for reinvestment. Conversely, lawful investment returns can fall under Art. 6 ¶2 while neither remittance route meets its conditions. | `remittance_without_returns`, `reinvestment_without_remittance` |

The other income and post-liquidation categories include an assessment of the investor's lawful entitlement. The legal requirements for each remittance destination are checked separately. Investor status, market access, liquidation distributions, foreign exchange procedures and transaction validity are outside the model. Exclusion from Art. 6 ¶2 leaves paragraph 1 open for assessment. Independent source comparison and legal review remain pending.
