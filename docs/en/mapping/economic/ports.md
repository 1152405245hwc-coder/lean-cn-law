---

## Port Law · Licensing, concurrent operations by tally operators and gain-based fines

[Port Law of the PRC, MOFCOM text](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=66097) (adopted 28 June 2003, effective 1 January 2004, third amendment effective 29 December 2018, `cn_05_034`). All five passages match `lexifina/china-law@8cfb75cf` including punctuation.
Module `CnLaw.Semantics.Economic.Ports.Operation`, theorem prefix `CnLaw.Semantics.Ports.Operation`. One operator may conduct several activities. Facts may be established, negated or undetermined.

The lists map the business categories in Art. 22(3), the two restricted categories in Art. 25(3) and the two grounds in Art. 49. The remaining licensable operations share one input. Anonymous examples check operating scenarios, the three threshold amounts and proposed fines.

| Provision | Application and effect | Theorems |
| --- | --- | --- |
| Art. 22(1), (3) | Cargo handling, warehousing or lighterage in the port area each require a written application to the port authority for a licence. Facilities, passenger services, towage and other licensable operations under the open list are assessed separately. | `permitDue_iff` |
| Art. 25(2), (3) | Tally operators must file as prescribed. Reading the list in Art. 49 alongside “和”, either concurrent handling or warehousing is prohibited even after filing. Lighterage alone falls outside this pair. | `filing_iff`, `concurrent_iff` |
| Art. 49 | Unlicensed operations or prohibited concurrent operations trigger a port authority order to stop unlawful operations and confiscation of unlawful gains. Failure to file alone does not trigger this article. Lighterage alone with licence status unknown leaves the outcome open. | `enforcement_iff` |
| Art. 49 fines | Once triggered, gains below CNY 100,000 carry a fine of CNY 50,000–200,000. At or above that threshold the fine is 2–5 times gains, endpoints included. Confirmed zero falls in the lower band. Unknown gains leave the band unresolved. The fixed band agrees with the shared checker. | `fineFits_iff`, `missing_gain`, `fixed_equivalence` |
| Art. 49 boundary | Gains of CNY 99,999.99, 100,000 and 100,000.01 give ranges of [50,000, 200,000], [200,000, 500,000] and [200,000.02, 500,000.05] respectively. Both bounds are nondecreasing. The bands share only CNY 200,000 and only when higher-band gains equal CNY 100,000. | `band_order`, `cross_band_iff` |

**Pending legal review**　A one-fen increase to the threshold raises the minimum by CNY 150,000 and the maximum by CNY 300,000. This is a possible policy step (`constructiveLeave`), with no finding of legislative defect. Please review the single-activity reading and ordinary fine treatment of confirmed zero gains.
[Port Operation Management Provisions](https://xxgk.mot.gov.cn/gz/202112/t20211222_3632500.html) (sixth amendment, 20 December 2020), Arts. 16–17, provide context for filing and concurrent operations. Regulatory penalties, special port regimes, business registration, individual relief and overlapping sanctions are outside the model. Independent Norm comparison remains pending.
