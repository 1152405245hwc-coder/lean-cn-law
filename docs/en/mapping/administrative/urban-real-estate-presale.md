---

## Urban Real Estate Administration Law — Presale conditions, contract filing and enforcement

The [Urban Real Estate Administration Law of the PRC](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/zfjcs/art/2023/art_4f2801aad61c4e44b2d65ac46811b29f.html) (`cn_04_021`) was amended for the third time on 2019-08-26. The [amending decision](https://fgs.moa.gov.cn/flfg/201908/t20190828_6323306.htm) took effect on 2020-01-01. The wording and punctuation of Articles 45 and 68 match lexifina/china-law@8cfb75cf.
The module and namespace are `CnLaw.Semantics.Administrative.UrbanRealEstate.Presale`. The checks cover only this statute.

| Provision | Scope | Public theorems |
| --- | --- | --- |
| Art. 45(1)(3) | Compute funds invested and total construction investment in fen for the units offered for presale. For a positive total, four times the investment must reach or exceed the total. Missing amounts or a zero total leave the ratio undetermined. | `investment_iff`, `investment_shortfall_iff`, `investment_unknown_iff`, `one_fen_over_budget` |
| Art. 45(1)(1)–(4) | All are required. Pay the land grant premium in full, obtain the land use certificate, hold a construction project planning permit, meet the investment threshold, fix the construction schedule and completion and delivery date, register the presale with the housing authority of a government at or above county level and obtain proof of permission. | `eligible_iff`, `presale_boundary` |
| Art. 45(2)–(3) | The seller must file the contract with both the housing and land authorities at or above county level under national rules. Check separately whether proceeds went to the relevant construction project. | `filing_iff`, `separate_duties` |
| Art. 68 | An actual presale with at least one confirmed failure under Art. 45(1) requires the housing authority at or above county level to order presales to stop and confiscate unlawful gains. It may also impose a fine. | `enforcement_iff`, `no_presale`, `permit_and_unknown`, `separate_duties` |

**Synthetic cases** With all other conditions met and a total of 100 fen, 24 falls short while 25 and 26 qualify. One fen suffices for a total of 4 but falls short for 5. For an actual presale at 25/100, confirmed absence of permission triggers Article 68 while unverified permission leaves the outcome open. At 24/100, the shortfall suffices even if permission remains unverified.

**Review limits** When paragraph 1 is satisfied, filing only with the housing authority and misusing proceeds do not by themselves trigger Article 68. Reviewers should check evidence of both filings under integrated procedures and how phased projects allocate investment. Contract validity, amounts of unlawful gains, fine ranges and licensing requirements under other rules are outside scope.
