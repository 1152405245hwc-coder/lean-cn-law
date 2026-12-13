---

## National Defense Mobilization Law · Civilian service obligations

[Ministry of National Defense text](https://www.mod.gov.cn/gfbw/fgwx/16482045.html) of the National Defense Mobilization Law of the PRC, revised and promulgated on 2026-08-28, effective 2026-10-01 under Article 82. Article 57(1) and Article 58 in the [Beijing Municipal National Defense Mobilization Office text](https://gdb.beijing.gov.cn/rf_zwgk/2024zcwj/2024_flfg/202608/t20260831_4843629.html) and the pinned mirror `lexifina/china-law@8cfb75cf` match the Ministry text, including punctuation.

Module `CnLaw.Semantics.Administrative.DefenseMobilization.CivilianDuty`, theorem namespace `CnLaw.Semantics.DefenseMobilization`. Each evaluation concerns one citizen and one task externally classified under Article 57(2). Facts may be established, negated or undetermined.

| Provision | Scenario and boundary | Public theorems |
| --- | --- | --- |
| Article 58(1), opening clause | `ordinary` uses completed years. The inclusive ranges are 18–60 for men and 18–55 for women. Age 17 falls outside both, as do 56 for women and 61 for men. A missing age leaves this route undetermined. | `ordinary_iff`, `missing_age` |
| Article 58(1), items 1–7 | `groundStatus` checks qualifying care and related work, compulsory education work, pregnancy, maternity or nursing, illness preventing service, loss of capacity for work, an intergovernmental post together with an applicable treaty or agreement exemption, and other exemptions decided by a government at or above county level. Any one ground defeats the duty. | `international_iff`, `exemption_blocks` |
| Article 58(1)–(2) | `duty` requires all seven exemptions to be ruled out. Where the ordinary age condition cannot be established, both a technical or skilled professional with special expertise and a qualifying specific task are required. | `duty_iff`, `special_route_iff` |
| Article 57(1) | `mayMobilize` also checks a national decision to implement mobilization, a government at or above county level and implementation need. Permission alone does not establish actual designation. | `mayMobilize_iff` |

**Comparison for review** A 61-year-old male specialist undertaking a qualifying task holds an intergovernmental post. The other six grounds are ruled out. As the treaty or agreement exemption changes from negated to undetermined to established, the Article 58 duty changes from established to undetermined to negated. Even where the duty holds, Article 57 still requires the national decision.

The scope of institutions and jobs under item 1 and the link between expertise and task require external assessment. The literal reading of paragraph 2 removes both age limits without adding a minimum. Compare [Article 61 of the Law on the Protection of Minors, amended in 2024](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_54358c05e57642ab895176413f7cd4d7.html). Whether an assignment involves hiring within that provision requires separate review. The model leaves actual assignment under other laws, organizations, penalties and benefits outside its scope. No conflict or legislative defect is asserted.
