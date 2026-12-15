---

## Law on Science and Technology Progress · IP from publicly funded science and technology plan projects

[PRC Law on Science and Technology Progress](https://www.most.gov.cn/xxgk/xinxifenlei/fdzdgknr/fgzc/flfg/202201/t20220118_179043.html) (second revision adopted and promulgated 2021-12-24, effective 2022-01-01). Module `CnLaw.Semantics.Administrative.SciTechProgress.ProjectIP`, theorem prefix `CnLaw.Semantics.SciTechProgress`. The quotations from Article 32(1)–(3) and both paragraphs of Article 34 match `lexifina/china-law@8cfb75cf`.

| Provision | What the model checks | Theorems |
| --- | --- | --- |
| Art. 32(2), latter part | The State may use IP covered by paragraph 1 free of charge if it has gone unused within a reasonable period without justification. Unresolved justification leaves this ground open. | `inactivity_iff` |
| Art. 32(2)–(3) | Justification defeats the paragraph 2 ground. Even after use, paragraph 3 permits free use by the State if the project undertaker lawfully acquired the covered IP and the statutory need is established. | `state_use_iff`, `justified_use` |
| Art. 34(1)–(2) | Transfer to an overseas organization or individual and an exclusive licence to either require approval for covered project IP. Domestic first use is encouraged. Absent a transfer, a non-exclusive licence falls outside this clause. Unresolved exclusivity leaves a confirmed licence pending. | `approval_iff`, `approval_excluded_iff`, `licence_boundary` |
| Art. 34(2), latter part | A special rule in a law or administrative regulation governs the approving authority if applicable. Otherwise the project management agency rule applies. A covered overseas transfer still requires approval when the applicable authority rule remains unresolved. | `authority_paths`, `authority_pending` |

Assess one right and transaction at a time. Article 32(1) supplies only the subject matter here. The reasonable period, justification, lawful acquisition and the paragraph 3 need as a whole require external findings. No fixed day count, actual State use, licensing terms for others or annual reporting compliance is inferred. Article 34 requires separate findings on project origin under paragraph 1 and the overseas counterparty under paragraph 2. Exclusion here establishes neither transaction validity nor exemption from other approvals. No normative conflict was established within the model.
