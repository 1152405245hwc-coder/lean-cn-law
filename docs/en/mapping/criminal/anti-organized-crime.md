---

## Anti-Organized Crime Law · Emergency measures and liability for failure to assist

[PRC Anti-Organized Crime Law](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_585ed2375e814e0e89d604acc1e25918.html) (adopted 2021-12-24, effective 2022-05-01). The quotations for Arts. 27(2) and 71 match `lexifina/china-law@8cfb75cf`. Module `CnLaw.Semantics.Criminal.AntiOrganizedCrime.Emergency`, theorem prefix `CnLaw.Semantics.AntiOrganizedCrime`.

| Provision | Scenario and boundary | Theorems |
| --- | --- | --- |
| Art. 27(2) | Police checking leads on mafia-type organized crime identify an urgent risk of loss or transfer of case property. Approval must come from the head of a public security organ at or above the level of a city divided into districts. County approval alone fails. A proposed 172800 seconds passes, one second more fails. | `permission_iff` |
| Art. 27(2) | Immediate lifting is due at expiry, at 48 hours, or when the grounds cease, whichever comes first. A 60-second term expires at second 60 even if cessation remains unknown. | `release_iff`, `pending_iff` |
| Art. 71 referring to Art. 27 | Emergency payment stops and temporary freezes appear on both lists. Temporary seizure appears only on the emergency list. Police must order correction when a financial institution or other relevant entity fails to assist with a listed measure taken under Art. 27. | `scope_difference`, `correction_iff` |
| Art. 71 | Refusal to correct triggers both fines. The entity range is 5000000 to 20000000 fen. Each directly responsible manager or other directly responsible person has a cap of 5000000 fen. One fen outside fails. With other conditions met and amounts in range, unresolved refusal remains unresolved. | `fine_iff`, `refusal_pending` |

Time runs from imposition in verified whole seconds without truncation. A zero term expires immediately. Zero fen meets the express personal ceiling alone and does not establish a valid fine. Discretion to recommend discipline in serious cases remains outside scope. Review how defects in approval or duration affect liability under Art. 71. The list difference alone establishes no defect.

[Art. 30 of the police rules on combating organized crime](https://gat.hunan.gov.cn/gat/ztzl2/fzyd/flfg/202208/t20220831_28412855.html) (effective 2022-10-01) also requires opening an investigation before expiry when filing conditions are met and completing freezing or seizure procedures. The lifting test covers the original emergency measure only. Subsequent measures require separate assessment.

**Backfill** · [#1718](https://github.com/lean-cn-law/lean-cn-law/pull/1718) contributed `CnLaw.Findings.NationalAudit.CriminalProcedural.antiOrganizedCrime_art36_art37_evil_force_ringleader_omitted`, registered once under Art. 37 with Art. 36 cross-referenced. Lead `4dd33cb53ecf` compares only the role of a ringleader of an evil-force organization. Art. 36 imposes sentence conditions for commutation and addresses parole separately. Absence of that label from Art. 37 neither excludes other notice duties nor establishes a legislative omission.
