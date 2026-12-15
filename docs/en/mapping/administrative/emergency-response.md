---

## Emergency Response Law · False information and liability

[Emergency Response Law of the PRC](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=100335), revised 2024-06-28, effective 2024-11-01. Articles 7(2), 96 and 97 match the corresponding text in `lexifina/china-law@8cfb75cf`. New module `CnLaw.Semantics.Administrative.EmergencyResponse.FalseInformation`, theorem prefix `CnLaw.Semantics.EmergencyResponse`.

| Provision | Testable rule | Theorems |
| --- | --- | --- |
| Art. 7(2), first sentence | An entity or individual breaches the prohibition by fabricating false information about an emergency or intentionally disseminating it. Incompleteness alone does not establish falsity. | `ban_iff` |
| Arts. 7(2), first sentence, and 97 | Fabrication without dissemination breaches the prohibition but falls short of the trigger for an order to correct and a warning. Given fabrication, uncertainty about dissemination leaves that trigger unresolved. | `fabrication_without_spread`, `spread_boundary` |
| Art. 97 | For dissemination of such false information in violation of this Law, either fabrication or knowledge of falsity suffices. For an intentional disseminator who did not fabricate it, knowledge still requires evidence. | `warning_iff`, `knowledge_boundary` |
| Art. 97 | Causing serious consequences triggers the branch for suspension of business or licence revocation. Disciplinary action separately concerns a directly responsible public official. Neither branch is established without the underlying trigger. | `suspension_or_revocation_iff`, `discipline_iff`, `no_additional_without_basis` |

**For legal review** — Assess violation of this Law, intent and knowledge separately for the same conduct and information. Do the two clauses following the semicolons independently qualify the underlying conduct? The distinction for fabrication alone implies no general immunity and is not classified as a defect. Government clarification duties, individual sanction choices and competing laws are outside the new model.

**Backfill** — [PR #1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771), module `CnLaw.Semantics.Administrative.FixedFines.Administrative`, prefix `CnLaw.Semantics.FixedFine.EmergencyResponse`. Article 96(1), items 1 and 2, gives candidate fines only where the relevant entity's omission causes an emergency of the 较大 level or higher. The ordinary RMB 50,000–200,000 and especially serious RMB 200,000–1,000,000 bands intersect only at RMB 200,000 (`admissible_iff`, `edges1`, `edges2`, `common_positive_iff`). This excludes items 3 and 4 and the comparison with heavier penalties under other laws in paragraph 2.
