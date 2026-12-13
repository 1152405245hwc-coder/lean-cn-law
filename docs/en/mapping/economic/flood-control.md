---

## Flood Control Law · Emergency declarations, obstruction removal and requisition

[PRC Flood Control Law](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=51433) (`cn_05_028`, effective 1 January 1998, third amendment of 2 July 2016). The text and punctuation of Arts. 33, 41, 42, 45, 52, 53, 57, 58 and 62 match the corresponding paragraphs in `lexifina/china-law@8cfb75cf`.
Module `CnLaw.Semantics.Economic.FloodControl.Emergency`, theorem prefix `CnLaw.Semantics.FloodControl.Emergency`. Facts can be established, negated or undetermined. A negative result excludes only the route under examination.

The typed lists map the express terms in Arts. 41, 42 and 45. Article 42 expressly includes other river crossings. Article 45(2) names three property categories without resolving the reach of “等”. Anonymous examples retain the declaration, removal, emergency disposal and aftercare checks.

| Provision | Test and boundaries | Theorems |
| --- | --- | --- |
| Art. 41(2) | The relevant flood control command of a government at or above county level may declare an emergency flood control period. Any one trigger suffices. River or lake conditions approach the guaranteed level or safe discharge, a reservoir approaches its design flood level, or flood control works face major danger. All negative rules out this route. One unknown with the rest negative leaves it open. | `mayDeclare_iff`, `actor_difference` |
| Art. 42(1) | For a river or lake obstruction impeding flood discharge, the command orders the party responsible to clear it by a deadline. Only failure to clear it past that deadline triggers organized compulsory removal at that party’s expense. Timely compliance or a deadline still pending excludes this stage. | `clearance_iff` |
| Art. 42(2) | During the emergency period, the national command may act directly on bridges, approaches, wharves and other river crossings causing serious backwater or blockage. Basin or provincial commands need its authorization. Unknown authorization remains open. No missed deadline is required. | `disposal_iff` |
| Art. 45(1) | During the emergency period a command may requisition supplies, equipment, transport and personnel within its jurisdiction for flood control needs. Eligibility to declare does not establish entry. | `mobilization_iff`, `declaration_not_entry` |
| Art. 45(2) | For property actually requisitioned under para. 1, the end of the flood season marks the time for prompt return. Damage or inability to return raises compensation or other handling. Both flags can hold for damaged but returnable property. No compensation due date, method or amount is computed. | `aftercare_iff` |

**Legal review item** (provisional `interpretiveGap`). [Art. 23 of the Flood Control Regulations](https://xzfg.moj.gov.cn/front/law/detail?LawID=1586) (second revision of 8 January 2011, [text](https://swj.sz.gov.cn/xxgk/zfxxgkml/lsgd/zcfg/content/post_2946475.html)) names a local government at or above county level and provides for reporting. Hold river conditions near the guaranteed level and urgency fixed. Switching between command-only and government-only capacities reverses the express actor matches. Review signature, attribution and reporting before inferring any lack of authority or conflict. Differences in reservoir criteria and urgency remain open. Compare Art. 32 on requisition and review the timing of handling damage before season end. Traffic control, land use for earth removal and tree felling are outside the model.

### Earlier evidence registered here

Each theorem is registered once, using the liability provision for paired articles. The original assumptions and review identifiers are retained. These are review leads.

| Provision | Origin and limits | Theorems |
| --- | --- | --- |
| Art. 57 | [#1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771) · `CnLaw.Semantics.FixedFine.FloodRemedy`. For the specified breach affecting flood discharge where remediation remains possible, omission is discretionary or a fine of 1,000,000 to 10,000,000 fen inclusive is available. One fen beyond either end falls outside. | `admissible_iff`, `edges1` |
| Arts. 52, 62 | [#1718](https://github.com/lean-cn-law/lean-cn-law/pull/1718) · `CnLaw.Findings.NationalAudit.Economic`, also for the next two rows. #15 tests private actors assuming disciplinary measures apply only to public officials. Other liability remains open. | `flood_art52_art62_private_actor_sanction_gap` |
| Arts. 33, 58 | #28 tests omitted plan content and non-flat roofs against the existing enumeration of penalized conduct. | `flood_art33_art58_omits_plan_content_and_flat_roof` |
| Arts. 53, 57 | #72 demonstrates overlap given serious impact on flood control, impact on flood discharge and feasibility of remediation together, then exclusivity under a hypothetical amendment. Art. 53 refers to impact on flood control. The proof does not independently test all its conditions. | `flood_art53_art57_severe_yet_remediable_overlap` |
