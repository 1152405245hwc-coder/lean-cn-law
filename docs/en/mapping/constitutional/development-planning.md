---

## National Development Planning Law · Adjustments after publication

The [National Development Planning Law of the PRC](https://qspfw.moe.gov.cn/html/sublaws/20260313/23924.html) was adopted, promulgated and effective on 12 March 2026 (Presidential Order No. 72). Article 2(2) defines the national plan to include long-term goals proposed as needed. The Chinese text of that paragraph, Article 20(2) and both paragraphs of Article 21 matches the `lexifina/china-law@8cfb75cf` mirror verbatim.

Module `CnLaw.Semantics.Constitutional.DevelopmentPlanning.Adjustment`. Theorem prefix `CnLaw.Semantics.DevelopmentPlanning`.

| Provision | What the model checks | Theorems |
| --- | --- | --- |
| Art. 21(1) | An assessment during implementation finds a need for adjustment. The State Council proposes a scheme, obtains consent from the CPC Central Committee and submits it to the NPC Standing Committee for review and approval. The Standing Committee reviews and approves it. With at most five events, only this complete sequence passes. Inserting records preserves an existing sequence. | `shortest_route`, `route_preserved`, `consent_boundary` |
| Arts. 20(2) and 21(1) | The check flags an actual adjustment to a published plan when the complete prior record lacks that sequence. Without recorded approval, an incomplete history leaves the procedure unresolved. If no adjustment occurred, this prohibition is not engaged. | `missing_iff`, `without_approval` |
| Art. 21(2) | An approved scheme requires both timely publication and a report to the next NPC session. A confirmed failure of either duty defeats joint compliance. | `duties_iff`, `failure_iff`, `session_boundary` |

**Synthetic boundaries.** In a five-event record, consent after submission fails the order check even with eventual approval. Post-approval duties remain independently reviewable. Session 1 is the first NPC session after approval, and 0 the session in progress at approval, if any. Given timely publication and a complete reporting record, reports at 0 and 2 cannot replace a report at 1. A report at 1 with unresolved timeliness leaves joint compliance unresolved.

**For review.** Verify chronology, scheme identity and the validity of each event. Finding a complete sequence does not establish that earlier irregularities were cured or determine legal effect. Review when resubmission concerns the same scheme and how timeliness is assessed. The model sets no fixed day count, infers no further liability and identifies no legislative defect.
