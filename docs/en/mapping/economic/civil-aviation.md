---

## Air carriage objections, recipients and the bar to claims

[PRC Civil Aviation Law](https://www.caac.gov.cn/XXGK/XXGK/FLFG/202512/t20251227_229597.html), revised 27 December 2025, [effective 1 July 2026](https://www.caac.gov.cn/XWZX/MHYW/202512/t20251228_229598.html). National ID `cn_05_024` uses the effective date. On 14 December 2026 the CAAC text of Arts. 50, 51, 142 and 148, formatted as mirror Markdown, matched all four Git blobs at `lexifina/china-law@8cfb75cf` without variants.

New module and namespace `CnLaw.Semantics.Economic.CivilAviation.Objections`. The chapter must apply and the passenger or consignee and carrier roles must be verified. Assess loss and delay separately even on the same journey.

| Provision | Model and public theorems | Facts that change the result |
| --- | --- | --- |
| Art. 142(2) | `timing`, `loss_iff`, `loss_window` | Objections must follow discovery of loss. On day 7 after receipt both checked baggage and cargo are within time. On days 8–14 only cargo is within time. Both are late on day 15. Discovery does not restart the clock. |
| Art. 142(2) | `delay_iff`, `missing_clock` | Delay runs from placement at the recipient’s disposal. Day 21 qualifies and day 22 does not. Receipt cannot substitute for disposal. A missing clock leaves timing unresolved unless a loss objection is known to fail the discovery condition. |
| Art. 148 | `recipient`, `recipient_difference` | Objections have equal effect with either carrier. Only the contracting carrier qualifies for Art. 123 instructions. Uncertain classification leaves the actual carrier’s eligibility unresolved. |
| Arts. 142(2)–(4), 148 | `compliant_iff`, `compliant_precludes_bar` | A compliant objection is timely and written. One such record for the same matter excludes the paragraph 4 bar. |
| Art. 142(4) | `claimBar`, `bar_iff`, `bar_excluded_iff` | After expiry, the bar requires both confirmed absence of timely objection and ruled-out carrier fraud. Fraud independently defeats the bar. If timely objection is absent and fraud uncertain, the result remains open. |

The event is day 0. Inputs are verified day counts. Extensions, non-delivery remedies, prima facie evidence under paragraph 1 and Art. 143 limitation are outside scope. One failed attempt cannot establish absence of timely objection. A timely oral objection alone fails the writing test. Its effect under paragraph 4 awaits legal review, so pass an unresolved timing status for the overall record pending that assessment. Removing this bar does not guarantee success. No new confirmed defect or independent Norm comparison.

Backfill from [#1718](https://github.com/lean-cn-law/lean-cn-law/pull/1718) registers `CnLaw.Findings.NationalAudit.Economic.civilAviation_art50_art51_single_pilot_no_deputy` once under Art. 50 with Art. 51 cross-referenced. [Review lead #64](../../../../reports/national_300_semantic_audit/05_economic.md#L814) concerns in-flight incapacity of a sole pilot when no other aircrew are required. The proof establishes only that a singleton roster lacks a second person. Other arrangements remain open.
