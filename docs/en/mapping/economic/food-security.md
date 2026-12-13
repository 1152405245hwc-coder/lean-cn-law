---

## Food Security Law · Protection of standing grain crops and the fine ceiling

[PRC Food Security Law, official text hosted by SAMR](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_a42c9f9bfd5c4cdb9b7a4823a204f015.html) (adopted 2023-12-29, effective 2024-06-01 under Art. 74). Art. 53(2) and Arts. 68 and 70 match the corresponding text in `lexifina/china-law@8cfb75cf`, including punctuation.

Module `CnLaw.Semantics.Economic.FoodSecurity.Seedlings`, theorem prefix `CnLaw.Semantics.FoodSecurity.Seedlings`.

| Provision | What changes the outcome for the same incident? | Theorems |
| --- | --- | --- |
| Art. 53(2) | Intent, actual damage, cultivation on cropland and protected young grain crops must all be established. Paragraph 2 does not repeat the producer qualification in paragraph 1. Unknown intent leaves the result open unless another element is disproved. | `ban_iff`, `intent_pending_iff` |
| Art. 70, first clause | Upon breach, the agriculture and rural affairs department of a local people's government at county level or above must order cessation even in a non-serious case. | `stop_iff` |
| Art. 70, second clause | In serious cases the same authority may impose a fine. Prior refusal to comply is unnecessary. A fine remains discretionary. | `fine_power_iff` |
| Art. 70, second clause | A positive proposal requires authority and cannot exceed five times the value of the damaged crops. Missing valuation leaves a positive proposal pending unless authority is ruled out. | `positive_iff`, `missing_value` |
| Art. 70, second clause | A positive amount exists precisely with authority and positive value. One fen above the ceiling fails. | `exists_positive_iff`, `above_cap` |

Amounts use integer fen. With authority and a value of 1 fen, proposals of 1, 4 and 5 fen meet the ceiling, while 6 exceeds it. Zero denotes no positive proposal and implies no statutory minimum. Zero valuation tests arithmetic only. Seriousness, crop classification and valuation methods require case-specific review. The model leaves Art. 73(2) application by reference, territorial jurisdiction, general exemptions and actual discretion open. No statutory conflict was established.

**Art. 68 backfill** from [PR #1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771), module `CnLaw.Semantics.Administrative.FixedFines.Economic`, theorem prefix `CnLaw.Semantics.FixedFine.GrainInfrastructure`. For government-funded grain distribution infrastructure, a listed infringement triggers the fine branch only after the deadline with neither restoration nor another remedy (`admissible_iff`). Individuals face CNY 5,000–50,000 (`edges1`), entities CNY 50,000–500,000 (`edges2`). Only CNY 50,000 falls in both bands (`common_positive_iff`). The existing model is unchanged. Its remedial conditions do not carry over to Art. 70.
