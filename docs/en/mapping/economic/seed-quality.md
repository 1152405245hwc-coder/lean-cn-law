---

## Seed Law — classification, fines and licence revocation

[PRC Seed Law](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_3c122cd0aad3449ba5db0d64302f43c4.html) (`cn_05_031`), third amendment of 2021-12-24, [effective 2022-03-01](https://www.forestry.gov.cn/c/www/gkzcfgdt/105300.jhtml). Article 48 and paragraph 1 of Articles 74 and 75 match `lexifina/china-law@8cfb75cf` in wording and punctuation after joining item lines. Module and namespace: `CnLaw.Semantics.Economic.SeedLaw.Quality`.

Art. 48(2) and (3) map four and three conditions through `fakeMapping` and `inferiorMapping`. `classify` uses both lists. The synthetic tests below are anonymous Lean examples.

| Provisions | Scope | Public theorems |
| --- | --- | --- |
| Art. 48 | Passing off non-seed as seed or one variety as another, a kind or variety mismatch, or a missing label establishes the counterfeit category. Quality below the national standard or label claim, or the presence of a nationally designated quarantine pest, establishes the substandard category. The tests are independent and preserve uncertainty. | `fake_iff`, `inferior_iff`, `label_quality_only` |
| Arts. 74(1), 75(1) | Below CNY 20,000 in goods value, fines range from CNY 20,000 to 200,000 and 10,000 to 100,000 respectively. At or above the threshold the ranges are 10–20 and 5–10 times the value. All endpoints are inclusive and nondecreasing. The intersection changes from CNY 20,000–100,000 to exactly ten times the value. | `fixed_bands`, `multiple_bands`, `ordered_monotone`, `common_fine_iff` |
| Same provisions | Production or dealing triggers cessation, confiscation of unlawful proceeds and seeds, and a fine. Only the substandard route requires serious circumstances for revocation. No range is given without established activity, classification and known value. | `fines_iff`, `no_range_iff`, `revocation_iff`, `no_activity` |

**Synthetic test.** Values of 0, 1 and 1,999,999 fen use fixed ranges. For dealing in an unlabelled batch below the national standard worth 2,000,000 fen, the candidate ranges are [20000000, 40000000] and [10000000, 20000000] fen. One more fen gives [20000010, 40000020] and [10000005, 20000010] fen. Unknown value leaves revocation conditions assessable. Whether there is one act, how to select a penalty and what establishes seriousness require review. The model does not add fines or address general mitigation or exemptions, enforceability of revocation or paragraph 2 employment restrictions. No legislative defect is asserted.

**Prior work registered once per theorem.** Each cross-article result has one primary article in the registry.

- [#1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771), `CnLaw.Semantics.Administrative.FixedFines.Economic`, namespace suffix `SeedTesting`. Article 71(1) fines for institutions and responsible personnel and their common endpoint are covered by `admissible_iff`, `edges1`, `edges2`, `common_positive_iff`.
- [#1718](https://github.com/lean-cn-law/lean-cn-law/pull/1718), `CnLaw.Findings.NationalAudit.Economic`. Four screening results await legal review. Sales restrictions after withdrawal under Arts. 21–23 (registered under 22) use `seedLaw_art21_art22_registered_defect_no_sale_ban`. Compulsory licensing and written consent under Arts. 30 and 32 (32) use `seedLaw_art30_art32_compulsory_license_blocked`. Exempt farmers and licence numbers under Arts. 37 and 40 (40) use `seedLaw_art37_art40_exempt_farmer_label_impossibility`. Zero value without seed collection under Art. 82 (82) uses `seedLaw_art82_zero_seed_value_collapses`. Registration does not endorse case outcomes or proposed amendments.
