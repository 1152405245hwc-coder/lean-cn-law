---

## Water Law · Water conservation facilities and unauthorized use of construction projects

[Water Law of the PRC](https://www.mee.gov.cn/ywgz/fgbz/fl/201610/t20161008_365107.shtml) (amended 2016-07-02, `cn_07_007`). Articles 53(1), 67(1) and 71 match lexifina/china-law@8cfb75cf. New module `CnLaw.Semantics.Ecology.Water.Facilities`, theorem prefix `CnLaw.Semantics.Water.Facilities`.

| Provision | What the model checks | Theorems and regression tests |
| --- | --- | --- |
| Art. 53(1) | New construction, expansion and alteration require a water conservation plan and facilities designed, built and put into production concurrently with the main works. Any established breach defeats full compliance. Unknown project type leaves scope unresolved. | `covered_iff`, `breach_iff`, `scope_pending` |
| Art. 71 | Incomplete facilities or failure to meet national requirements, combined with unauthorized use, trigger orders to stop use and correct within a deadline, plus a fine. An out-of-range proposal leaves both orders intact. | `trigger_iff`, `orders_iff`, `no_use` |
| Art. 71 fine | RMB 50,000 to 100,000 inclusive. In fen, 0, 1, 4999999 and 10000001 fall outside the band. Both 5000000 and 10000000 qualify subject to the conduct requirements. | `fine_iff`, `fine_pending_iff` and an anonymous boundary test |
| Arts. 53(1) and 71 | In a synthetic expansion project, design was out of step but the facilities were complete and compliant by the time of unauthorized use. The facility condition in Art. 71 fails. | Anonymous example for every proposed amount |

The [Water Conservation Regulation](https://www.mohurd.gov.cn/gongkai/fdzdgknr/zfhcxjsbwj/gkzhudongfalvfagui/gkzhudongfagui/art/2024/art_18379_777174.html) (effective 2024-05-01) refers to concurrent entry into use in Art. 19 and refers penalties to the Water Law in Art. 47. Review how concurrent production and unauthorized use apply to non-production projects. The model assesses these separately. National requirements, agency competence, general defenses and discretion require separate review. No legislative defect is asserted.

**Prior work registered here**　[PR #1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771) supplied eight Art. 67(1) theorems. See the [fixed fine mapping](../administrative/fine-bands.md). Under `CnLaw.Semantics.FixedFine`, both `WaterOutletBothMissing` and `WaterOutletAnyMissing` contain `admissible_iff` and `edges1`. `WaterOutlet` contains `both_pending`, `disagreement_iff`, `proposal_difference_iff` and `agreement_at_extremes`. Given the shared prerequisites, removal alone or restoration alone distinguishes the two candidate readings. Feasibility, adoption and interaction with other rules remain open.
