---

## Yangtze River Protection Law · Tailings ponds near riverbanks

[Official text](https://www.mee.gov.cn/ywgz/fgbz/fl/202012/t20201227_814985.shtml), adopted 2020-12-26, effective 2021-03-01 under Article 96. The text used from Article 26(3), the opening and first two items of Article 84, Article 88 and Article 96 matches `lexifina/china-law@8cfb75cf`, including punctuation. Only this edition was checked. Version history and temporal applicability to individual cases remain outside the model.

New module `CnLaw.Semantics.Ecology.YangtzeRiver.Tailings`, theorem prefix `CnLaw.Semantics.YangtzeRiver.Tailings`.

| Provision | Result | Theorems |
| --- | --- | --- |
| Art. 26(3) | Compare nonnegative rational distances in metres separately. Under the inclusive reading, 3000 m from the main stem and 1000 m from an important tributary are in range. One additional millimetre puts each outside its respective range. Missing measurements remain unresolved. | `distance_iff`, `missing_distance` |
| Art. 26(3), proviso | Either zone suffices. The statutory safety and environmental improvement purpose exempts remodelling only. New construction and expansion remain covered. An unknown purpose leaves remodelling unresolved unless both zones are ruled out. | `ban_iff`, `remodel_exception`, `pending_purpose` |
| Art. 88, opening and item (2) | For a violation of the prohibition, test CNY 500,000–5,000,000 for the violator and CNY 50,000–100,000 for one identified directly responsible manager or other directly responsible person. Both intervals include their endpoints. One fen outside either interval fails the joint test. | `fines_iff` |
| Same | A serious violation also requires approval by the competent people's government before closure can be ordered. | `closure_iff` |

Item (2) does not repeat the proviso. The opening requirement of a violation of this Law links it to Article 26. Feed the two zone findings separately into the prohibition, preserving unknowns. Bank location, tributary status, work classification, purpose, personal responsibility, seriousness and approval require external findings. The model omits agency assignments, cessation, demolition and restoration, costs, confiscation, items (1) and (3) and other liabilities. The exception alone does not waive environmental impact assessment under [Article 9 of the tailings pollution measures](https://www.mee.gov.cn/gzk/gz/202204/t20220414_974709.shtml), effective 2022-07-01.

**Backfill**　[PR #1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771), module `CnLaw.Semantics.Administrative.FixedFines.Ecology`, namespace `CnLaw.Semantics.FixedFine.YangtzeNavigation`. For navigation under Article 84 items (1) and (2), `admissible_iff`, `edges1`, `edges2` and `common_positive_iff` check admissibility, the ordinary CNY 10,000–100,000 band, the serious CNY 100,000–500,000 band and their sole positive intersection of CNY 100,000. Setting both inputs to true tests amounts only. It does not establish factual coexistence on a voyage. Existing code is unchanged.

**Legal review**　Check the measurement baseline, how to classify mixed expansion and remodelling, and how to establish the statutory purpose. The model treats purpose as a single finding without assuming either goal alone suffices. No legislative defect or competing interpretation is claimed.
