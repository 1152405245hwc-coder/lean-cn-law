---

## Yellow River Protection Law · Deep groundwater for agricultural irrigation

[PRC Yellow River Protection Law](https://www.mee.gov.cn/ywgz/fgbz/fl/202210/t20221030_998324.shtml), adopted on 2022-10-30 and effective from 2023-04-01 under Article 122. The text and punctuation of Article 55(1) and Articles 111 and 116 match the pinned mirror `lexifina/china-law@8cfb75cf`. Module `CnLaw.Semantics.Ecology.YellowRiver.Irrigation`, theorem prefix `CnLaw.Semantics.YellowRiver.Irrigation`.

| Provision | Question and boundary | Theorems |
| --- | --- | --- |
| Article 55(1), last sentence | The same withdrawal must occur in the basin, draw deep groundwater and serve agricultural irrigation. A disproved element rules out this prohibition. An unknown aquifer leaves the result open if the other elements hold. | `ban_iff` |
| Article 116 | A violation requires an order to rectify within a time limit. Serious cases also require revocation of the water withdrawal permit without waiting for the deadline to pass. | `orders_iff` |
| Article 116, both tiers | The ordinary tier allows omission of a fine or a fine up to CNY 100,000. Serious cases require CNY 100,000 to 500,000. An amount within range still requires the underlying violation. | `omission_iff`, `bands_iff`, `proposed_iff` |
| Article 116, shared endpoint | For an established violation of unknown severity, only CNY 100,000 fits both tiers. That amount alone cannot settle revocation. Zero and amounts above CNY 500,000 fail both tiers. | `pending_iff`, `shared_endpoint` |

`authorities` and `authorityMapping` identify local government water departments at county level or above, the Yellow River basin management agency and its subordinate management agencies. Jurisdiction, basin location under Article 2, aquifer, purpose and severity require external findings. The reading that rectification applies across both tiers awaits review. The model does not assume a permit exists or address enforcement without one, general mitigation or exemptions, or concurrent rules.

Amounts use fen. `none` means no fine. `some 0` fails the positive amount check. One fen satisfies the ordinary numerical constraint as a computational test only. 9999999 fen falls below the serious tier, 10000001 exceeds the ordinary cap, 50000000 meets the serious cap and 50000001 exceeds it. The shared endpoint alone gives no evidence of a penalty inversion.

**Backfill**　[PR #1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771) supplied four unchanged proofs under `CnLaw.Semantics.FixedFine.YellowRiver` in `CnLaw.Semantics.Administrative.FixedFines.Ecology`. Article 111 concerns water projects on the main stem or important tributaries that omit ecological water scheduling from routine operating rules. `admissible_iff`, `edges1` and `edges2` check CNY 10,000–100,000 and CNY 100,000–500,000 and adjacent values. `common_positive_iff` identifies CNY 100,000 as the sole common amount. These proofs cover fines only, leaving correction orders and warnings outside their scope.
