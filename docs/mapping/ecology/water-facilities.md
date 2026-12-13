---

## 水法 · 建设项目节水设施与擅自投入使用

[《中华人民共和国水法》](https://www.mee.gov.cn/ywgz/fgbz/fl/201610/t20161008_365107.shtml)（2016-07-02 修正，`cn_07_007`）。第53条第1款、第67条第1款和第71条正文与 lexifina/china-law@8cfb75cf 一致。新模块 `CnLaw.Semantics.Ecology.Water.Facilities`，定理前缀 `CnLaw.Semantics.Water.Facilities`。

| 条款 | 可核验的判断 | 定理与回归 |
| --- | --- | --- |
| 第53条第1款 | 新建、扩建、改建项目须制订节水措施方案、配建节水设施，并与主体工程同时设计、施工、投产。任一义务已违反即可认定未全面履行。项目类型未定时保留待核。 | `covered_iff`、`breach_iff`、`scope_pending` |
| 第71条 | 节水设施未建成或未达国家要求，且擅自投入使用，触发责令停止使用、限期改正及罚款。拟罚金额越界不影响两项命令。 | `trigger_iff`、`orders_iff`、`no_use` |
| 第71条罚款 | 5万至10万元，含两端。按分核验，0、1、4999999、10000001均越界，5000000、10000000均在内。区间内仍须核实行为要件。 | `fine_iff`、`fine_pending_iff`，另有匿名边界回归 |
| 第53条第1款与第71条 | 合成反例中扩建项目设计不同步，使用时已建成且达标，即使擅自使用也不符合第71条的设施要件。 | 匿名 example（任意拟罚金额） |

[《节约用水条例》](https://www.mohurd.gov.cn/gongkai/fdzdgknr/zfhcxjsbwj/gkzhudongfalvfagui/gkzhudongfagui/art/2024/art_18379_777174.html)（2024-05-01 施行）第19条使用“同时投入使用”，第47条转致水法。请复核非生产项目如何认定“同时投产”与擅自投入使用。模型分别核定，不从不同步推断擅自使用。国家要求、机关职权、一般免责与具体裁量另核。未认定立法缺陷。

**补登记**　[PR #1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771) 第67条第1款共8条定理，见[定额罚款映射](../administrative/fine-bands.md)。在 `CnLaw.Semantics.FixedFine` 下，`WaterOutletBothMissing` 和 `WaterOutletAnyMissing` 各有 `admissible_iff`、`edges1`，`WaterOutlet` 有 `both_pending`、`disagreement_iff`、`proposal_difference_iff`、`agreement_at_extremes`。共同前提成立时，仅拆除或仅恢复原状可区分两种候选读法。事实可行性、解释采纳与其他规范竞合仍待复核。
