## 土地经营权流转中谁能提出终止请求？

限家庭承包耕地，受让方是本次核验的土地经营权人。[《农村土地承包法》](https://www.forestry.gov.cn/c/www/gklcfl/300020.jhtml)按 2018 年修正、2019 年 1 月 1 日起施行的文本，[《农村土地经营权流转管理办法》](https://www.beijing.gov.cn/zhengce/zhengcefagui/202102/t20210225_2288606.html)按农业农村部令 2021 年第 1 号，自 2021 年 3 月 1 日起施行。[模型](../../../CnLaw/Semantics/CivilCommercial/RuralLand/TransferRemedies.lean)中的 `sources_live` 检查全国层 S017 的三个条文定位。[登记分片](../../../data/semantic_coverage/rural-land-transfer-remedies.json)列出代表定理。

| 法源 | 待核问题 | Lean 证明 |
|---|---|---|
| 法第 42 条、办法第 20 条第 1 款 | 承包方单方解除禁令的例外包括擅改农业用途、连续弃耕抛荒满两年、严重损害土地或严重破坏土地生态环境、其他严重违约。 | `contractor_iff`、`longIdle_iff`、`no_aggregation`、`interrupted`、`reaching_second_year` |
| 法第 64 条、办法第 20 条第 2 款 | 发包方要求终止还要核实承包方是否在合理期限内未解除。就各自列举的事由，法律的肯定结果必为办法按全文读取的肯定结果。 | `statutory_iff`、`measures_iff`、`statutory_implies_measures`、`request_unknown_iff` |
| 法第 46 条、办法第 12 条 | 再流转时分别检查承包方书面同意与向本集体经济组织备案，以及事先书面同意与向发包方备案。两对象相同时可用同一事实，不要求重复备案。 | `statute46_iff`、`both_filings_iff` |

弃耕期间按每段已经核定的连续满年数输入，跨段有中断。两段各一年，即使合计两年也未达到该项条件。若第二段连续满两年且无其他事由，承包方即进入例外。此时合理期限内是否未解除仍待核，发包方的请求条件返回 `none`。若已确认逾期未解除，两种读取均为肯定。擅自性、严重性、期间计算和合理期限均需另行认定。

**民商法待复核 · [#443](https://github.com/lean-cn-law/lean-cn-law/issues/443)**

第 64 条没有列出第 42 条第 4 项，办法第 20 条第 2 款的“有以上情形”按前款全文读取则包含该项。`measures_only_iff` 精确定位分歧，须仅有其他严重违约且承包方在合理期限内未解除。`scope_divergence` 给出两种读法的共同域见证，`pending_difference` 另证合理期限事实未明时的差别。请复核该回指应否依上位法限缩。这里不认定办法可独立扩大法定请求权，也不判定合同已终止或损害赔偿额。

再流转只核对明示要件，不据备案缺失径判严重违约或无效。[最高法农村土地承包纠纷解释](https://www.zc.gov.cn/zx/ztjj/xzfy/fgzc/content/post_9653858.html)（2020 年修正，2021 年 1 月 1 日起施行）第 14 条涉及承包方依法流转后，发包方仅以未报其备案主张无效，不在此扩及受让方再流转。该条也未解决上述终止请求的范围问题。
