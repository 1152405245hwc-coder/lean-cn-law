## 人身保险中止后，复效、解除和退还现金价值如何衔接？

[《保险法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_4c715a53f3d4402c89f62ae77809f638.html)（2015 年 4 月 24 日第三次修正并施行）第 37、47 条。[Lean 模型](../../../CnLaw/Semantics/CivilCommercial/Insurance/InstalmentDefault.lean)在不同阶段分别取证。未查明的事实保留待定。天数由外部按适用起算和顺延规则核定，期限最后一日内尚未超期。

| 法条和场景 | 已证明的边界 | 证据 |
| --- | --- | --- |
| 第 37 条第 1 款，进入复效判断 | 复用[既有第 36 条模型](../../../CnLaw/Semantics/CivilCommercial/Insurance/CommercialInsurance.lean)。宽限期届满且已核定中止才进入第 37 条，按约减额不输出该条结论 | `entry_iff`、`reduction_not_suspension` |
| 第 37 条第 1 款，已依第 36 条实际中止 | 达成复效协议且实际补交才复效。中止满二年时已有协议但尚未补交，两项均未触发。满二年仍无协议，保险人取得解除权 | `restoration_iff`、`power_iff`、`incompatible`、`agreement_without_payment`、`anniversary` |
| 第 37 条第 2 款、第 47 条，按约核定有现金价值尚未退还 | 保险人仅取得解除权还不触发该项返还。投保人有效解除的独立路径从收到通知起判断，第 30 日仍在期内，第 31 日逾期 | `unexercised`、`insurer_refund_iff`、`insurer_refund_after_suspension`、`holder_delay_iff`、`receipt_unknown`、`two_notices` |

`afterArrears` 将既有第 36 条模型 `graceStatus` 的结果与另经核定的同一保单欠费处理路径送入 `arrearsEffect`。此衔接沿用上游分期人寿保险的范围。返回 `none` 时回看上游输入区分原因，不能把证据不足或按约减额推定为实际中止。

`suspended` 的合意须结合法院认定和适用的[保险法司法解释（三）第 8 条](https://www.court.gov.cn/fabu/xiangqing/16100.html)核定，需另查复效申请、同意补交、危险显著增加、拒绝及视为同意等事项，不能以缺少书面协议直接填否。在中止起至满二年节点对同一时点取证，满二年按周年核定，不换算固定天数。后续合意、行权期限和争议不在模型内。`refunds` 分别检查两类解除，第一项不推算保险人的返还期限，第二项未逾期也不表示无需返还。
