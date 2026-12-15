## 除名已经生效，财产份额为何还不能结算？

[《合伙企业法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_28f19c7b1d204e69a131292d0b793078.html)（2006 年 8 月 27 日修订，2007 年 6 月 1 日施行）第 49、51、54 条。[Lean 模型](../../../CnLaw/Semantics/CivilCommercial/Partnership/ExitSettlement.lean)限定普通合伙企业。每个判断只覆盖所列路径，未查明的事实保留待定。

| 法条 | 如何核对 | 证明 |
| --- | --- | --- |
| 第 49 条第 2、3 款 | 先按第 1 款另核除名事由、其他合伙人一致同意及决议成立。正常书面通知路径下，接到通知即退伙。对决议有异议者的起诉窗口在依法核定的第 30 日仍开放，第 31 日关闭。知道已收但不知日期，可确认效力而保留期限待查 | `effective_iff`、`objection_window_iff`、`notice_day_edges`、`unknown_count`、`missing_count` |
| 第 51 条两款 | 退伙时有未了事务，须待这些事务全部了结。结算仍以退伙时的财产状况为基准。通知未收到或仍须等待时不输出金额 | `ready_iff`、`not_received`、`wait_for_unfinished`、`statement_iff` |
| 第 51 条第 1 款 | 按分输入已核定的可退份额价值和退伙人给企业造成损失应赔的数额。扣减额为二者较小者。100 分份额遇 99、100、101 分应赔额，分别剩余 1 分可退、两项为零、1 分未抵扣 | `books_balance`、`exclusive_residuals`、`refund_positive_iff`、`payout_edges` |
| 第 54 条 | 比较退伙时企业的财产与债务。相等时未触发本条，少 1 分即触发。即使仍须等待结算，也能在这两项总额已查清时判断该门槛 | `shareLoss_iff`、`no_shortfall_at_equality`、`loss_while_waiting` |

起算和期间顺延由外部核定。其他送达方式、诉讼结果与决议瑕疵效力另查。`statement` 的 `none` 包括尚未到结算时点及证据不足，须回看 `ready`，不能记作零元。实际份额估值须纳入未了事务的影响，不能直接套用出资额。模型不决定返还形式、超额追偿、第 33 条亏损分担比例或第 53 条对外债务责任。
