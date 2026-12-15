---

## 公开募集证券投资基金运作管理办法 · 建仓期与被动超限调整

依据[证监会令第 104 号](https://www.csrc.gov.cn/csrc/c106256/c1653978/content.shtml)第 34 条、第 35 条，关联专题赛道 [#2161](https://github.com/lean-cn-law/lean-cn-law/issues/2161)，承接投资比例限制模块 #2166。[模型](../../../CnLaw/Semantics/CivilCommercial/SecuritiesFunds/AdjustmentPeriods.lean)位于 `CnLaw.Semantics.SecuritiesFunds.AdjustmentPeriods`。日期以日序输入，六个月界点由调用方按日历计算，交易日由调用方提供的交易日历判断，不把月折算为固定天数。

| 条款 | 核对问题与边界 | 公开定理 |
| --- | --- | --- |
| 第 34 条 | 合同生效之日起六个月内，投资范围、投资策略应当符合基金合同约定，比例可以尚未符合；届满后比例也须符合。范围或策略不符合的，无论是否在建仓期内都不符合。 | `buildUp_scope_or_strategy`、`buildUp_ratio_pending_iff`、`buildUp_after_iff`、`buildUp_after_ratio_fails`、`buildUp_boundary_changes` |
| 第 35 条 | 因管理人之外的因素超限的，应在十个交易日内调整。已过十个交易日按逾期输出；第十个交易日仍在期内。 | `adjust_external_window_iff`、`adjust_external_overdue_iff`、`adjust_ten_day_boundary`、`tradingDaysSince_weekdays` |
| 第 35 条 | 管理人自身行为造成的超限，第 35 条的调整期不适用，输出 `activeBreach`；原因不明或属于证监会规定的特殊情形，输出 `review`。 | `adjust_manager_action`、`adjust_unknown_cause`、`adjust_compliant_iff` |

六个月界点当日是否仍属“六个月内”，模型按含上界处理，映射中保留这一点供复核。第 35 条的“十个交易日内”从哪一日起算，模型按超限发生日之后的交易日计数，超限当日不计入；起算日如有不同理解，可调整输入。被动超限在调整期内是否构成违规，条文只规定调整义务，模型不推定处罚。第 56 条第（九）项对未按第 34、35 条调整的后果另有规定，本模块不处理。
