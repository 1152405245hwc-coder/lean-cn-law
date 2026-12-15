## 合伙人的个人债权人可以申请执行份额，为什么不能抵销？

[《中华人民共和国合伙企业法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_28f19c7b1d204e69a131292d0b793078.html)（2006 年 8 月 27 日修订，2007 年 6 月 1 日施行）第 41、42、48、74、78 条。[Lean 模型](../../../CnLaw/Semantics/CivilCommercial/Partnership/PersonalEnforcement.lean)只分析普通合伙企业的自然人合伙人和有限合伙企业的自然人有限合伙人。以下均按同一时点、同一笔金钱债务核对。判断未命中仅排除所列路径。

| 法条 | 事实与结论 | 证明 |
| --- | --- | --- |
| 第 41 条 | 普通合伙中，债权人甲对合伙人乙有与企业无关的债权，甲又欠企业款项。甲不得用前一笔债权抵销后一笔债务，也不得代位行使乙在企业中的权利。没有这两种行为时不判违反 | `prohibition_iff`、`no_imputed_act` |
| 第 42、74 条第 1 款 | 乙有 100 分自有财产可用于此债，未偿 100 分时没有不足，101 分时才出现缺口。若债务无关，乙可用分取的收益清偿，甲也可依法请求法院执行乙的财产份额。此时抵销仍受第 41 条约束。债额为零或自有财产已足时不因其他事实未知而认定不足 | `recourse_iff`、`one_cent_boundary`、`sufficient_assets`、`unknown_assets`、`unclassified_debt`、`prohibited_despite_recourse` |
| 第 42 条第 2 款 | 普通合伙的其他合伙人有优先购买权。实际执行时，既未购买又不同意外转，才进入退伙结算或削减相应份额结算的分流。无法确认同意与否时保留待核，不能仅凭沉默选定退伙 | `settlement_iff`、`consent_matters` |
| 第 42、74 条第 2 款 | 仅提出申请不触发这里的执行阶段判断。法院实际执行时均须通知全体。执行有限合伙人份额时另核同等条件，通知事实不能替代该条件 | `notice_failure_iff`、`limited_priority_iff`、`notice_does_not_set_priority`、`no_execution_yet` |
| 第 48 条第 1 款第 2、5 项及第 78 条 | 全部份额已被法院强制执行时两类合伙人均当然退伙。未执行全部份额但个人丧失偿债能力时，只有普通合伙人命中这两项中的一项。有限合伙人只承接其中第 5 项 | `entire_execution_suffices`、`ordinary_ground_iff`、`limited_only_entire`、`inability_distinguishes`、`shortfall_not_exit` |

债额已扣除实际受偿。自有财产范围、价值、偿债能力及执行状态独立查明。财产不足一分不能据此判定丧失偿债能力。模型既不要求先使用收益，也不预判申请准许、执行价款和实际受偿。通知是否违反须在已可评价履行情况的时点核实。第 42 条第 2 款的购买和同意按其他合伙人的整体法律结果输入，结算金额和第 51 条未了事务另查。第 74 条没有重述上述结算分流，能否经第 60 条补充适用须另行解释。模型不处理自愿转让、竞买程序、其他当然退伙事由或退伙生效日。
