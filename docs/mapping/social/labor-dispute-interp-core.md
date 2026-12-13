## 劳动争议司法解释（一）竞业限制补偿、解除与成本倒挂悬崖联动（`CnLaw/Semantics/Social/Labor/LaborDisputeInterpCore.lean`）

[官方全文](https://www.court.gov.cn/zixun/xiangqing/282121.html) · [司法解释（一）语料](../../../corpus/labor_dispute_interp1.md) · [劳动合同法语料](../../../corpus/labor_contract_law.md) · [形式化模型](../../../CnLaw/Semantics/Social/Labor/LaborDisputeInterpCore.lean)

本专题依据《最高人民法院关于审理劳动争议案件适用法律问题的解释（一）》（法释〔2020〕26号，2020年12月29日发布，2021年1月1日起施行）第三十六至四十条，直接联动《中华人民共和国劳动合同法》（2012年12月28日修正，2013年7月1日起施行）第二十三至二十四条，并对照2025年9月1日起施行的《劳动争议司法解释（二）》（法释〔2025〕12号，第十三、十五、二十一条，确认解释（一）第三十六至四十条持续有效），同时桥接仓库既有的 `NoncompeteCompensation` 与 `LaborNoncompete` 模块。全部 17 条公开定理均通过纯 Lean 4.36.0 内核与标准公理审计，月补偿以 `1/120` 分精确整数单位表达，零舍入误差。

| 法条联动 | 填补的主法空白、精确交叉点或解释分歧 | 核心定理 |
|---|---|---|
| 劳动合同法第 23–24 条 + 解释（二）第 13 条 | 24 个月法定最高竞业限制期拆分守恒（24 个月全额有效 vs 25 个月剥离 1 个月）；普通非保密员工直接排除，名义负保密岗位但实际未知悉/接触商业秘密或知识产权保密事项者依解释（二）第 13 条触发条款不生效 | `art24_term_cap_conserved_and_boundary`、`art24_and_interp2_art13_exposure_gate` |
| 解释（一）第 36 条 ↔ 劳动合同法第 23 条 | 填补劳动合同法第 23 条未写明“约定竞业限制但未约定经济补偿标准”时的兜底空白；证明当地月最低工资严格支配 30% 月均工资的精确充要条件为**前 12 个月总工资严格低于最低工资的 40 倍**（月均工资 `< 10/3` 倍最低工资）；同时揭示双方约定了低于最低工资的象征性补偿时文义维持与司法兜底重定之间的分歧（`interpretiveGap`） | `art36_bridges_noncompete_compensation`、`art36_dominates_both_floors`、`art36_minimum_wage_crossover_iff`、`art36_monotone_in_wages_and_min_wage`、`art36_low_agreed_amount_divergence` |
| 解释（一）第 38 条 | 桥接 `NoncompeteCompensation.article38Request`，证成 2 个月与 3 个月未付边界及“因用人单位原因”归责门控；并按反隐藏冲突铁律，借助 `CnLaw.Interpretation.DisagreeOn` 显性证成原文“约定了竞业限制和经济补偿”对第 36 条未约定补偿场景的文义沉默与目的扩张分歧（`interpretiveGap`） | `art38_bridges_existing_when_comp_agreed`、`art38_three_month_exact_boundary_and_attribution`、`art38_omitted_compensation_interpretive_divergence` |
| 解释（一）第 39–40 条 ↔ 劳动合同法第 24 条 | 首次形式化第 39 条用人单位单方解除并额外支付 3 个月补偿规则：剩余期限 `≥ 3` 个月时双口径一致且提前解除节省 `(剩余月数 - 3)` 个月支出；**当剩余期限仅剩 1 或 2 个月时，按第 39 条第 2 款严格文义额外付 3 个月将导致提前解除比履满全期更贵，并在 24 个月协议第 22/23 个月解除时总付达 25/26 个月，突破劳动合同法第 24 条 24 个月上限**，与实务剩余期限封顶口径形成精确 `DisagreeOn` 分歧；同时证成第 40 条支付违约金不消灭继续履行义务 | `art39_expired_agreement_fail_closed`、`art39_at_least_three_remaining_agrees_and_saves`、`art39_short_remaining_term_cost_inversion`、`art39_short_remaining_interpretive_divergence`、`art40_breach_penalty_does_not_extinguish_continued_performance`、`labor_dispute_interp_integrated_concrete` |

**典型算例与规范边界说明**：

- **第 36 条 40 倍最低工资精确交叉点**：以履行地月最低工资 2,500 元（250,000 分）为例，精确交叉点恰为离职前 12 个月总工资 100,000 元（月均 8,333.33… 元）。若前 12 个月总工资为 99,999.99 元，30% 月均工资为 2,499.99975 元，由最低工资 2,500 元兜底；若前 12 个月总工资为 100,000.01 元，则由 30% 月均工资（2,500.00025 元）支配，以 `1/120` 分整数精确刻画，无任何舍入偏差。
- **第 39 条剩余不足 3 个月的成本倒挂悬崖**：在一份有效期限为 24 个月的竞业限制协议中，若用人单位在第 6 个月单方解除，共付 9 个月补偿（较履满全期节省 15 个月）；在第 21 个月解除，共付 24 个月（与履满全期持平）；但在第 22 个月（仅剩 2 个月）解除时，按第 39 条第 2 款文义须额外付 3 个月，合计支付 25 个月，既比继续限制至满期多付 1 个月，又超过劳动合同法第 24 条 24 个月最长竞业期。模型将文义口径与实务“以剩余期限为限”口径并列呈现为待复核解释张力（`interpretiveGap`），供法学界与立法司法实务评估。
- **建模边界**：竞业限制地域与行业范围的合理比例、违约金酌减、以及地方特别立法（如深圳技术秘密 50% 最低标准）由既有 `Noncompete` / `NoncompeteCompensation` 模块或个案事实裁量另行处理。
