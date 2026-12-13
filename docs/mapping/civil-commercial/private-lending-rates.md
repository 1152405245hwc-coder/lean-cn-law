## 民间借贷司法解释利率上限、砍头息放大、变利率复利与拆单合算核验（`CnLaw/Semantics/CivilCommercial/Contracts/PrivateLendingRates.lean`）

[官方全文](https://www.court.gov.cn/zixun/xiangqing/282621.html) · [司法解释语料](../../../corpus/private_lending_interp.md) · [民法典合同编语料](../../../corpus/civil_code_contracts.md) · [形式化模型](../../../CnLaw/Semantics/CivilCommercial/Contracts/PrivateLendingRates.lean)

本专题依据《最高人民法院关于审理民间借贷案件适用法律若干问题的规定》（2020年第二次修正，法释〔2020〕17号，2020年12月23日通过，2021年1月1日起施行）第二十四至三十一条，直接联动《中华人民共和国民法典》（2021年1月1日起施行）第六百七十条、第六百七十九条及第六百八十条，并与仓库既有的 `LoanInterestStructure`（民法典借款主法框架）和 `PrivateLending`（定利率基础模型）深度桥接。全部 18 条公开定理均通过纯 Lean 4.36.0 内核与标准公理审计，利率以万分率基点（`bps`）、本金以“分”（`fen`）精确表达，零浮点误差。

| 法条联动 | 填补的主法空白或深层算术边界 | 核心定理 |
|---|---|---|
| 解释第 25 条 ↔ 民法典第 680 条第 1 款 | 填补民法典第 680 条第 1 款“不得违反国家有关规定”未写明具体上限的空白（未给上限时主法返回 `none`），注入“合同成立时一年期 LPR 四倍”后闭合合规判定、受保护年息拆分守恒与 1 基点精准悬崖 | `art25_fills_civil_code_art680_cap_gap`、`art25_exact_one_bps_ceiling_cliff`、`art25_interest_numerator_split_conserved`、`art25_protected_interest_monotone` |
| 解释第 26 条 ↔ 民法典第 670 条 | 预扣利息（“砍头息”）同时核减计息本金与年息分子且总和守恒；更证成即便表面约定“0% 无息借款”，只要预扣额满足 `(face - pre) * (4 * lprBps) < pre * 10_000`，单年期隐性成本即严格突破 4 倍 LPR 上限 | `art26_principal_and_interest_reduction_conserved`、`art26_zero_nominal_interest_can_be_hidden_usury`、`art26_invalid_prededuction_fail_closed` |
| 解释第 27 条 | 将复利滚算从固定利率推广至任意变利率列表 `List Nat`（各结算期等长、利率可逐期变化），证明其与定利率模型完全一致、逐期单调、恒受第 2 款全程单利封顶，且期数 `≥ 2` 且各期达 4 倍 LPR 正上限时必然触发二次截断 | `art27_variable_matches_uniform`、`art27_variable_monotone_in_rates`、`art27_variable_overall_cap_always_holds`、`art27_variable_single_period_unclipped`、`art27_variable_maxed_periods_strictly_clipped` |
| 解释第 28–29、31 条 | 证成第 29 条防拆单不变性（总费率相同时无论如何拆分为逾期利息、违约金或服务费，受保护上限恒等）与触顶零增量；同时显性暴露第 25 条“合同成立时 LPR”与第 31 条第 2 款“起诉时 LPR”在 LPR 变动时的基准分歧 | `art29_combined_claim_split_conserved`、`art29_splitting_cannot_evade_cap`、`art29_saturated_overdue_zero_extra_for_penalties`、`art31_benchmark_date_divergence_when_lpr_changes`、`private_lending_rates_integrated_concrete` |

**典型算例与规范边界说明**：

- **零名义利率下的隐性高利**：以借据面额 100,000 元、合同成立时一年期 LPR 3.45%（4 倍上限 13.80%，即 `1380 bps`）为例，即便借据写明“年利率 0%”，若出借人预扣 15,000 元（实付 85,000 元）却要求到期归还 100,000 元，实际年化资金成本约 17.65%，严格突破 13.80% 保护上限；若仅预扣 10,000 元（实付 90,000 元，约 11.11%），则未突破上限。
- **变利率两期滚算与防拆单合算**：100,000 元本金按两期变利率 `[12.00%, 18.00%]` 滚算时，第二期先被第 27 条第 1 款截断至 13.80%，两期复利总额 127,456.00 元仍低于第 2 款全程 13.80% 单利上限 127,600.00 元而完整保留；若两期为 `[15.00%, 18.00%]`（两期均触顶 13.80%），则复利总额 129,504.40 元必然被第 2 款二次截断至 127,600.00 元。逾期后同时主张 9% 逾期利率、4% 违约金与 3% 服务费（合计 16%），与单一主张 16% 逾期利率相同，均被第 29 条封顶于 13.80%（削减 2.20%）。
- **跨期过渡基准日张力与建模边界**：2020年8月20日前成立的借款合同在之后起诉时，第 31 条第 2 款对后段利息采用“起诉时”4 倍 LPR（如 3.45% 对应 13.80%），而第 25 条常态规则采用“合同成立时”4 倍 LPR（如 3.85% 对应 15.40%）。模型诚实揭示该跨期基准差异（属过渡期制度设计 `constructiveLeave` / 适用口径边界），不覆盖不规则变长计息期间、职业放贷人认定或借款合同无效等外部事实裁量。
