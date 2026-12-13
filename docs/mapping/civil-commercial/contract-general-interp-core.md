## 民法典合同编通则司法解释核心联动规则（`CnLaw/Semantics/CivilCommercial/Contracts/ContractGeneralInterpCore.lean`）

[官方全文](https://www.court.gov.cn/zixun/xiangqing/419382.html) · [司法解释语料](../../../corpus/civil_code_contract_general_interp.md) · [民法典合同编语料](../../../corpus/civil_code_contracts.md) · [形式化模型](../../../CnLaw/Semantics/CivilCommercial/Contracts/ContractGeneralInterpCore.lean)

本专题依据《最高人民法院关于适用〈中华人民共和国民法典〉合同编通则若干问题的解释》（法释〔2023〕13号，2023年5月23日通过，2023年12月5日起施行）第六至八条、第三十二条、第五十一条、第六十四至六十五条及第六十七至六十八条，直接联动《中华人民共和国民法典》（2021年1月1日起施行）第四百九十五条、第五百三十三条、第五百五十一条至第五百五十二条、第五百八十五条至第五百八十八条、第五百九十条及第七百条，并桥接既有 `LiquidatedDamagesAdjustment`、`ContractDeposit`、`DebtAssumption`、`CreditSupport` 与 `ForceMajeureExemption` 模块。全部 23 条公开定理均通过纯 Lean 4.36.0 内核审计，金额以精确整数“分”及“五分之一分”表示，零舍入误差。

| 法条联动 | 填补的主法空白或关键规范边界 | 核心定理 |
|---|---|---|
| 解释第 6–8 条 ↔ 民法典第 495 条 | 区分意向书、预约合同与本约合同；填补民法典第 495 条第 2 款未写明预约违约赔偿标准的空白（有约定从约定，无约定留由法院结合内容完备程度与本约条件成就程度酌定） | `art6_accepted_performance_upgrades_to_main`、`art6_intent_letter_excluded`、`art8_agreed_damages_preempt_calibration`、`art8_fills_art495_and_separates_intent_letter`、`art6_art8_stage_boundary_concrete` |
| 解释第 32 条 ↔ 民法典第 533、590 条 | 事先排除情势变更条款绝对无效；当事人仅请求变更时法院不得径行解除；大宗商品及股票、期货等高波动风险资产排除适用情势变更，与民法典第 590 条不可抗力免责路径形成精确分流 | `art32_prior_exclusion_clause_invalid`、`art32_active_market_bars_hardship`、`art32_modify_only_forbids_termination`、`art32_split_request_allows_fair_choice`、`art32_vs_art590_active_market_divergence` |
| 解释第 51 条 ↔ 民法典第 552、700 条及担保解释第 36 条 | 填补民法典第 552 条对债务加入人内部追偿权的沉默：按约定追偿或不当得利追偿并扣减债务人对债权人的抗辩；未约定且明知/应知损害债务人利益时追偿归零，与民法典第 700 条保证人法定追偿权证出同事实分歧 | `art51_recourse_defense_conservation`、`art51_debtor_defense_monotone`、`art51_known_harm_bars_unagreed_recourse`、`art51_joiner_vs_art700_guarantor_divergence`、`art51_bridge_to_debt_assumption_and_security_concrete` |
| 解释第 64–65、67–68 条 ↔ 民法典第 585–588 条 | 违约金 130% 过分高于损失的精准 1 分相变；非定金名目须明示约定定金性质；双方根本违约阻却罚则而轻微违约不阻却；部分履行按未履行比例适用定金罚则的精确守恒与目的落空跃变；不可抗力阻却定金罚则 | `art65_exact_thirty_percent_phase_transition`、`art67_label_and_default_breach_earnest`、`art68_mutual_fundamental_bars_but_minor_preserves`、`art68_proportional_penalty_conserved`、`art68_purpose_defeat_whole_vs_proportional_cliff`、`art68_force_majeure_bars_earnest_penalty`、`art64_art68_integrated_remedy_concrete` |

**典型算例与规范边界说明**：

- **违约金 30% 线与部分履行定金**：实际损失 100,000 元（10,000,000 分）时，约定违约金 130,000.00 元未超过第 65 条第 2 款 30% 参考线，增至 130,000.01 元即触发过高认定。主合同标的 100,000 元、实交定金 25,000 元时，依民法典第 586 条第 2 款有效定金封顶于 20,000 元；合同已履行 60% 且对方接受、剩余 40% 未致合同目的落空的，仅按未履行比例适用 8,000 元定金罚则；若剩余 40% 致使合同目的落空，罚则即跃升至整体 20,000 元。
- **债务加入与保证的术语相对性**：100,000 元债务中第三人直接加入 40,000 元并实际向债权人清偿 40,000 元，债务人对债权人享有 5,000 元抗辩时，有约定或善意无约定追偿均可追回 35,000 元；若未约定追偿权且明知加入损害债务人利益，债务加入人的追偿额归零，而同等履行下的民法典第 700 条保证人仍享有 35,000 元法定追偿权。上述规则差异属于有意制度区分（`constructiveLeave`），建模中严格按所属条款限定作用域，不将“债务加入”与“保证”混为单一类型。
- **建模边界**：预约未约定赔偿额时的酌定比例、情势变更中“明显不公平”的事实认定、诚实信用违背判断以及违约金酌减后的具体裁判金额均诚实留作外部裁量输入，模型不越权替代裁判。
