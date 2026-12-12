## 侵害知识产权民事纠纷惩罚性赔偿司法解释（`CnLaw/Semantics/CivilCommercial/IntellectualProperty/IpPunitiveDamages.lean`）

语料依据：`corpus/ip_punitive_interp.md`（《最高人民法院关于审理侵害知识产权民事纠纷案件适用惩罚性赔偿的解释》，法释〔2026〕7 号，2026-04-07 版本，2026-05-01 起施行，同时废止法释〔2021〕4 号）。本专题为现行司法解释规则正面核验（40 条公开定理，覆盖第 1–8、11–14 条），不新增 `SEMANTIC_FAULTS` 或修法草案。

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 第 14 条：2026-05-01 施行日、施行前已生效裁判再审不溯及与缺省裁判日防御拦截 | `effectiveDate`, `TimeEffectStatus`, `evaluateTimeEffect` | `art14_not_in_force_before_effective`, `art14_retrial_missing_prior_date_none`, `art14_pre_effective_final_retrial_excluded_iff`, `art14_non_retrial_applicable`, `art14_cliff_concrete` |
| 第 1、2、5 条：实质请求要件、商业秘密适格与一般不正当竞争排除及法律另有规定但书 | `InfringementSubject`, `subjectEligible`, `SubstantiveElements`, `substantiveGateOk` | `art5_other_unfair_competition_barred`, `art5_other_unfair_competition_special_law_exception`, `art5_trade_secret_eligible`, `art1_art2_art5_substantive_gate_iff` |
| 第 3、4 条：一审辩论终结前增加应准许、二审调解不成不予支持与另诉不予受理四要件（含未释明/不同事实放行边界） | `ProceduralRequest`, `ProceduralDisposition`, `evaluateProcedure` | `art3_first_instance_before_debate_mandatory`, `art3_second_instance_mediation_failed_unsupported`, `art4_separate_suit_barred_iff`, `art4_without_court_clarification_not_barred`, `art4_different_fact_not_barred`, `art3_art4_cliffs_concrete` |
| 第 6、7 条：故意“可以认定”且允许反证推翻 vs 情节严重“应当认定”之规范强度对比 | `IntentEvaluation`, `SeriousnessEvaluation`, `evaluateArt6Intent`, `evaluateArt7Seriousness` | `art6_rebuttal_defeats_presumption`, `art6_may_find_iff`, `art7_shall_find_iff` |
| 第 8 条：主基数优先、已查明零基数不回退许可使用费、许可使用费兜底与**法定赔偿绝对排除** | `PrimaryBaseState`, `DeterminedBase`, `determineBase` | `art8_statutory_damages_invariant`, `art8_statutory_only_returns_none`, `art8_primary_precedes_license`, `art8_zero_ascertained_no_fallback`, `art8_license_fallback_iff`, `art8_determined_base_pos`, `art8_base_hierarchy_concrete` |
| 第 8、11、12 条：非整数正分母有理数倍数、总额 5 倍上限（消解“1+5=6 倍”分歧）、合理开支外置与防放大全称定理 | `RatMultiplier`, `capTotalMultiplierAtFive`, `totalMultiplierFromAdditive`, `ExactFen`, `PunitiveAward`, `computePunitiveAward`, `erroneousFoldedTotal` | `art11_zero_den_rejected`, `art11_sub_unit_multiplier_rejected`, `art12_zero_base_rejected`, `art12_capped_damages_le_five_base`, `art12_capped_damages_ge_one_base`, `art12_grand_total_exceeds_five_base_at_cap_iff`, `art8_art12_expenses_anti_amplification`, `art12_additive_gt_four_capped_to_five`, `art11_indivisible_exact_whole_fen_none`, `art11_non_integer_multiplier_concrete`, `art12_five_cap_and_additive_cliff_concrete` |
| 第 13 条：同一行为行政罚款/刑事罚金**执行完毕**方触发倍数考量门控 | `FineConsideration`, `evaluateArt13Fine` | `art13_fine_consideration_iff`, `art13_unexecuted_fine_not_triggered` |
| 全链条端到端核验与 5 倍上限全局守恒 | `IpPunitiveCase`, `IpPunitiveVerdict`, `evaluateIpPunitiveCase` | `end_to_end_award_respects_five_cap`, `art6_art7_art13_and_pipeline_concrete` |

**建模边界：**金额统一以整数分（`Nat`）与正分母精确有理数（`ExactFen`）表达，不作隐式浮点或取整截断；第 6 条第 1 款、第 7 条第 1 款的综合裁量事实判断、第 9 条营业/销售利润率及同行业平均利润率的具体财务核算、第 10 条证据妨碍与民事诉讼法第 114 条法律责任的个案事实认定，以及单行知识产权法另有特别规定时的具体例外均留作外部输入。

起诉主张与获判条件分开。另诉未受第 4 条阻断时假定其他起诉要件已满足，二审调解成功只退出判赔计算。第 8 条须另核特别规定。一倍下限来自所选单行法假设。
