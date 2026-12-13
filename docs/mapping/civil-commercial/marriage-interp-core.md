## 婚姻家庭编司法解释（一）抚养费比例边界、隐藏财产时效与夫妻共债联动（`CnLaw/Semantics/CivilCommercial/Family/MarriageInterpCore.lean`）

[官方全文](https://www.court.gov.cn/zixun/xiangqing/282071.html) · [司法解释语料](../../../corpus/civil_code_family_interp1.md) · [民法典婚姻家庭编语料](../../../corpus/civil_code_family.md) · [形式化模型](../../../CnLaw/Semantics/CivilCommercial/Family/MarriageInterpCore.lean)

本专题依据《最高人民法院关于适用〈中华人民共和国民法典〉婚姻家庭编的解释（一）》（法释〔2020〕22号，2020年12月25日通过，2021年1月1日起施行）第三十三至三十六条、第四十九条、第五十三条及第八十三至八十四条（已对照2025年2月1日施行的《婚姻家庭编解释（二）》确认上述条款持续有效），直接联动《中华人民共和国民法典》第一百八十八条、第一千零六十条、第一千零六十四条、第一千零八十五条及第一千零九十二条，并桥接既有 `ChildSupportRatio`、`HiddenCommonPropertyPenalty` 与 `SpousalJointDebt` 模块。全部 15 条公开定理均通过纯 Lean 4.36.0 内核审计，金额以精确整数“分”、时效期间以精确月数（3 年 = 36 个月，20 年 = 240 个月）表达。

| 法条联动 | 填补的主法空白、结构悬崖或解释分歧 | 核心定理 |
|---|---|---|
| 解释第 49、53 条 ↔ 民法典第 1085 条 | 填补民法典第 1085 条缺乏抚养费比例标准的空白；证成两子女各 20% 可行而各 30% 破顶，以及**三子女及以上家庭在 50% 一般上限内数学上不可能使每人均达 20% 单子女下限**的结构挤压规律；同时刻画第 53 条 16 周岁与 18 周岁给付期限双阈值 | `art49_two_children_twenty_feasible_thirty_infeasible`、`art49_three_child_per_child_compression`、`art49_general_ratio_preserves_payer_subsistence`、`art53_age_sixteen_and_eighteen_boundaries` |
| 解释第 83–84 条 ↔ 民法典第 1092、188 条 | 补齐民法典第 1092 条与既有 `HiddenCommonPropertyPenalty` 留白的发现起算 3 年（36 个月）时效精准边界；借助 `CnLaw.Interpretation.DisagreeOn` 显性证成“仅依第 84 条从发现起算 3 年”与“叠加民法典第 188 条第 2 款自离婚起 20 年最长保护期”的分歧（`interpretiveGap`）；并对照第 83 条遗漏未分割财产不受该 3 年惩罚时效限制的不对称性 | `art84_three_year_exact_boundary`、`art84_requires_art1092_claim`、`art84_vs_art188_long_stop_divergence`、`art83_omitted_property_survives_after_art84_expiry` |
| 解释第 33–36 条 ↔ 民法典第 1060、1064 条 | 证成民法典第 1060 条第 2 款日常家事代理内部限制不得对抗善意相对人、第 1064 条共签与超日常举证倒置、解释第 33 条婚前债务举证倒置悬崖、第 35 条离婚内部债务划分对外独立性与超额清偿内部追偿守恒，以及第 36 条丧偶生存配偶清偿责任延续 | `art1060_internal_restriction_vs_good_faith`、`art1064_joint_signature_vs_beyond_daily_bridge`、`art33_premarital_vs_during_marriage_burden_cliff`、`art35_external_independence_and_internal_recourse_conserved`、`art36_death_preserves_joint_debt_liability`、`marriage_interp_integrated_concrete` |

**典型算例与规范定性说明**：

- **三子女抚养费结构压缩与年龄边界**：给付方月总收入 10,000 元时，2 名子女按每人 20%（2,000 元）合计 4,000 元符合 50% 上限；若抚养 3 名子女且每人均给 2,000 元，合计 6,000 元即突破 5,000 元一般上限。这体现的是立法与司法在保障子女基本需要与维持给付方基本生活之间作出的有意政策平衡（`constructiveLeave`），个案须结合第 49 条第 4 款“特殊情况”调节。在年龄边界上，15 岁未成年人即使有劳动收入仍不得停付，16 岁同时满足“以劳动收入为主要生活来源”且“能维持当地一般生活水平”时方允许提前停止给付。
- **离婚后隐藏财产 3 年时效 vs 20 年最长保护期 vs 遗漏财产**：第 20 月发现对方隐藏财产、第 56 月（满 36 个月）起诉仍属及时，第 57 月（满 37 个月）起诉即过第 84 条 3 年诉讼时效，但若该财产属于离婚时未涉及分割的共同财产，按第 83 条主张普通分割仍具诉权。若第 10 月离婚、直到第 260 月（20 年零 10 个月后）才发现对方隐匿财产并于第 266 月起诉且未获法院延长，单纯按第 84 条发现起算口径支持起诉，而叠加民法典第 188 条第 2 款 20 年最长保护期口径则阻却起诉——模型按反隐藏冲突原则如实保留该解释分歧（`interpretiveGap`）供法学复核。
- **离婚内部分担与对外清偿守恒**：100,000 元夫妻共同债务在离婚协议中约定由甲承担 30,000 元、乙承担 70,000 元，债权人仍可依第 35 条第 1 款向甲主张全额 100,000 元；若甲对外实付 80,000 元，可依第 35 条第 2 款向乙内部追偿 50,000 元（30,000 + 50,000 = 80,000 元守恒）。
- **建模边界**：子女实际需要与当地生活水平的综合权重、相对人是否“善意”、以及民法典第 188 条第 2 款“特殊情况”是否准予延长等事实裁量均留作外部输入。
