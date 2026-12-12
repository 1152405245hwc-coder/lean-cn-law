## 公司越权担保的对外效力与赔偿上限

[《担保制度解释》第 7 条、第 8 条、第 9 条、第 17 条](../../../corpus/civil_code_security_interp.md#L43-L109)（法释〔2020〕28 号，2021 年 1 月 1 日起施行）对应 `CnLaw.Semantics.UltraViresCorporateSurety`。模型限于法定代表人超越权限订立担保合同的情形。金额以分计。第 7 条至第 9 条和第 17 条是现行规则的核验。第 8 条第（三）项的分母有两种读法，属于有待解释填补的问题，两种读法分别建模，不登记为缺陷。

**担保合同对公司是否发生效力**

| 已核实的事实 | 担保合同对公司是否发生效力 | 公司的责任 |
|---|---|---|
| 普通公司，相对人善意 | 发生效力 | 承担担保责任 |
| 普通公司，相对人非善意 | 不发生效力 | 按第 17 条判定，可能为零 |
| 属于第 8 条三项情形之一，上市公司仅限第（一）项 | 发生效力 | 承担担保责任 |
| 上市公司，相对人根据公开披露的决议信息订立合同 | 发生效力 | 承担担保责任 |
| 上市公司，相对人没有根据公开披露的决议信息订立合同 | 不发生效力 | 不承担担保责任，也不承担赔偿责任 |

- `art7_ordinary_good_faith_effective`、`art7_ordinary_bad_faith_ineffective` 核验普通公司的两种结果。`art7_ordinary_bad_faith_cap` 核验非善意时的赔偿上限。
- `art8_exception_makes_contract_effective` 核验第 8 条的例外。`art8_item23_unavailable_to_listed_company` 核验第（二）项、第（三）项对上市公司不适用。
- `art9_disclosure_effective`、`art9_no_disclosure_no_liability` 核验上市公司的两种结果。
- `not_ultra_vires_out_of_scope` 核验法定代表人没有越权时，模型返回 `none`，不默认为零。

**第 17 条的赔偿上限**

| 条件 | 债务人不能清偿部分 | 赔偿上限 |
|---|---|---|
| 主合同有效，债权人与担保人均有过错 | 100,000,000 分 | 50,000,000 分 |
| 同上 | 1 分 | 0 分 |
| 主合同有效，担保人有过错，债权人无过错 | 100,000,000 分 | 100,000,000 分 |
| 主合同有效，债权人有过错，担保人无过错 | 100,000,000 分 | 0 分 |
| 主合同无效导致担保合同无效，担保人有过错 | 300 分 | 100 分 |
| 同上 | 200 分 | 66 分 |
| 主合同无效导致担保合同无效，担保人无过错 | 300 分 | 0 分 |

- `art17_caps_one_million_yuan`、`art17_caps_concrete` 核验表中数额。`art17_half_rounds_down`、`art17_third_rounds_down` 核验上限不是整数分时向下取整。
- `art17_cap_le_unpaid`、`art17_cap_monotone`、`art17_zero_unpaid_zero_cap` 核验上限不超过不能清偿部分、随不能清偿部分不减、不能清偿部分为零时上限为零。
- `art17_invalid_not_above_valid_both_at_fault` 核验主合同无效时的上限不高于主合同有效且双方均有过错时的上限。
- `art17_valid_caps_pairwise_distinct` 核验不能清偿部分不少于 2 分时三种过错组合的上限两两不同。`art17_one_fen_boundary` 核验只有 1 分时，双方均有过错的上限向下取整为零，与债权人单方有过错的上限相同。

**第 8 条第（三）项签字比例的两种读法**

公司为股东甲的债务提供担保。甲持股 50%，乙持股 30%，丙持股 20%。甲不得参加表决。

| 签字同意的股东 | 读法一：分母剔除甲 | 读法二：分母为全部表决权 |
|---|---|---|
| 乙、丙 | 100%，达到三分之二 | 50%，没有达到 |
| 乙 | 60%，没有达到 | 30%，没有达到 |

- 读法一与《公司法》第十五条第三款“出席会议的其他股东所持表决权”的口径一致，读法二取条文的字面。两种读法均为待核假设，分别对应 `readingExcludingCandidate` 和 `readingTotalCandidate`。
- `art8_total_reading_implies_excluding_reading` 核验读法二达到三分之二的，读法一也一定达到。
- `art8_readings_disagree` 核验两种读法在乙、丙都签字时结论不同。`art8_no_conclusion_where_readings_differ` 核验这一情形下不能得出是否达到三分之二的唯一结论。
- `art8_full_signature_conclusion`、`art8_minority_signature_conclusion` 核验两种读法结论相同的情形有唯一结论。
- `art15_majority_does_not_imply_two_thirds`、`art8_excluding_threshold_implies_art15_majority` 核验第十五条第三款的过半数与第八条第（三）项的三分之二是两个不同的门槛。过半数通过不代表达到三分之二，有权股东全部出席、分母为正且同一组人同意时，达到三分之二可推出过半数。

模型不处理相对人是否善意的事实认定、公司内部决议程序的效力、法定代表人越权造成公司损失时对公司的赔偿责任，以及担保合同无效时其余责任的分担。本次没有检索裁判案例，两种读法在实务中的适用情况需要法学读者复核。

第 8 条例外优先。这里只判断越权抗辩，主合同等其他效力事由另核。模型对上市公司控股子公司排除第 8 条第一款第二、三项的处理属于假设，未覆盖第 9 条第三款的其他交易场所公司。两种签字读法均要求有效表决权为正，签字权数不越界。
