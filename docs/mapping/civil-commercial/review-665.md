## 公司法第54条多名债权人对多名未届期股东的受偿顺序

语料依据：`corpus/company_law.md`（第 54 条），模型见 `CnLaw/Semantics/CivilCommercial/Company/CompanyAcceleratedCapital.lean`。本专题为现行规则在一种读法下的计算核验（29 条公开定理），不新增 `SEMANTIC_FAULTS` 或修法草案。

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 第 54 条：公司不能清偿到期债务已经认定时，各债权人按主张先后就各股东剩余的未届期认缴额受偿；未经认定时不给出数额 | `claimRound`, `accelerate`, `art54Recoveries` | `claimRound_total`, `accelerate_total`, `art54Recoveries_iff`, `art54Recoveries_not_unable` |
| 每名债权人的受偿额不超过其到期债权额；各债权人受偿总额等于债权总额与可主张数额总和两者中的较小值 | `claimRound`, `accelerate` | `claimRound_le_need`, `claimRound_meets_need`, `accelerate_le_claim`, `accelerate_total` |
| 每名股东以其未届期认缴额为限：已缴纳数额与剩余可主张数额之和恒等于认缴额，缴纳数额不超过认缴额 | `Holder`, `initHolders` | `claimRound_keeps_books`, `accelerate_keeps_books`, `art54Recoveries_paid_within_cap`, `accelerate_caps` |
| 各股东缴纳的合计等于各债权人受偿的合计；可主张数额用尽后，债权人不再受偿、股东不再缴纳 | `paidSum`, `remainingSum` | `accelerate_paid_sum`, `art54Recoveries_paid_equals_recovered`, `accelerate_exhausted` |
| 先主张者优先，以及验收算例 | `art54Outcome` | `priority_follows_claim_order`, `acceptance`, `acceptance_partial` |

**建模边界：**金额为以分计的整数。“公司不能清偿到期债务”由个案认定，模型只接收该事实是否已经认定，不处理认定时点及其与终结本次执行程序裁定的关系。股东直接向债权人清偿、各股东各自以未届期认缴额为限且互不连带、先主张者优先，这三项读法在条文中没有明文，属于有待解释填补的问题；本模块只实现这一种读法。“先向公司缴纳”“按债权额比例受偿”两种对照读法、单一债权人受偿时在各股东之间的分摊数额、未届期股权转让后的责任衔接、2024 年 7 月 1 日之前法律事实的时间效力，均不在本模块建模。

仅计算给定顺序下的结果，第三人的顺序假设待复核。
