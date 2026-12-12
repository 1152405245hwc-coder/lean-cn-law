## 公司法第54条不能清偿到期债务的认定时点

语料依据：`corpus/company_law.md`（第 54 条），模型见 `CnLaw/Semantics/CivilCommercial/Company/CompanyAcceleratedCapitalTiming.lean`。本专题为“公司不能清偿到期债务”认定时点在两种读法下的门控计算核验（12 条公开定理，含 `timing_readings_disagree`），不新增 `SEMANTIC_FAULTS` 或修法草案。两种读法均无明文，属待核假设，分别建模，待决事项见认领 Issue #1297。

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 读法一（严格）：以生效的终结本次执行程序裁定为前提，主张日不早于裁定生效日；裁定生效之前的主张不能成立 | `canClaimStrict`, `rulingEffectiveBy` | `canClaimStrict_iff`, `canClaimStrict_before`, `canClaimStrict_withoutRuling` |
| 读法二（实质）：以公司客观上缺乏清偿能力已经认定为前提，终本裁定只是认定依据之一 | `canClaimSubstantive`, `insolvencyEstablished` | `canClaimSubstantive_of_proven`, `canClaimSubstantive_of_ruling` |
| 两读法的关系：有不晚于主张日生效的终本裁定即推定缺乏清偿能力已经认定，读法一下可以主张的情形读法二下均可主张 | `strict_implies_substantive` | `strict_implies_substantive` |
| 公司有足够财产清偿、仅是拒绝支付（不能清偿不含不愿清偿）的，两种读法下均不能主张 | `solvent_company` | `solvent_company` |
| 验收看例（裁定在先、主张时无裁定、公司有清偿能力） | `example1Gate`, `example2Gate` | `acceptance_example1`, `acceptance_example2_proven`, `acceptance_example2_unproven`, `acceptance_example3` |

**建模边界：**日期按自然整日序数；以核实的生效日为准。执行程序中申请追加未届出资期限股东为被执行人的处理路径、终本裁定之后公司又有财产可供执行的情形、2024 年 7 月 1 日之前法律事实的时间效力，不在本模块建模。认定之后的受偿数额计算见 `CompanyAcceleratedCapital.lean`。

两种读法均为待核假设。缺少认定依据不能反推有清偿能力。
