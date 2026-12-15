## 投资者适当性：专业投资者数值门槛与申请转化条件（`CnLaw/Semantics/CivilCommercial/InvestorSuitability/Classification.lean`）

依据 `corpus/investor_suitability_measures.md`（《证券期货投资者适当性管理办法》，2022 年修正；语料见 #2165，赛道提案见 #2163）第八条第（四）、（五）项、第十条第 1 款、第十一条第 3 款。金额以万元计，经历以整年计。“不低于”“以上”按含本数处理。机构、产品、基金类专业投资者（第八条第（一）至（三）项）、经历的替代情形以及经营机构是否同意转化作为输入，不由模型认定。

| 条款与边界 | 可执行定义 | 全称定理 |
|---|---|---|
| 第八条、第十条第 1 款。专业投资者与普通投资者互斥且穷尽 | `Profile`, `professional`, `ordinary` | `classification_exclusive_exhaustive` |
| 第八条第（四）项与第十一条第 3 款第（一）项。符合专业投资者条件的法人或其他组织必然符合申请转化条件 | `entityProfessional`, `entityMayApply` | `entityProfessional_mayApply` |
| 第八条第（五）项与第十一条第 3 款第（二）项。符合专业投资者条件的自然人必然符合申请转化条件 | `naturalProfessional`, `naturalMayApply` | `naturalProfessional_mayApply` |
| 非机构类专业投资者的统一表述 | `mayApply` | `professional_mayApply` |
| 反向不成立：两类主体各给一例，符合申请转化条件但不是专业投资者 | `naturalApplicantOnly`, `entityApplicantOnly` | `converse_fails_natural`, `converse_fails_entity` |
| 第八条“不低于”含本数：自然人金融资产 500 万元、投资经历 2 年，法人或其他组织净资产 2000 万元，恰达门槛即为专业投资者；少 1 万元则不是 | `naturalAtBoundary`, `entityAtBoundary` | `natural_boundary_inclusive`, `natural_boundary_below`, `entity_boundary_inclusive`, `entity_boundary_below` |
