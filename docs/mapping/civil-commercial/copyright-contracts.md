---

## 著作权法 · 教科书使用、部分转让与付酬

[国家版权局公布的2020年第三次修正本](https://www.ncac.gov.cn/xxfb/flfg/flfg_532/202103/t20210309_50530.html)自2021年6月1日起施行。全国骨架 `cn_03_004`。[模型与引文](../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/CopyrightContracts.lean)使用命名空间 `CnLaw.Semantics.CopyrightContracts`。逐项核对同一作品、同一交易中的权利。各项结果只回答对应问题。

| 条款 | 场景及边界 | 公开定理 |
| --- | --- | --- |
| 第26条第1款 | 使用他人作品而无本法免许可事由，应订立许可使用合同。例外待核时不能直接肯定义务。 | `licence_due_iff`、`exception_pending` |
| 第25条第1款、第26条第1款 | 在教科书中汇编他人作品，法定编写出版目的、已发表、种类与取用范围均确认时，即使其他免许可事由待核，仍可同时得出免许可、须按规定付酬。其他例外只影响一般许可合同义务，不能单独推出本款付酬义务。 | `textbook_fee_iff`、`textbook_no_licence_but_fee`、`textbook_other_exception` |
| 第10条第3款、第27条第1款 | 部分转让也逐项核对。第10条第1款第5至17项含两端，转让须书面。第4项不在本款范围内。项号缺失、0、18及以上均按未核实处理。 | `transfer_range_iff`、`outside_index`、`writing_iff`、`unknown_index`、`partial_transfer_edges` |
| 第29条 | 对许可或转让合同另一方，未明示授予且未经同意时禁止行使。拟转让第12项权利即使须书面，最终合同对该项未明示、同意待核时，本条禁令仍待核。 | `exercise_bar_iff`、`consent_changes_result`、`writing_and_exercise` |
| 第30条 | 已负使用作品付酬义务，且约定确属不明确时，第二句要求适用国家著作权主管部门会同有关部门制定的标准。材料缺失不等于已认定约定不明确。 | `mandatory_standard_iff`、`fee_unresolved` |

第25条只核对法律文本。出版前仍须核对署名、指明作品名称及其他权利。[《教科书法定许可使用作品支付报酬办法》](https://www.ncac.gov.cn/xxfb/flfg/bmgz/202410/t20241015_869494.html)（2013年12月1日起施行）第2、3条涉及教材类别、篇幅和作者事先声明，列举范围也未与修法后第25条完全一致。模型不将旧规章的声明例外加入法律文本。个案衔接须独立复核，不据此认定实际使用合法。

第27条不推断合同效力或许可合同的形式。第29条排除本条禁令不能代替正面授权。第30条不处理转让价金，也未排除首句的选择。[《使用文字作品支付报酬办法》](https://www.ncac.gov.cn/xxfb/flfg/bmgz/202410/P020241015611738263184.pdf)第2、15条另涉无约定和教科书特别规则，须先核对作品与用途，不据本模型计算报酬。
