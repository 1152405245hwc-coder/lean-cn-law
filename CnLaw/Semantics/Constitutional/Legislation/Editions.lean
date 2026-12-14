import CnLaw.Generated.EditionHistory
import CnLaw.Kernel.LegalModel.Attributes

/-! # 立法法条文沿革
2015年文本第3条与2023年文本第3、4条，以及第61条至第65条的变迁。
整法版别切换与条文的拆分、改号、新增为不同层次。 -/
namespace CnLaw.Semantics.Constitutional.Legislation.Editions

open CnLaw.Generated.EditionHistory

/-- 原第3条分列为新第3、4条；一条前身对应多个精确正文位置。
不能据此推出三条原文在法律含义上完全相等。 -/
@[legal_model, legal_provision_change]
def article3Split : LegalModel CnLaw.Edition.Change :=
  LegalModel.provisionChange reviewedChange_legislation_law_2023_amendment_0
    ⟨1, by decide⟩ [.historical, .literal]
    "2015年第3条与2023年第3条、第4条形成登记的拆分关系。"
    "记录条文沿革；未宣告内容等价或法律解释的采纳。"

/-- 第61条改号为第65条后，新第4款没有登记前身；
这不是资料缺失时对前身的猜测。 -/
@[legal_model, legal_provision_change]
def article65Paragraph4Insertion : LegalModel CnLaw.Edition.Change :=
  LegalModel.provisionChange reviewedChange_legislation_law_2023_amendment_5
    ⟨0, by decide⟩ [.historical, .literal]
    "2023年第65条第4款在现有沿革登记中为新增款。"
    "已知本条文关系前侧为空；不据此推断其他法规是否有相关规定。"

example : article3Split.expected.after.map (·.article) = [⟨3, 0⟩, ⟨4, 0⟩] := by decide
example : article65Paragraph4Insertion.expected.before = [] := by decide
example : article65Paragraph4Insertion.expected.after.map (·.path) = [[4]] := by decide

end CnLaw.Semantics.Constitutional.Legislation.Editions
