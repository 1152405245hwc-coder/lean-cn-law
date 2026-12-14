import CnLaw.Semantics.Constitutional.Legislation.Editions

/-! # 立法法立法技术规范
2023年第65条第4款新增的前后关系；本批不认定工作机构是否已履行编制职责。 -/
namespace CnLaw.Semantics.Constitutional.Legislation.LegislativeTechnicalStandards
open CnLaw.Generated.EditionHistory

/-- 第61条改号为第65条后，新第4款没有登记前身；
这不是资料缺失时对前身的猜测。 -/
@[legal_model, legal_provision_change]
def article65Paragraph4Insertion : LegalModel CnLaw.Edition.Change :=
  LegalModel.provisionChange reviewedChange_legislation_law_2023_amendment_5
    ⟨0, by decide⟩ [.historical, .literal]
    "2023年第65条第4款在现有沿革登记中为新增款。"
    "已知本条文关系前侧为空；不据此推断其他法规是否有相关规定。"

example : article65Paragraph4Insertion.expected.before = [] := by decide
example : article65Paragraph4Insertion.expected.after.map (·.path) = [[4]] := by decide

end CnLaw.Semantics.Constitutional.Legislation.LegislativeTechnicalStandards
