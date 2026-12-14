import CnLaw.Semantics.Constitutional.Legislation.Editions

/-! # 立法法立法原则的条文沿革
2015年第3条与2023年第3、4条；本批仅核对变迁，不评价立法行为是否符合原则。 -/
namespace CnLaw.Semantics.Constitutional.Legislation.LegislativePrinciples
open CnLaw.Generated.EditionHistory

/-- 原第3条分列为新第3、4条；一条前身对应多个精确正文位置。
不能据此推出三条原文在法律含义上完全相等。 -/
@[legal_model, legal_provision_change]
def article3Split : LegalModel CnLaw.Edition.Change :=
  LegalModel.provisionChange reviewedChange_legislation_law_2023_amendment_0
    ⟨1, by decide⟩ [.historical, .literal]
    "2015年第3条与2023年第3条、第4条形成登记的拆分关系。"
    "记录条文沿革；未宣告内容等价或法律解释的采纳。"

example : article3Split.expected.after.map (·.article) = [⟨3, 0⟩, ⟨4, 0⟩] := by decide

end CnLaw.Semantics.Constitutional.Legislation.LegislativePrinciples
