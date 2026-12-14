import CnLaw.Generated.EditionHistory
import CnLaw.Kernel.LegalModel.Attributes

/-! # 劳动合同法条文沿革
本文件绑定2007年文本和2012年修正文本第57条。修正决定的施行时间
由统一版别登记给出，不等于对个案事实的过渡适用结论。 -/
namespace CnLaw.Semantics.Social.LaborContract.Editions

open CnLaw.Generated.EditionHistory

/-- 第57条同号修正：原文最低注册资本五十万元，修正文本二百万元，
并新增经营许可等条件。变迁两侧原文由各自固定语料提供。 -/
@[legal_model, legal_provision_change]
def article57 : LegalModel CnLaw.Edition.Change :=
  LegalModel.provisionChange reviewedChange_labor_contract_law_2012_amendment_0
    ⟨1, by decide⟩ [.historical, .literal]
    "2007年文本第57条由2012年修正文本第57条替代；注册资本及许可条件有变化。"
    "仅登记两版条文对应及正文差异；不判断具体许可条件是否满足。"

example : article57.expected.before.map (·.article) = [⟨57, 0⟩] := by decide
example : article57.expected.after.map (·.article) = [⟨57, 0⟩] := by decide

end CnLaw.Semantics.Social.LaborContract.Editions
