import CnLaw.Generated.EditionHistory
import CnLaw.Kernel.LegalModel.Attributes

/-! # 劳动合同法统一版别与整法效力
2007年制定、2012年修正文本的施行窗口由既有语料及修正决定生成。个案过渡规则另行建模。 -/
namespace CnLaw.Semantics.Social.LaborContract.Editions
open CnLaw.Generated.EditionHistory

/-- 统一版别身份；正文和效力窗口只引用已固定元数据。 -/
inductive Edition where
  | enacted2007 | amended2012
  deriving DecidableEq, Repr

/-- 仅关联实际登记的版本名称和精确键，其他历史身份保持未登记。 -/
@[legal_edition_family]
def laborContractFamily : CnLaw.Edition.Family Edition :=
  { instrument := editionRef_labor_contract_law.instrument
    registered := [ (.enacted2007, ⟨editionRef_labor_contract_law_2007, "中华人民共和国劳动合同法"⟩), (.amended2012, ⟨editionRef_labor_contract_law, "中华人民共和国劳动合同法"⟩) ]
    nonempty := by decide
    sameInstrument := by decide
    uniqueKeys := by decide
    uniqueValues := by decide
    pinnedVersions := [(.enacted2007, ⟨editionRef_labor_contract_law_2007, editionVersion_labor_contract_law_2007⟩), (.amended2012, ⟨editionRef_labor_contract_law, editionVersion_labor_contract_law⟩)] }

example :
    laborContractFamily.textAt [.enacted2007, .amended2012] 20130630 = .unique editionVersion_labor_contract_law_2007 := by decide
example :
    laborContractFamily.textAt [.enacted2007, .amended2012] 20130701 = .unique editionVersion_labor_contract_law := by decide

end CnLaw.Semantics.Social.LaborContract.Editions
