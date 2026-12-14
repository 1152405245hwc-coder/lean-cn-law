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
    uniqueValues := by decide }

/-- 各专题限定已有依据的版别集合，不另定义版本身份。 -/
@[legal_auxiliary "专题已核对的版本集合"]
abbrev ScopedEdition (editions : List Edition) := CnLaw.Edition.Selection editions

/-- 已固定整法效力窗口及摘要；未知文本返回 none。 -/
@[legal_auxiliary "从生成的版别证据查询整法窗口，不决定个案适用"]
def Edition.pinnedText : Edition → Option CnLaw.Edition.Version
  | .enacted2007 => some editionVersion_labor_contract_law_2007
  | .amended2012 => some editionVersion_labor_contract_law

/-- 公共选版入口；专题仍可明确限定已核对的版别集合。 -/
@[legal_auxiliary "复用统一版别窗口查询，不决定个案适用"]
def textInForceOn (editions : List Edition) (day : CnLaw.Edition.Day) : CnLaw.Edition.Lookup :=
  laborContractFamily.textAt Edition.pinnedText editions day

@[legal_auxiliary "正文查表后回到同一统一版别身份"]
def editionInForceOn (editions : List Edition) (day : CnLaw.Edition.Day) : Option Edition :=
  laborContractFamily.identityAt Edition.pinnedText editions day

example :
    textInForceOn [.enacted2007, .amended2012] 20130630 = .unique editionVersion_labor_contract_law_2007 := by decide
example :
    textInForceOn [.enacted2007, .amended2012] 20130701 = .unique editionVersion_labor_contract_law := by decide

end CnLaw.Semantics.Social.LaborContract.Editions
