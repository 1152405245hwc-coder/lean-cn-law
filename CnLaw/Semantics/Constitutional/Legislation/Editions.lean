import CnLaw.Generated.EditionHistory
import CnLaw.Kernel.LegalModel.Attributes

/-! # 立法法统一版别与整法效力
2000年制定版身份已知，仓库未固定其独立历史全文及整法窗口。2015、2023年文本引用既有语料和修正事件；具体条款沿革在各专题。 -/
namespace CnLaw.Semantics.Constitutional.Legislation.Editions
open CnLaw.Generated.EditionHistory

/-- 统一版别身份；正文和效力窗口只引用已固定元数据。 -/
inductive Edition where
  | enacted2000 | amended2015 | amended2023
  deriving DecidableEq, Repr

/-- 正式法名在两版中相同。2015年的语料标题附版本标注，该标签在 Generated 单独保留，不当作另一个正式法名。 -/
@[legal_edition_family]
def legislationFamily : CnLaw.Edition.Family Edition :=
  { instrument := editionRef_legislation_law.instrument
    registered := [(.enacted2000, ⟨originalEditionRef_legislation_law, "中华人民共和国立法法"⟩), (.amended2015, ⟨editionRef_legislation_law_2015, "中华人民共和国立法法"⟩), (.amended2023, ⟨editionRef_legislation_law, "中华人民共和国立法法"⟩) ]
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
  | .enacted2000 => none
  | .amended2015 => some editionVersion_legislation_law_2015
  | .amended2023 => some editionVersion_legislation_law

/-- 公共选版入口；专题仍可明确限定已核对的版别集合。 -/
@[legal_auxiliary "复用统一版别窗口查询，不决定个案适用"]
def textInForceOn (editions : List Edition) (day : CnLaw.Edition.Day) : CnLaw.Edition.Lookup :=
  legislationFamily.textAt Edition.pinnedText editions day

@[legal_auxiliary "正文查表后回到同一统一版别身份"]
def editionInForceOn (editions : List Edition) (day : CnLaw.Edition.Day) : Option Edition :=
  legislationFamily.identityAt Edition.pinnedText editions day

-- 旧版标题的编辑性版别后缀保留在生成语料标签中，不把它自动当作另一正式法名。
example : CnLaw.Edition.resolveNamed legislationFamily.namedReferences "中华人民共和国立法法"
    (some "2015-03-15") = some editionRef_legislation_law_2015 := by decide
example : CnLaw.Edition.resolveNamed legislationFamily.namedReferences editionLabel_legislation_law_2015
    (some "2015-03-15") = none := by decide

-- 制定日期的身份已由现有语料的原制定日元数据核对；仍没有原版全文窗口。
example : legislationFamily.reference? .enacted2000 = some originalEditionRef_legislation_law := by decide
example : Edition.pinnedText .enacted2000 = none := rfl
example : textInForceOn [.enacted2000] 20000701 = .outsideRecordedPeriods := by decide
example :
    textInForceOn [.amended2015, .amended2023] 20230314 = .unique editionVersion_legislation_law_2015 := by decide
example :
    textInForceOn [.amended2015, .amended2023] 20230315 = .unique editionVersion_legislation_law := by decide

end CnLaw.Semantics.Constitutional.Legislation.Editions
