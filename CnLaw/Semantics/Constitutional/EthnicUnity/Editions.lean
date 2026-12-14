import CnLaw.Generated.ValidityEvents
import CnLaw.Kernel.LegalModel.Attributes

/-! # 民族团结进步促进法版本
本文件形式化第65条整法施行规定。公布/版别日期与施行日期分列；
个案是否适用本法不由本模型判断。 -/
namespace CnLaw.Semantics.Constitutional.EthnicUnity.Editions
open CnLaw.Generated.ValidityEvents

/-- 已登记的制定版。后续新版本由固定法源支持后再加入。 -/
inductive Edition where | enacted2026
  deriving DecidableEq, Repr

@[legal_edition_family]
def ethnicUnityFamily : CnLaw.Edition.Family Edition :=
  { instrument := edition_cn_02_055_2026_03_12.instrument
    registered := [(.enacted2026, nationalName_cn_02_055)]
    nonempty := by decide
    sameInstrument := by decide
    uniqueKeys := by decide
    uniqueValues := by decide }

@[legal_auxiliary "专题限制已核对的版本"]
abbrev ScopedEdition (editions : List Edition) := CnLaw.Edition.Selection editions

@[legal_auxiliary "使用固定版本及整法施行窗口"]
def Edition.pinnedText : Edition → Option CnLaw.Edition.Version
  | .enacted2026 => some nationalVersion_cn_02_055

@[legal_auxiliary "统一整法效力查表"]
def textInForceOn (editions : List Edition) (day : CnLaw.Edition.Day) : CnLaw.Edition.Lookup :=
  ethnicUnityFamily.textAt Edition.pinnedText editions day

/-- 第65条明确规定整法施行，原文及效力日期由固定版本登记提供。 -/
@[legal_model, legal_validity_event]
def commencement : LegalModel CnLaw.TemporalValidity.Directive :=
  LegalModel.validity
    { source := review_cn_02_055_2026_03_12_65_1.source
      methods := [.literal]
      conclusion := "第65条规定本法自原文明示日期起施行。"
      scopeNote := "整法文本效力，不确定个案适用或过渡规则。" }
    review_cn_02_055_2026_03_12_65_1 rfl

example : textInForceOn [.enacted2026] 20260630 = .outsideRecordedPeriods := by decide
example : textInForceOn [.enacted2026] 20260701 = .unique nationalVersion_cn_02_055 := by decide

end CnLaw.Semantics.Constitutional.EthnicUnity.Editions
