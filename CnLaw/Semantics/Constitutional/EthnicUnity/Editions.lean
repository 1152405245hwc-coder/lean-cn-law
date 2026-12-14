import CnLaw.Generated.ValidityEvents
import CnLaw.Kernel.LegalModel.Attributes

/-! # 民族团结进步促进法版本
本文件形式化第65条整法施行规定。公布/版别日期与施行日期分列；
个案是否适用本法不由本模型判断。 -/
namespace CnLaw.Semantics.Constitutional.EthnicUnity.Editions
open CnLaw.Generated.ValidityEvents

/-- 第65条明确规定整法施行，原文及效力日期由固定版本登记提供。 -/
@[legal_model, legal_validity_event]
def commencement : LegalModel CnLaw.TemporalValidity.Directive :=
  LegalModel.validity
    { source := review_cn_02_055_2026_03_12_65_1.source
      methods := [.literal]
      conclusion := "第65条规定本法自原文明示日期起施行。"
      scopeNote := "整法文本效力，不确定个案适用或过渡规则。" }
    review_cn_02_055_2026_03_12_65_1 rfl

end CnLaw.Semantics.Constitutional.EthnicUnity.Editions
