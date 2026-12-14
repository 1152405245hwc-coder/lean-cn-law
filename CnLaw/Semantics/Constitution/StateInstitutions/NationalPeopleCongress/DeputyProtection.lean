import CnLaw.Semantics.Constitution.Editions
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 全国人大代表人身措施保障（第74条）

2018年文本区分开会与闭会两种许可主体。代表身份及具体逮捕或刑事审判事实须由调用方核定。

## 许可主体和三态结果
第74条明示全国人大代表非经许可不受逮捕或者刑事审判。开会期间许可主体为大会主席团，闭会期间为常委会。
模型仅判断该项保障是否适用；正结果并非程序上绝对不得措施，负结果也不是一般措施合法性结论。
核验中的许可事实须针对同一代表和本次措施，不能把另一时期、另一机关的许可移用。
代表资格及措施性质、其他法定保障和司法程序不在本模型判断范围。独立核验区分错误机关及未知许可。
-/

namespace CnLaw.Semantics.Constitution.DeputyProtection

open CnLaw.Organization

/-! ## 第74条：代表的逮捕和刑事审判保障 -/

/-- 代表人身措施保障的会期条件只有开会和闭会；输入须先由事实证明选择哪一类，而不是由许可机关倒推。 -/
@[legal_model, legal_non_action] inductive Session where
  | sitting | recess
  deriving DecidableEq, Repr

/-- 许可证据须针对本次措施及该名代表。
在开会期间取主席团许可事实的否定，在闭会期间取常委会许可事实的否定。另一机关的许可不替代本期要求；未知许可仍是未知。 -/
@[legal_model] def protectionApplies (session : Session) (presidium standingCommittee : FactStatus) : FactStatus :=
  match session with
  | .sitting => presidium.not
  | .recess => standingCommittee.not


@[legal_model] def protectionBinding :=
  CnLaw.LegalModel.mk
    { source := (constitutionFamily.source .amended2018 74 "1" "全国人民代表大会代表，非经全国人民代表大会会议主席团许可，在全国人民代表大会闭会期间非经全国人民代表大会常务委员会许可，不受逮捕或者刑事审判。"), methods := [.literal]
      conclusion := "人大开会期间须主席团许可，闭会期间须常委会许可，否则代表不受逮捕或刑事审判。"
      scopeNote := "许可须针对该代表及措施；未知许可不作否定认定。" }
    ((protectionApplies))

/-- 普通文义结合闭会特别规定区分会期；“会议主席团”是开会许可路径的原文见证，
并非条文另写“开会期间”。实际会期仍需事实核定。 -/
@[legal_model] def sessionBinding : CnLaw.LegalModel (List Session) :=
  CnLaw.LegalModel.mk protectionBinding.reading [.sitting,.recess]

@[legal_model] def sessionMapping : CnLaw.LegalModel.EnumerationMapping sessionBinding :=
  { entries := [("全国人民代表大会代表，非经全国人民代表大会会议主席团许可",[.sitting]), ("在全国人民代表大会闭会期间非经全国人民代表大会常务委员会许可，不受逮捕或者刑事审判",[.recess])]
    termsPresent := by simp
    distinctTerms := by simp }

/-- 本条的两类措施；不把“刑事审判”泛化到全部诉讼行为。
本条保护的解除本身不证明措施符合其他法定程序。 -/
@[legal_model, legal_non_action] inductive Measure where
  | arrest | criminalTrial deriving DecidableEq, Repr

@[legal_model] def protectedMeasures : CnLaw.LegalModel (List Measure) :=
  ⟨protectionBinding.reading,[.arrest,.criminalTrial]⟩

@[legal_model] def protectedMeasureMapping : CnLaw.LegalModel.EnumerationMapping protectedMeasures :=
  { entries := [("逮捕",[.arrest]),("刑事审判",[.criminalTrial])] }

/-- 两类措施均受相同会期及适格许可路径约束。
这里只评价本条保障，不认定实际代表身份或其他刑事程序合法性。 -/
@[legal_model] def measureProtection (measure : Measure) (session : Session)
    (presidium standingCommittee : FactStatus) : FactStatus :=
  if protectedMeasures.expected.contains measure then protectionApplies session presidium standingCommittee else .undetermined

@[legal_model] def measureProtectionBinding :
    CnLaw.LegalModel (Measure → Session → FactStatus → FactStatus → FactStatus) :=
  ⟨protectionBinding.reading,measureProtection⟩

/-- 已获本次适格许可时本条“不受措施”保障不适用；许可缺证保持待定。
两种会期、两类措施及全部三态许可组合逐一核验。 -/
example (measure : Measure) (presidium committee : FactStatus) :
    measureProtection measure .sitting presidium committee = presidium.not ∧
    measureProtection measure .recess presidium committee = committee.not := by
  cases measure <;> cases presidium <;> cases committee <;> decide

/-! 当前实际抽取以“经许可”作为豁免记录的正条件，原文则为“非经许可”
不受逮捕或刑事审判。仅有相同引句不能消除这一极性区别。
本模型保持否定许可规则，结构化对照仍待抽取侧独立复核。 -/
@[norm_projection] def protectionQuotation : CnLaw.LegalModel.HistoricalQuotationProjection :=
  CnLaw.LegalModel.HistoricalQuotationProjection.ofModels [protectedMeasures]

end CnLaw.Semantics.Constitution.DeputyProtection
