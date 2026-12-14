import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 人民调解委员会的法定职能（《人民调解法》第7条、第8条第一款）

2010年8月28日通过、公布，2011年1月1日施行。
政府网全文：https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/201101/t20110101_781290.html
第7、8条另与仓库固定全国语料逐条核引。宪法第111条第二款明确组织的
设立与自治组织整体职责；第7条才直接将调解民间纠纷的职能赋予人民调解委员会。
-/
namespace CnLaw.Semantics.PeopleMediation
open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.LocalOrgans (mediationCommitteeType residentCommitteeType villageCommitteeType)
open CnLaw.Semantics.Shared.ActionVocabulary

inductive Edition where | enacted2010 deriving DecidableEq, Repr

@[legal_edition_family] def mediationFamily : CnLaw.Edition.Family Edition :=
  { instrument := "cn_09_009"
    registered := [(.enacted2010, ⟨⟨"cn_09_009","2010-08-28"⟩,"中华人民共和国人民调解法"⟩)]
    nonempty := by decide, sameInstrument := by decide, uniqueKeys := by decide, uniqueValues := by decide }

@[legal_model] def mediationIdentity : LegalModel OrgType :=
  ⟨{ source := mediationFamily.source .enacted2010 7 "1" "人民调解委员会是依法设立的调解民间纠纷的群众性组织。"
     methods := [.literal,.systematic]
     conclusion := "人民调解委员会是为调解民间纠纷依法设立的群众性组织，复用宪法组织类别。"
     scopeNote := "不是仅限居民委员会、村民委员会之下；具体设立事实另核。" }, mediationCommitteeType⟩

@[legal_model, legal_organization] def mediationNames : IdentityNames mediationIdentity :=
  ⟨["人民调解委员会"], by decide, by decide, by decide, true, []⟩

/-- 本条明确的是法定组织类型的任务，不推定机构实际依法设立，
也不替代自愿平等、个案程序及争议性质等其他条件。 -/
@[legal_model] def mediationFunction (kind : OrgType) (action : Action) : FactStatus :=
  if kind == mediationCommitteeType && action == .mediate then .established else .undetermined

@[legal_model] def mediationFunctionBinding : LegalModel (OrgType → Action → FactStatus) :=
  ⟨mediationIdentity.reading, mediationFunction⟩

@[legal_model] def mediationActions : LegalModel (List Action) :=
  ⟨mediationIdentity.reading, [.mediate]⟩

@[legal_model] def mediationActionsMapping : LegalModel.EnumerationMapping mediationActions :=
  ⟨[("调解民间纠纷",[.mediate])], by decide, by decide, by decide, by decide⟩

@[norm_projection] def mediationActionProjection : LegalModel.EnumerationProjection mediationActions :=
  { relation := .composition, paragraphRelations := [.composition], actor := "人民调解委员会"
    prerequisites := [], decode := fun text =>
      if text == "人民调解委员会是依法设立的调解民间纠纷的群众性组织" then
        mediationActionsMapping.decode "调解民间纠纷" else none
    variants := [(fun t => t.replace "调解民间纠纷" "裁决民间纠纷", none)]
    wrongActors := ["治安保卫委员会"], auditModelOmissions := true }

example : mediationFunction mediationCommitteeType .mediate = .established := by decide
example : mediationFunction residentCommitteeType .mediate = .undetermined := by decide

end CnLaw.Semantics.PeopleMediation
