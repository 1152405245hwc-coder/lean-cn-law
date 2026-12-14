import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 地方各级政府的负责、报告及统一领导（第110条）

第一款本级人大与闭会期间县级以上本级常委会是不同责任对象；第二款
上一级行政机关与国务院统一领导、服从规则分别建模。不能把负责、报告、
领导、服从等同一种职权，也不从机关类别推定具体上下级关系。
-/
namespace CnLaw.Semantics.Constitution.LocalOrgans.GovernmentAccountability

open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.LocalOrgans
open CnLaw.Semantics.Shared.ActionVocabulary

/-- 作用对象是法定关系而非某一未核实的具名地方机关。 -/
@[legal_model, legal_non_action] inductive Recipient where
  | sameLevelCongress | sameLevelStandingCommittee | upperAdministration | stateCouncil
  deriving DecidableEq, Repr

@[legal_model] def congressDuties : LegalModel (List (Action × Recipient)) :=
  ⟨{ source := constitutionFamily.source .amended2018 110 "1"
      "地方各级人民政府对本级人民代表大会负责并报告工作。"
     methods := [.literal]
     conclusion := "各地方政府对本级人大负责并报告工作。"
     scopeNote := "本级关系、机关身份与实际履行须另核。" },
    [(.beResponsible,.sameLevelCongress),(.report,.sameLevelCongress)]⟩

@[legal_model] def congressDutiesMapping : LegalModel.EnumerationMapping congressDuties :=
  { entries := [("对本级人民代表大会负责并报告工作",[(.beResponsible,.sameLevelCongress),(.report,.sameLevelCongress)])] }

@[norm_projection] def congressDutiesProjection : LegalModel.EnumerationProjection congressDuties :=
  { relation := .duty, actor := "地方各级人民政府"
    prerequisites := [],decode := congressDutiesMapping.decode,auditModelOmissions := true }

@[legal_model] def congressDutyActors : LegalModel (List OrgType) :=
  ⟨congressDuties.reading,[localGovernmentType]⟩

@[legal_model] def congressDutyActorsMapping : LegalModel.EnumerationMapping congressDutyActors :=
  { entries := [("地方各级人民政府",[localGovernmentType])] }

@[legal_model, legal_organization_use] def congressDutyActorsRefs :
    OrganizationReferences congressDutyActorsMapping := ⟨fun kind => some (.organizationType kind)⟩

@[norm_projection] def congressDutyActorsProjection : LegalModel.EnumerationProjection congressDutyActors :=
  { relation := .duty,focus := .subject "对本级人民代表大会负责并报告工作"
    prerequisites := [],decode := congressDutyActorsMapping.decode }

@[legal_model] def recessDuties : LegalModel (List (Action × Recipient)) :=
  ⟨{ source := constitutionFamily.source .amended2018 110 "1"
      "县级以上的地方各级人民政府在本级人民代表大会闭会期间，对本级人民代表大会常务委员会负责并报告工作。"
     methods := [.literal,.systematic]
     conclusion := "县级以上地方政府在本级人大闭会期间对本级人大常委会负责并报告工作。"
     scopeNote := "县级阈值及闭会条件共同限定本分句。" },
    [(.beResponsible,.sameLevelStandingCommittee),(.report,.sameLevelStandingCommittee)]⟩

@[legal_model] def recessDutiesMapping : LegalModel.EnumerationMapping recessDuties :=
  { entries := [("在本级人民代表大会闭会期间，对本级人民代表大会常务委员会负责并报告工作",
    [(.beResponsible,.sameLevelStandingCommittee),(.report,.sameLevelStandingCommittee)])] }

@[norm_projection] def recessDutiesProjection : LegalModel.EnumerationProjection recessDuties :=
  { relation := .duty,actor := "县级以上的地方各级人民政府"
    prerequisites := ["本级人民代表大会闭会期间"],decode := recessDutiesMapping.decode,
    auditModelOmissions := true }

@[legal_model] def recessActors : LegalModel (List (Level × OrgType)) :=
  ⟨recessDuties.reading,standingCommitteeScope.expected.map (fun l => (l,localGovernmentType))⟩

@[legal_model] def recessActorsMapping : LegalModel.EnumerationMapping recessActors :=
  { entries := [("县级以上的地方各级人民政府",[(.county,localGovernmentType),(.aboveCounty,localGovernmentType)])] }

@[legal_model, legal_organization_use] def recessActorsRefs :
    OrganizationReferences recessActorsMapping := ⟨fun pair => some (.organizationType pair.2)⟩

@[norm_projection] def recessActorsProjection : LegalModel.EnumerationProjection recessActors :=
  { relation := .duty
    focus := .subject "在本级人民代表大会闭会期间，对本级人民代表大会常务委员会负责并报告工作"
    prerequisites := ["本级人民代表大会闭会期间"],decode := recessActorsMapping.decode,
    auditModelOmissions := true }

/-! ## 第二款：上一级行政机关责任及国务院统一领导 -/

@[legal_model] def upperDuties : LegalModel (List (Action × Recipient)) :=
  ⟨{ source := constitutionFamily.source .amended2018 110 "2"
      "地方各级人民政府对上一级国家行政机关负责并报告工作。"
     methods := [.literal]
     conclusion := "各地方政府对上一级国家行政机关负责并报告工作。"
     scopeNote := "上一级关系必须由实际机关档案确认。" },
    [(.beResponsible,.upperAdministration),(.report,.upperAdministration)]⟩

@[legal_model] def upperDutiesMapping : LegalModel.EnumerationMapping upperDuties :=
  { entries := [("对上一级国家行政机关负责并报告工作",[(.beResponsible,.upperAdministration),(.report,.upperAdministration)])] }

@[norm_projection] def upperDutiesProjection : LegalModel.EnumerationProjection upperDuties :=
  { relation := .duty,actor := "地方各级人民政府"
    prerequisites := [],decode := upperDutiesMapping.decode,auditModelOmissions := true }

@[legal_model] def upperDutyActors : LegalModel (List OrgType) :=
  ⟨upperDuties.reading,[localGovernmentType]⟩

@[legal_model] def upperDutyActorsMapping : LegalModel.EnumerationMapping upperDutyActors :=
  { entries := [("地方各级人民政府",[localGovernmentType])] }

@[legal_model, legal_organization_use] def upperDutyActorsRefs :
    OrganizationReferences upperDutyActorsMapping := ⟨fun kind => some (.organizationType kind)⟩

@[norm_projection] def upperDutyActorsProjection : LegalModel.EnumerationProjection upperDutyActors :=
  { relation := .duty,focus := .subject "对上一级国家行政机关负责并报告工作"
    prerequisites := [],decode := upperDutyActorsMapping.decode }

@[legal_model] def stateCouncilCompliance : LegalModel (List (Action × Recipient)) :=
  ⟨{ source := constitutionFamily.source .amended2018 110 "2"
      "全国地方各级人民政府都是国务院统一领导下的国家行政机关，都服从国务院。"
     methods := [.literal,.systematic]
     conclusion := "地方各级人民政府服从国务院，另有其直属国家行政性质及统一领导关系。"
     scopeNote := "不把服从推定为某个具体指令已经合法发出或生效。" },
    [(.comply,.stateCouncil)]⟩

@[legal_model] def stateCouncilComplianceMapping : LegalModel.EnumerationMapping stateCouncilCompliance :=
  { entries := [("都服从国务院",[(.comply,.stateCouncil)])] }

@[legal_model, legal_organization_use] def stateCouncilComplianceRefs :
    OrganizationReferences stateCouncilComplianceMapping := ⟨fun pair => if pair.2 == .stateCouncil then some (.organization stateCouncilOrgId) else none⟩

@[norm_projection] def stateCouncilComplianceProjection : LegalModel.EnumerationProjection stateCouncilCompliance :=
  { relation := .duty,actor := "全国地方各级人民政府"
    prerequisites := [],decode := fun text => stateCouncilComplianceMapping.decode ("都" ++ text) }

@[legal_model] def stateCouncilComplianceActors : LegalModel (List OrgType) :=
  ⟨stateCouncilCompliance.reading,[localGovernmentType]⟩

@[legal_model] def stateCouncilComplianceActorsMapping : LegalModel.EnumerationMapping stateCouncilComplianceActors :=
  { entries := [("全国地方各级人民政府",[localGovernmentType])] }

@[legal_model, legal_organization_use] def stateCouncilComplianceActorsRefs :
    OrganizationReferences stateCouncilComplianceActorsMapping := ⟨fun kind => some (.organizationType kind)⟩

@[norm_projection] def stateCouncilComplianceActorsProjection : LegalModel.EnumerationProjection stateCouncilComplianceActors :=
  { relation := .duty,focus := .subject "服从国务院"
    prerequisites := [],decode := stateCouncilComplianceActorsMapping.decode }

/-- 统一领导和国家行政机关性质在原文明示。实际抽取 what 仅有服从国务院，
故以下两项不是已通过的结构化投影，整条不得计为完整。 -/
@[legal_model, legal_non_action] inductive AdministrativeStatus where
  | centrallyLed | stateAdministration deriving DecidableEq, Repr

@[legal_model] def governmentAdministrativeStatus : LegalModel (List AdministrativeStatus) :=
  ⟨stateCouncilCompliance.reading,[.centrallyLed,.stateAdministration]⟩

@[legal_model] def governmentAdministrativeStatusMapping :
    LegalModel.EnumerationMapping governmentAdministrativeStatus :=
  { entries := [("都是国务院统一领导下的国家行政机关",[.centrallyLed,.stateAdministration])] }

/-- 对应同级、上级及闭会事实，不因同一组织类别自动推断责任对象。 -/
@[legal_model] def accountabilityAt (actor : OrgType) (level : Option Level) (duty : Action × Recipient)
    (sameLevel upperLevel recess : FactStatus) : FactStatus :=
  if actor != localGovernmentType then .undetermined else
  match duty.2 with
  | .sameLevelCongress =>
      if congressDuties.expected.contains duty then sameLevel else .undetermined
  | .sameLevelStandingCommittee =>
      if recessDuties.expected.contains duty then FactStatus.all [
        (level.map (fun l => FactStatus.ofBool (l != .belowCounty))).getD .undetermined,sameLevel,recess]
      else .undetermined
  | .upperAdministration =>
      if upperDuties.expected.contains duty then upperLevel else .undetermined
  | .stateCouncil => if duty.1 == .comply then .established else .undetermined

@[legal_model] def accountabilityAtBinding :
    LegalModel (OrgType → Option Level → Action × Recipient → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ congressDuties.reading with supporting :=
      [⟨recessDuties.reading.source,.relatedProvision,"闭会期间本级常委会。 "⟩,
       ⟨upperDuties.reading.source,.relatedProvision,"上一级行政机关。 "⟩,
       ⟨stateCouncilCompliance.reading.source,.relatedProvision,"国务院统一领导及服从。 "⟩] },accountabilityAt⟩

example : accountabilityAt localGovernmentType (some .county) (.report,.sameLevelStandingCommittee)
    .established .established .undetermined = .undetermined := by decide

/-- 对县级政府的所有三态本级、上级、闭会事实，分别验证两条责任路径。
本级人大路径不以闭会为条件；常委会路径须同时核实本级关系与闭会，
向上级行政机关的责任则取上级关系，不与前两条合并成任一对象即可。 -/
example : ∀ (same upper recess : FactStatus),
    accountabilityAt localGovernmentType (some .county) (.report,.sameLevelCongress) same upper recess = same ∧
    accountabilityAt localGovernmentType (some .county) (.report,.sameLevelStandingCommittee) same upper recess = same.and recess ∧
    accountabilityAt localGovernmentType (some .county) (.report,.upperAdministration) same upper recess = upper := by
  intro same upper recess
  cases same <;> cases upper <;> cases recess <;> decide

/-- 本条不给县级以下政府设置同级常委会责任路径；层级未核定则待定。
负责或报告不等于对国务院的“服从”，不能因对象相同而互换动作。 -/
example : accountabilityAt localGovernmentType (some .belowCounty) (.report,.sameLevelStandingCommittee)
      .established .established .established = .negated ∧
    accountabilityAt localGovernmentType none (.report,.sameLevelStandingCommittee)
      .established .established .established = .undetermined ∧
    accountabilityAt localGovernmentType (some .county) (.report,.stateCouncil)
      .established .established .established = .undetermined := by decide

end CnLaw.Semantics.Constitution.LocalOrgans.GovernmentAccountability
