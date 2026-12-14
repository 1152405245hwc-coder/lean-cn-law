import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 县级以上地方人民政府对所属部门及下级政府的领导（第108条）

领导工作与改变、撤销不适当决定是不同权限；所属部门、下级政府也不是
同一组织关系。行政层级、具体隶属关系及“不适当”均须独立认定。
-/
namespace CnLaw.Semantics.Constitution.LocalOrgans.GovernmentLeadership

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.LocalOrgans
open CnLaw.Semantics.Shared.ActionVocabulary

/-- 地方政府所属工作部门是法定组织类别，并非其他机关的工作部门或一切事业单位。 -/
@[legal_model] def localGovernmentDepartmentType : OrgType :=
  ⟨"prc.local_people_government.department"⟩

@[legal_model] def localGovernmentDepartment : LegalModel OrgType :=
  ⟨{ source := constitutionFamily.source .amended2018 108 "1"
      "县级以上的地方各级人民政府领导所属各工作部门和下级人民政府的工作，有权改变或者撤销所属各工作部门和下级人民政府的不适当的决定。"
     methods := [.literal,.systematic]
     conclusion := "所属工作部门是本级地方人民政府内具有隶属关系的组织类别。"
     scopeNote := "类别不证明具体机关隶属关系、现存状态或权限。" },localGovernmentDepartmentType⟩

@[legal_model, legal_organization] def localGovernmentDepartmentNames : IdentityNames localGovernmentDepartment :=
  ⟨["所属各工作部门"],by decide,by decide,by decide,false,[]⟩

/-- 权力对象分为某机关的工作或其不适当决定，不把领导工作误作普遍撤销权。 -/
@[legal_model, legal_non_action] inductive Target where
  | work (organ : OrgType)
  | unsuitableDecision (organ : OrgType)
  deriving DecidableEq, Repr

@[legal_model] def leadershipPowers : LegalModel (List (Action × Target)) :=
  ⟨localGovernmentDepartment.reading,
   [(.lead,.work localGovernmentDepartmentType),(.lead,.work localGovernmentType),
    (.change,.unsuitableDecision localGovernmentDepartmentType),(.change,.unsuitableDecision localGovernmentType),
    (.revoke,.unsuitableDecision localGovernmentDepartmentType),(.revoke,.unsuitableDecision localGovernmentType)]⟩

@[legal_model] def leadershipPowersMapping : LegalModel.EnumerationMapping leadershipPowers :=
  { entries := [("领导所属各工作部门和下级人民政府的工作",
    [(.lead,.work localGovernmentDepartmentType),(.lead,.work localGovernmentType)]),
    ("有权改变或者撤销所属各工作部门和下级人民政府的不适当的决定",
     [(.change,.unsuitableDecision localGovernmentDepartmentType),(.change,.unsuitableDecision localGovernmentType),
      (.revoke,.unsuitableDecision localGovernmentDepartmentType),(.revoke,.unsuitableDecision localGovernmentType)])] }

@[legal_model] def targetRef (value : Action × Target) : Option OrgRef :=
  match value.2 with
  | .work organ | .unsuitableDecision organ => some (.organizationType organ)

@[legal_model, legal_organization_use] def leadershipPowersRefs :
    OrganizationReferences leadershipPowersMapping := ⟨targetRef⟩

@[norm_projection] def leadershipPowersProjection : LegalModel.EnumerationProjection leadershipPowers :=
  { relation := .authority,
    actor := "县级以上的地方各级人民政府", prerequisites := []
    decode := LegalModel.decodeCoveredClauses "，" leadershipPowersMapping.decode,
    auditModelOmissions := true }

@[legal_model] def governmentScope : LegalModel (List (Level × OrgType)) :=
  ⟨localGovernmentDepartment.reading,standingCommitteeScope.expected.map (fun l => (l,localGovernmentType))⟩

@[legal_model] def governmentScopeMapping : LegalModel.EnumerationMapping governmentScope :=
  { entries := [("县级以上的地方各级人民政府",[(.county,localGovernmentType),(.aboveCounty,localGovernmentType)])] }

@[legal_model, legal_organization_use] def governmentScopeRefs :
    OrganizationReferences governmentScopeMapping := ⟨fun pair => some (.organizationType pair.2)⟩

@[norm_projection] def governmentScopeProjection : LegalModel.EnumerationProjection governmentScope :=
  { relation := .authority
    focus := .subject "领导所属各工作部门和下级人民政府的工作，有权改变或者撤销所属各工作部门和下级人民政府的不适当的决定"
    prerequisites := [], decode := governmentScopeMapping.decode, auditModelOmissions := true }

/-- 只有特定隶属关系证据与法定主体层级成立时才评价权限；改变或撤销还要求
具体决定不适当。不因缺证就断言不存在其他授权。 -/
@[legal_model] def authorityAt (actor : OrgType) (level : Option Level) (power : Action × Target)
    (belongsToGovernment lowerGovernment unsuitable : FactStatus) : FactStatus :=
  if actor != localGovernmentType || !leadershipPowers.expected.contains power then .undetermined else
  let eligible := (level.map (fun l => FactStatus.ofBool (l != .belowCounty))).getD .undetermined
  let target := match power.2 with
    | .work org | .unsuitableDecision org => org
  let relation := if target == localGovernmentDepartmentType then belongsToGovernment else lowerGovernment
  let condition := match power.2 with
    | .work _ => .established
    | .unsuitableDecision _ => unsuitable
  FactStatus.all [eligible,relation,condition]

@[legal_model] def authorityAtBinding :
    LegalModel (OrgType → Option Level → Action × Target → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨leadershipPowers.reading,authorityAt⟩

example : authorityAt localGovernmentType (some .county) (.lead,.work localGovernmentDepartmentType)
      .established .undetermined .undetermined = .established ∧
    authorityAt localGovernmentType (some .county) (.revoke,.unsuitableDecision localGovernmentType)
      .established .established .undetermined = .undetermined := by decide

end CnLaw.Semantics.Constitution.LocalOrgans.GovernmentLeadership
