import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.GovernmentLeadership
import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Semantics.Shared.OpenEnumeration

/-!
# 地方政府的行政职权与执行义务（第107条）

第一款县级以上政府依法管理本行政区域各项行政工作，含开放列举、
发文权和行政人事职权。第二款乡、民族乡、镇政府的执行对象、上下级与
本地域管理分别核对。第三款省、直辖市政府决定三类基层单位的建置和
区域划分，不能擅自扩张至其他单位。具体职权与实际地域仍须证据。
-/
namespace CnLaw.Semantics.Constitution.LocalOrgans.GovernmentFunctions

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.LocalOrgans
open CnLaw.Semantics.Shared.ActionVocabulary

/-! ## 第一款：县级以上政府的明列事项及开放工作范围 -/

@[legal_model, legal_non_action] inductive Sector where
  | economy | education | science | culture | health | sports | urbanRuralConstruction
  | finance | civilAffairs | publicSecurity | ethnicAffairs | judicialAdministration
  | familyPlanning | otherAdministrativeWork deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive Target where
  | sector (sector : Sector)
  | decision | order | administrativeStaff
  deriving DecidableEq, Repr

/-- 原文中的“等行政工作”保留开放标记，不枚举未知具体事项。 -/
@[legal_model] def countyPowers : LegalModel (List (Action × Target)) :=
  ⟨{ source := constitutionFamily.source .amended2018 107 "1"
      "县级以上地方各级人民政府依照法律规定的权限，管理本行政区域内的经济、教育、科学、文化、卫生、体育事业、城乡建设事业和财政、民政、公安、民族事务、司法行政、计划生育等行政工作，发布决定和命令，任免、培训、考核和奖惩行政工作人员。"
     methods := [.literal,.systematic]
     conclusion := "县级以上地方政府依法具有本区域管理、发文和行政人事职权，明列事项含开放范围。"
     scopeNote := "其他行政工作另需法定授权，不能仅凭等字认定具体权限；人事对象为行政工作人员。" },
    (([Sector.economy,.education,.science,.culture,.health,.sports,.urbanRuralConstruction,
      .finance,.civilAffairs,.publicSecurity,.ethnicAffairs,.judicialAdministration,.familyPlanning,.otherAdministrativeWork] : List Sector).map
      (fun matter => (Action.manage,Target.sector matter))) ++
    [(.issue,.decision),(.issue,.order),(.appoint,.administrativeStaff),(.remove,.administrativeStaff),
     (.train,.administrativeStaff),(.assess,.administrativeStaff),(.reward,.administrativeStaff),(.discipline,.administrativeStaff)]⟩

@[legal_model] def countyPowersMapping : LegalModel.EnumerationMapping countyPowers :=
  { entries := [("管理本行政区域内的经济",[(.manage,.sector .economy)]),("教育",[(.manage,.sector .education)]),
    ("科学",[(.manage,.sector .science)]),("文化",[(.manage,.sector .culture)]),
    ("卫生",[(.manage,.sector .health)]),("体育事业",[(.manage,.sector .sports)]),
    ("城乡建设事业和财政",[(.manage,.sector .urbanRuralConstruction),(.manage,.sector .finance)]),
    ("民政",[(.manage,.sector .civilAffairs)]),("公安",[(.manage,.sector .publicSecurity)]),
    ("民族事务",[(.manage,.sector .ethnicAffairs)]),("司法行政",[(.manage,.sector .judicialAdministration)]),
    ("计划生育等行政工作",[(.manage,.sector .familyPlanning),(.manage,.sector .otherAdministrativeWork)]),
    ("发布决定和命令",[(.issue,.decision),(.issue,.order)]),
    ("任免",[(.appoint,.administrativeStaff),(.remove,.administrativeStaff)]),
    ("培训",[(.train,.administrativeStaff)]),
    ("考核和奖惩行政工作人员",[(.assess,.administrativeStaff),(.reward,.administrativeStaff),(.discipline,.administrativeStaff)])] }

@[norm_projection] def countyPowersProjection : LegalModel.EnumerationProjection countyPowers :=
  { relation := .authority, actor := "县级以上地方各级人民政府"
    prerequisites := ["依照法律规定的权限"], territorialScope := some "本行政区域内",
    decode := fun text => do
      let [management,issuance,personnel] := text.splitOn "，" | none
      let a ← LegalModel.decodeCoveredClauses "、" countyPowersMapping.decode management
      let b ← countyPowersMapping.decode issuance
      let c ← LegalModel.decodeCoveredClauses "、" countyPowersMapping.decode personnel
      return a ++ b ++ c
    auditModelOmissions := true }

@[legal_model] def countyActors : LegalModel (List (Level × OrgType)) :=
  ⟨countyPowers.reading,standingCommitteeScope.expected.map (fun level => (level,localGovernmentType))⟩

@[legal_model] def countyActorsMapping : LegalModel.EnumerationMapping countyActors :=
  { entries := [("县级以上地方各级人民政府依照法律规定的权限",
    [(.county,localGovernmentType),(.aboveCounty,localGovernmentType)])] }

@[legal_model, legal_organization_use] def countyActorRefs :
    OrganizationReferences countyActorsMapping := ⟨fun pair => some (.organizationType pair.2)⟩

@[norm_projection] def countyActorsProjection : LegalModel.EnumerationProjection countyActors :=
  { relation := .authority
    focus := .subject "管理本行政区域内的经济、教育、科学、文化、卫生、体育事业、城乡建设事业和财政、民政、公安、民族事务、司法行政、计划生育等行政工作，发布决定和命令，任免、培训、考核和奖惩行政工作人员"
    prerequisites := ["依照法律规定的权限"], territorialScope := some "本行政区域内",
    decode := fun text => countyActorsMapping.decode (text ++ "依照法律规定的权限"),
    auditModelOmissions := true }

/-- 开放事项须有另行适用证据；无证不从等字自动认定授权。
本行政区域限定适用于管理事项，发文及人事范围以相应法定权力另核。 -/
@[legal_model] def countyAuthority (actor : OrgType) (level : Option Level) (power : Action × Target)
    (legalAuthority territorial additionalBasis : FactStatus) : FactStatus :=
  if actor != localGovernmentType then .undetermined else
  let levelStatus := (level.map (fun l => FactStatus.ofBool (l != .belowCounty))).getD .undetermined
  let explicitlyListed := countyPowers.expected.contains power && power.2 != .sector .otherAdministrativeWork
  let residual : CnLaw.Semantics.ComparisonConditions.Residual _root_.Unit :=
    .explicit (fun _ => additionalBasis)
  let scope := if power == (.manage,.sector .otherAdministrativeWork) then
      residual.assess .negated ()
    else FactStatus.ofBool explicitlyListed
  let territory := match power.2 with
    | .sector _ => territorial
    | _ => .established
  FactStatus.all [levelStatus,legalAuthority,territory,scope]

@[legal_model] def countyAuthorityBinding :
    LegalModel (OrgType → Option Level → Action × Target → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨countyPowers.reading,countyAuthority⟩

/-! ## 第二款：基层政府执行和管理事项 -/

@[legal_model, legal_non_action] inductive TownshipTarget where
  | localCongressResolution | upperAdministrativeDecision | upperAdministrativeOrder
  | localAdministration deriving DecidableEq, Repr

@[legal_model] def townshipPowers : LegalModel (List (Action × TownshipTarget)) :=
  ⟨{ source := constitutionFamily.source .amended2018 107 "2"
      "乡、民族乡、镇的人民政府执行本级人民代表大会的决议和上级国家行政机关的决定和命令，管理本行政区域内的行政工作。"
     methods := [.literal]
     conclusion := "三类基层政府依法执行本级人大决议及上级行政机关决定命令，并管本区行政工作。"
     scopeNote := "同级与上级关系及实际地域分别核验。" },
    [(.execute,.localCongressResolution),(.execute,.upperAdministrativeDecision),
     (.execute,.upperAdministrativeOrder),(.manage,.localAdministration)]⟩

@[legal_model] def townshipPowersMapping : LegalModel.EnumerationMapping townshipPowers :=
  { entries := [("执行本级人民代表大会的决议和上级国家行政机关的决定和命令",
       [(.execute,.localCongressResolution),(.execute,.upperAdministrativeDecision),(.execute,.upperAdministrativeOrder)]),
    ("管理本行政区域内的行政工作",[(.manage,.localAdministration)])] }

@[norm_projection] def townshipPowersProjection : LegalModel.EnumerationProjection townshipPowers :=
  { relation := .duty, actor := "乡、民族乡、镇的人民政府"
    prerequisites := [], territorialScope := some "本行政区域内",
    decode := LegalModel.decodeCoveredClauses "，" townshipPowersMapping.decode,
    auditModelOmissions := true }

@[legal_model] def townshipActors : LegalModel (List Unit) :=
  ⟨townshipPowers.reading,[.township,.ethnicTownship,.town]⟩

@[legal_model] def townshipActorsMapping : LegalModel.EnumerationMapping townshipActors :=
  { entries := [("乡、民族乡、镇的人民政府",[.township,.ethnicTownship,.town])] }

@[norm_projection] def townshipActorsProjection : LegalModel.EnumerationProjection townshipActors :=
  { relation := .duty
    focus := .subject "执行本级人民代表大会的决议和上级国家行政机关的决定和命令，管理本行政区域内的行政工作"
    prerequisites := [], territorialScope := some "本行政区域内",
    decode := townshipActorsMapping.decode, auditModelOmissions := true }

@[legal_model] def townshipAuthority (actor : OrgType) (unit : Unit) (power : Action × TownshipTarget)
    (sameLevelCongress upperStateAdministration territorial : FactStatus) : FactStatus :=
  if actor != localGovernmentType || !townshipActors.expected.contains unit ||
    !townshipPowers.expected.contains power then .undetermined else
  match power.2 with
  | .localCongressResolution => sameLevelCongress
  | .upperAdministrativeDecision | .upperAdministrativeOrder => upperStateAdministration
  | .localAdministration => territorial

@[legal_model] def townshipAuthorityBinding :
    LegalModel (OrgType → Unit → Action × TownshipTarget → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨townshipPowers.reading,townshipAuthority⟩

/-! ## 第三款：基层单位的建置及区域划分 -/

@[legal_model, legal_non_action] inductive DistrictMatter where
  | establishment | territorialDivision deriving DecidableEq, Repr

@[legal_model] def districtDecisions : LegalModel (List (Unit × DistrictMatter)) :=
  ⟨{ source := constitutionFamily.source .amended2018 107 "3"
      "省、直辖市的人民政府决定乡、民族乡、镇的建置和区域划分。"
     methods := [.literal]
     conclusion := "省、直辖市政府决定乡、民族乡、镇的建置和区域划分。"
     scopeNote := "本款明列省和直辖市；不把自治区或其他区划事项默认为同一授权。" },
    townshipActors.expected.flatMap (fun u => [(u,.establishment),(u,.territorialDivision)])⟩

@[legal_model] def districtDecisionsMapping : LegalModel.EnumerationMapping districtDecisions :=
  { entries := [("决定乡、民族乡、镇的建置和区域划分",
    [(.township,.establishment),(.township,.territorialDivision),(.ethnicTownship,.establishment),
     (.ethnicTownship,.territorialDivision),(.town,.establishment),(.town,.territorialDivision)])] }

@[norm_projection] def districtDecisionsProjection : LegalModel.EnumerationProjection districtDecisions :=
  { relation := .authority, actor := "省、直辖市的人民政府"
    prerequisites := [], decode := districtDecisionsMapping.decode, auditModelOmissions := true }

@[legal_model] def districtDecisionActors : LegalModel (List Unit) :=
  ⟨districtDecisions.reading,[.province,.municipality]⟩

@[legal_model] def districtDecisionActorsMapping : LegalModel.EnumerationMapping districtDecisionActors :=
  { entries := [("省、直辖市的人民政府",[.province,.municipality])] }

@[norm_projection] def districtDecisionActorsProjection : LegalModel.EnumerationProjection districtDecisionActors :=
  { relation := .authority
    focus := .subject "决定乡、民族乡、镇的建置和区域划分", prerequisites := [],
    decode := districtDecisionActorsMapping.decode, auditModelOmissions := true }

@[legal_model] def districtDecisionAuthority (actor : OrgType) (actorUnit target : Unit)
    (matter : DistrictMatter) (belongs : FactStatus) : FactStatus :=
  if actor == localGovernmentType && districtDecisionActors.expected.contains actorUnit &&
    districtDecisions.expected.contains (target,matter) then belongs else .undetermined

@[legal_model] def districtDecisionAuthorityBinding :
    LegalModel (OrgType → Unit → Unit → DistrictMatter → FactStatus → FactStatus) :=
  ⟨districtDecisions.reading,districtDecisionAuthority⟩

example : countyAuthority localGovernmentType (some .county) (.manage,.sector .otherAdministrativeWork)
    .established .established .undetermined = .undetermined ∧
    districtDecisionAuthority localGovernmentType .autonomousRegion .town .establishment .established
      = .undetermined := by decide

end CnLaw.Semantics.Constitution.LocalOrgans.GovernmentFunctions
