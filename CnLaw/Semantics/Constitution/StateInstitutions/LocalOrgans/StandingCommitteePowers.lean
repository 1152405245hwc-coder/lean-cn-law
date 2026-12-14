import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 地方人大常委会的职权（第104条）

县级以上为共同主体条件；六个分句分别规定重大事项、监督、两种撤销、
人事任免决定、闭会期间个别上级代表的罢免及补选。各事项的地域、本级或
上下级关系、不适当判断、法定权限或闭会条件不能互相移用。
-/
namespace CnLaw.Semantics.Constitution.LocalOrgans.StandingCommitteePowers

open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.LocalOrgans
open CnLaw.Semantics.Shared.ActionVocabulary

/-- 只表示职权的法定对象。动作直接复用 Shared.ActionVocabulary。 -/
@[legal_model, legal_non_action] inductive Target where
  | majorLocalMatter
  | supervised (organ : OrgType)
  | governmentDecision | governmentOrder | lowerCongressResolution
  | appointment | removal | upperDeputy
  deriving DecidableEq, Repr

@[legal_model] def majorMatterPowers : LegalModel (List (Action × Target)) :=
  ⟨{ source := constitutionFamily.source .amended2018 104 "1"
       "县级以上的地方各级人民代表大会常务委员会讨论、决定本行政区域内各方面工作的重大事项；"
     methods := [.literal,.systematic]
     conclusion := "县级以上地方人大常委会讨论、决定本行政区域重大事项。"
     scopeNote := "重大性须另有依据；不将地域范围扩大至其他地方。" },
    [(.deliberate,.majorLocalMatter),(.decide,.majorLocalMatter)]⟩

@[legal_model] def majorMatterMapping : LegalModel.EnumerationMapping majorMatterPowers :=
  { entries := [("讨论、决定本行政区域内各方面工作的重大事项",[(.deliberate,.majorLocalMatter),(.decide,.majorLocalMatter)])] }

@[norm_projection] def majorMatterProjection : LegalModel.EnumerationProjection majorMatterPowers :=
  { relation := .authority,
    actor := "县级以上的地方各级人民代表大会常务委员会", prerequisites := []
    territorialScope := some "本行政区域内", decode := majorMatterMapping.decode,
    auditModelOmissions := true }

-- 共同主体词组由第96条的县级阈值模型提供实际层级。
@[legal_model] def committeeScope : LegalModel (List (Level × OrgType)) :=
  ⟨majorMatterPowers.reading,standingCommitteeScope.expected.map (fun level => (level,localStandingCommitteeType))⟩

@[legal_model] def committeeScopeMapping : LegalModel.EnumerationMapping committeeScope :=
  { entries := [("县级以上的地方各级人民代表大会常务委员会",
    [(.county,localStandingCommitteeType),(.aboveCounty,localStandingCommitteeType)])] }

@[legal_model, legal_organization_use] def committeeScopeRefs :
    OrganizationReferences committeeScopeMapping := ⟨fun pair => some (.organizationType pair.2)⟩

@[norm_projection] def committeeScopeProjection : LegalModel.EnumerationProjection committeeScope :=
  { relation := .authority
    focus := .subject "讨论、决定本行政区域内各方面工作的重大事项"
    prerequisites := [], territorialScope := some "本行政区域内",
    decode := committeeScopeMapping.decode, auditModelOmissions := true }

/-! ## 监督本级机关；2018年增列监察委员会 -/

@[legal_versioned_model] def supervisedOrganVersions :=
  LegalModel.Versioned.fromEditions constitutionFamily (fun (organs : List OrgType) =>
    organs.map fun org => (Action.supervise,Target.supervised org)) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004] 104 "1"
      "监督本级人民政府、人民法院和人民检察院的工作；"
      (fun source => { source := source, methods := [.literal,.historical]
                       conclusion := "旧版明列本级政府、法院和检察院三类监督对象。"
                       scopeNote := "不外推到其他法律机关。" })
      [localGovernmentType,localCourtType,localProcuratorateType],
    .at .amended2018 104 "1" "监督本级人民政府、监察委员会、人民法院和人民检察院的工作；"
      (fun source => { source := source, methods := [.literal,.historical]
                       conclusion := "2018年增列本级监察委员会，仍为监督工作关系。"
                       scopeNote := "本级身份须查证；监督不等于代行其权力。" })
      [localGovernmentType,localSupervisionType,localCourtType,localProcuratorateType]
  ] (namedProjections := [(.enacted1982,"historicSupervisionPowers"),(.amended2018,"supervisionPowers")])

@[legal_model] def supervisionMapping : LegalModel.EnumerationMapping supervisionPowers :=
  { entries := [("监督本级人民政府、监察委员会、人民法院和人民检察院的工作",
    [(.supervise,.supervised localGovernmentType),(.supervise,.supervised localSupervisionType),
     (.supervise,.supervised localCourtType),(.supervise,.supervised localProcuratorateType)])] }

@[legal_model] def supervisedOrgRef (value : Action × Target) : Option OrgRef :=
  match value.2 with
  | .supervised kind => some (.organizationType kind)
  | _ => none

@[legal_model, legal_organization_use] def supervisionRefs :
    OrganizationReferences supervisionMapping := ⟨supervisedOrgRef⟩

@[legal_model] def historicSupervisionMapping : LegalModel.EnumerationMapping historicSupervisionPowers :=
  { entries := [("监督本级人民政府、人民法院和人民检察院的工作",
    [(.supervise,.supervised localGovernmentType),(.supervise,.supervised localCourtType),
    (.supervise,.supervised localProcuratorateType)])] }

@[legal_model, legal_organization_use, legal_versioned_mapping supervisedOrganVersions] def historicSupervisionRefs :
    OrganizationReferences historicSupervisionMapping := ⟨supervisedOrgRef⟩

@[norm_projection] def supervisionHistoricalTexts : LegalModel.HistoricalQuotationProjection :=
  LegalModel.HistoricalQuotationProjection.ofModels supervisedOrganVersions.rules

@[norm_projection] def supervisionProjection : LegalModel.EnumerationProjection supervisionPowers :=
  { relation := .authority,
    actor := "县级以上的地方各级人民代表大会常务委员会", prerequisites := []
    decode := supervisionMapping.decode, auditModelOmissions := true }

/-! ## 两类撤销：本级政府决定命令与下一级人大决议 -/

@[legal_model] def governmentRevocation : LegalModel (List (Action × Target)) :=
  ⟨{ source := constitutionFamily.source .amended2018 104 "1"
       "撤销本级人民政府的不适当的决定和命令；"
     methods := [.literal]
     conclusion := "撤销本级政府不适当的决定或命令。"
     scopeNote := "须核本级关系、不适当及具体文书类别。" },
    [(.revoke,.governmentDecision),(.revoke,.governmentOrder)]⟩

@[legal_model] def governmentRevocationMapping : LegalModel.EnumerationMapping governmentRevocation :=
  { entries := [("撤销本级人民政府的不适当的决定和命令",[(.revoke,.governmentDecision),(.revoke,.governmentOrder)])] }

@[norm_projection] def governmentRevocationProjection : LegalModel.EnumerationProjection governmentRevocation :=
  { relation := .authority,
    actor := "县级以上的地方各级人民代表大会常务委员会", prerequisites := []
    decode := governmentRevocationMapping.decode, auditModelOmissions := true }

@[legal_model] def congressRevocation : LegalModel (List (Action × Target)) :=
  ⟨{ source := constitutionFamily.source .amended2018 104 "1"
       "撤销下一级人民代表大会的不适当的决议；"
     methods := [.literal]
     conclusion := "撤销下一级人大不适当的决议。"
     scopeNote := "必须是下一级人民代表大会及其决议，不与本级政府决定命令混同。" },
    [(.revoke,.lowerCongressResolution)]⟩

@[legal_model] def congressRevocationMapping : LegalModel.EnumerationMapping congressRevocation :=
  { entries := [("撤销下一级人民代表大会的不适当的决议",[(.revoke,.lowerCongressResolution)])] }

@[norm_projection] def congressRevocationProjection : LegalModel.EnumerationProjection congressRevocation :=
  { relation := .authority,
    actor := "县级以上的地方各级人民代表大会常务委员会", prerequisites := []
    decode := congressRevocationMapping.decode }

/-! ## 依法决定任免与闭会期间个别上级代表 -/

@[legal_model] def personnelPowers : LegalModel (List (Action × Target)) :=
  ⟨{ source := constitutionFamily.source .amended2018 104 "1"
       "依照法律规定的权限决定国家机关工作人员的任免；"
     methods := [.literal]
     conclusion := "依照法律规定权限决定国家机关工作人员任免。"
     scopeNote := "决定任免不等于对所有职务直接任免；具体法定权限须查证。" },
    [(.decide,.appointment),(.decide,.removal)]⟩

@[legal_model] def personnelMapping : LegalModel.EnumerationMapping personnelPowers :=
  { entries := [("依照法律规定的权限决定国家机关工作人员的任免",[(.decide,.appointment),(.decide,.removal)])] }

@[norm_projection] def personnelProjection : LegalModel.EnumerationProjection personnelPowers :=
  { relation := .authority,
    actor := "县级以上的地方各级人民代表大会常务委员会", prerequisites := ["依照法律规定的权限"]
    decode := personnelMapping.decode, auditModelOmissions := true }

@[legal_model] def upperDeputyPowers : LegalModel (List (Action × Target)) :=
  ⟨{ source := constitutionFamily.source .amended2018 104 "1"
       "在本级人民代表大会闭会期间，罢免和补选上一级人民代表大会的个别代表。"
     methods := [.literal]
     conclusion := "本级人大闭会期间，可以罢免和补选上一级人大的个别代表。"
     scopeNote := "闭会只限定此分句，不扩大到前五项；个别代表及上一级关系另核。" },
    [(.remove,.upperDeputy),(.electReplacement,.upperDeputy)]⟩

@[legal_model] def upperDeputyMapping : LegalModel.EnumerationMapping upperDeputyPowers :=
  { entries := [("在本级人民代表大会闭会期间，罢免和补选上一级人民代表大会的个别代表",[(.remove,.upperDeputy),(.electReplacement,.upperDeputy)])] }

@[norm_projection] def upperDeputyProjection : LegalModel.EnumerationProjection upperDeputyPowers :=
  { relation := .authority,
    actor := "县级以上的地方各级人民代表大会常务委员会"
    prerequisites := ["在本级人民代表大会闭会期间"],
    proceduralTiming := some "本级人民代表大会闭会期间",
    decode := upperDeputyMapping.decode,
    auditModelOmissions := true }

/-- 各项权力中的特有事实严格分开，调用端须提供具体法定机关身份、层级与事项证据。 -/
@[legal_model] def authorityAt (level : Option Level) (actor : OrgType) (power : Action × Target)
    (withinRegion majorMatter sameLevel lowerLevel upperLevel inappropriate legalAuthority
      recess individualDeputy : FactStatus) : FactStatus :=
  if actor != localStandingCommitteeType then .undetermined else
  let eligible := requiresStandingCommittee .congress level
  match power.2 with
  | .majorLocalMatter =>
      if majorMatterPowers.expected.contains power then FactStatus.all [eligible,withinRegion,majorMatter] else .undetermined
  | .supervised _ =>
      if supervisionPowers.expected.contains power then FactStatus.all [eligible,sameLevel] else .undetermined
  | .governmentDecision | .governmentOrder =>
      if governmentRevocation.expected.contains power then FactStatus.all [eligible,sameLevel,inappropriate] else .undetermined
  | .lowerCongressResolution =>
      if congressRevocation.expected.contains power then FactStatus.all [eligible,lowerLevel,inappropriate] else .undetermined
  | .appointment | .removal =>
      if personnelPowers.expected.contains power then FactStatus.and eligible legalAuthority else .undetermined
  | .upperDeputy =>
      if upperDeputyPowers.expected.contains power then FactStatus.all [eligible,recess,upperLevel,individualDeputy] else .undetermined

@[legal_model] def authorityAtBinding : LegalModel
    (Option Level → OrgType → Action × Target → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ majorMatterPowers.reading with supporting :=
    [⟨supervisionPowers.reading.source,.relatedProvision,"本级监督事项。 "⟩,
      ⟨governmentRevocation.reading.source,.relatedProvision,"本级政府文书。 "⟩,
      ⟨congressRevocation.reading.source,.relatedProvision,"下级人大决议。 "⟩,
      ⟨personnelPowers.reading.source,.relatedProvision,"法定任免权限。 "⟩,
      ⟨upperDeputyPowers.reading.source,.relatedProvision,"闭会期间个别代表。 "⟩] },authorityAt⟩

example : authorityAt (some .county) localStandingCommitteeType (.remove,.upperDeputy)
    .established .established .established .established .established .established .established
    .undetermined .established = .undetermined := by decide

end CnLaw.Semantics.Constitution.LocalOrgans.StandingCommitteePowers
