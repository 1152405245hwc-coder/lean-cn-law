import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.AutonomousRepresentation

/-!
# 民族自治地方自治机关的职权依据（第115条，1982—2018年）
本条连接地方国家机关原有职权、依其他法律授予的自治权及地方执行国家规范。
三项并非互相替代。仅认定自治机关身份，不足以证明具体事项已经取得自治权。
-/
namespace CnLaw.Semantics.Constitution.LocalOrgans.AutonomousPowers

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.LocalOrgans

/-- 本条三类职权依据或职责范围。执行法律政策不等于获得制定或变更该法律的权限。 -/
@[legal_model, legal_non_action] inductive Function where
  | ordinaryLocalPowers | statutoryAutonomy | localImplementation
  deriving DecidableEq, Repr

@[legal_versioned_model] def functionsVersions :=
  LegalModel.Versioned.fromEditions constitutionFamily (fun (_ : _root_.Unit) =>
    ([Function.ordinaryLocalPowers,.statutoryAutonomy,.localImplementation] : List Function)) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018] 115 "1"
      "自治区、自治州、自治县的自治机关行使宪法第三章第五节规定的地方国家机关的职权，同时依照宪法、民族区域自治法和其他法律规定的权限行使自治权，根据本地方实际情况贯彻执行国家的法律、政策。"
      (fun source => { source := source, methods := [.literal,.systematic]
                       conclusion := "自治机关行使地方国家机关职权和依法取得的自治权，并据实际情况执行国家法律政策。"
                       scopeNote := "不根据自治机关身份推导任意事项的自治权限；另按事项及适用法核对。"
                       externalFacts := ["具体自治机关及所在自治区域","所主张事项的法定权限","执行规范与本地实际情况"] }) ()
  ] (namedProjections := [(.amended2018,"functionsBinding")])

@[legal_model, legal_versioned_mapping functionsVersions] def functionsMapping : LegalModel.EnumerationMapping functionsBinding :=
  { entries := [("行使宪法第三章第五节规定的地方国家机关的职权",[.ordinaryLocalPowers]),
    ("同时依照宪法、民族区域自治法和其他法律规定的权限行使自治权",[.statutoryAutonomy]),
    ("根据本地方实际情况贯彻执行国家的法律、政策",[.localImplementation])] }

/-- 三分句的实际抽取结构与模型中的三类事项比较；内部列举不使用逗号分隔。 -/
@[norm_projection] def functionsProjection : LegalModel.EnumerationProjection functionsBinding :=
  { relation := .authority
    actor := "自治区、自治州、自治县的自治机关"
    prerequisites := ["依照宪法、民族区域自治法和其他法律规定的权限"]
    decode := LegalModel.decodeCoveredClauses "，" functionsMapping.decode
    variants := [(fun s => s.replace "，根据本地方实际情况贯彻执行国家的法律、政策" "",some false)]
    auditModelOmissions := true }

/-- 第112条已定义各自治地方人大与政府的共同角色；
这里以实际地域和机关类别的组合核对第115条的主体名单。 -/
@[legal_model] def functionActors : LegalModel (List (Unit × OrgType)) :=
  ⟨functionsBinding.reading,ethnicAutonomousAreas.flatMap (fun unit =>
    (autonomousOrganTypes unit).map (fun kind => (unit,kind)))⟩

@[legal_model] def functionActorsMapping : LegalModel.EnumerationMapping functionActors :=
  { entries := [("自治区、自治州、自治县的自治机关",
    [(.autonomousRegion,localCongressType),(.autonomousRegion,localGovernmentType),
     (.autonomousPrefecture,localCongressType),(.autonomousPrefecture,localGovernmentType),
     (.autonomousCounty,localCongressType),(.autonomousCounty,localGovernmentType)])] }

@[legal_model, legal_organization_use] def functionActorsRefs :
    OrganizationReferences functionActorsMapping := ⟨fun pair => some (.organizationType pair.2)⟩

@[norm_projection] def functionActorsProjection : LegalModel.EnumerationProjection functionActors :=
  { relation := .authority
    focus := .subject "行使宪法第三章第五节规定的地方国家机关的职权，同时依照宪法、民族区域自治法和其他法律规定的权限行使自治权，根据本地方实际情况贯彻执行国家的法律、政策"
    prerequisites := ["依照宪法、民族区域自治法和其他法律规定的权限"],
    decode := functionActorsMapping.decode,auditModelOmissions := true }

/-- 三项分别需要相应授权或事实。第三项的 established 仅表示执行事项
在本条核对范围获得支持，不是任意行为的许可。不能因普通地方权限已获
确认就跳过自治权的专门依据。 -/
@[legal_model] def functionBasis (area : Unit) (actor : OrgType) (function : Function)
    (ordinaryAuthority autonomyAuthority localImplementation : FactStatus) : FactStatus :=
  if (autonomousOrganTypes area).contains actor then
    match function with
    | .ordinaryLocalPowers => ordinaryAuthority
    | .statutoryAutonomy => autonomyAuthority
    | .localImplementation => localImplementation
  else .undetermined

@[legal_model] def functionBasisBinding :
    LegalModel (Unit → OrgType → Function → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨functionsBinding.reading,functionBasis⟩

example :
    functionBasis .autonomousCounty localGovernmentType .ordinaryLocalPowers .established .undetermined .undetermined = .established ∧
    functionBasis .autonomousCounty localGovernmentType .statutoryAutonomy .established .undetermined .undetermined = .undetermined ∧
    functionBasis .ethnicTownship localGovernmentType .statutoryAutonomy .established .established .established = .undetermined := by decide

/-! ## 独立历史正文见证：仅核引文，不声称旧版 Norm 已抽取。 -/

@[norm_projection] def functionsVersionsHistoricalTexts : LegalModel.HistoricalQuotationProjection :=
  LegalModel.HistoricalQuotationProjection.ofModels functionsVersions.rules

end CnLaw.Semantics.Constitution.LocalOrgans.AutonomousPowers
