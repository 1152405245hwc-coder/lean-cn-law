import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.AutonomousPowers
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 自治条例和单行条例的制定、批准及备案（宪法第116条，1982—2018年）

制定主体是民族自治地方人民代表大会。批准机关因自治地方层级而不同；
自治州、自治县另向全国人大常委会备案，备案不等于批准，更不能替代批准。
自治区首长等其他机关不因具有自治权而自动获得本条的制定权限。
-/
namespace CnLaw.Semantics.Constitution.LocalOrgans.AutonomousLegislation

open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.LocalOrgans
open CnLaw.Semantics.Shared.ActionVocabulary

@[legal_model, legal_non_action] inductive Ordinance where
  | autonomousOrdinance | separateOrdinance deriving DecidableEq, Repr

@[legal_versioned_model] def ordinanceVersions :=
  LegalModel.Versioned.fromEditions constitutionFamily (fun (_ : _root_.Unit) =>
    ([Ordinance.autonomousOrdinance,.separateOrdinance] : List Ordinance)) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018] 116 "1"
      "民族自治地方的人民代表大会有权依照当地民族的政治、经济和文化的特点，制定自治条例和单行条例。自治区的自治条例和单行条例，报全国人民代表大会常务委员会批准后生效。自治州、自治县的自治条例和单行条例，报省或者自治区的人民代表大会常务委员会批准后生效，并报全国人民代表大会常务委员会备案。"
      (fun source => { source := source, methods := [.literal,.systematic]
                       conclusion := "民族自治地方人大可制定自治条例及单行条例，依不同层级履行批准、备案程序。"
                       scopeNote := "依据当地民族特点；批准后生效与备案分别记录，不将备案当作生效条件。"
                       externalFacts := ["当地民族的政治、经济和文化特点","具体制定机关及批准机关身份","有效批准决定与备案事实"] }) ()
  ] (namedProjections := [(.amended2018,"ordinanceBinding")])

@[legal_model, legal_versioned_mapping ordinanceVersions] def ordinanceMapping : LegalModel.EnumerationMapping ordinanceBinding :=
  { entries := [("民族自治地方的人民代表大会有权依照当地民族的政治、经济和文化的特点，制定自治条例",[.autonomousOrdinance]),("和单行条例",[.separateOrdinance])] }

@[norm_projection] def ordinanceProjection : LegalModel.EnumerationProjection ordinanceBinding :=
  { relation := .authority, paragraphRelations := [.authority,.procedure,.procedure]
    actor := "民族自治地方的人民代表大会"
    prerequisites := ["依照当地民族的政治、经济和文化的特点"]
    decode := fun text => do
      let tail ← text.dropPrefix? "制定"
      LegalModel.decodeCoveredClauses "和" (fun term => ordinanceMapping.decode
        (if term == "自治条例" then "民族自治地方的人民代表大会有权依照当地民族的政治、经济和文化的特点，制定" ++ term else "和" ++ term)) tail.toString
    variants := [(fun t => t.replace "制定自治条例和单行条例" "制定单行条例",some false)]
    auditModelOmissions := true }

/-- 本条的制定权限定在自治地方人大；当地特点与具体制定机关仍须核实。 -/
@[legal_model] def legislativeAuthority (area : Unit) (actor : OrgType)
    (ordinance : Ordinance) (actorVerified localCharacteristics : FactStatus) : FactStatus :=
  if ethnicAutonomousAreas.contains area && actor == localCongressType &&
      ordinanceBinding.expected.contains ordinance then FactStatus.and actorVerified localCharacteristics
  else .undetermined

@[legal_model] def legislativeAuthorityBinding :
    LegalModel (Unit → OrgType → Ordinance → FactStatus → FactStatus → FactStatus) :=
  ⟨ordinanceBinding.reading,legislativeAuthority⟩

/-- 自治区条例须全国人大常委会批准；自治州、自治县须省或者自治区人大常委会
批准，且另向全国人大常委会备案。后者的具体有效批准机关须由真实所属地域判断。 -/
@[legal_model] def regionalProcedure : LegalModel (List (OrgRef × Action)) :=
  ⟨ordinanceBinding.reading,[(.organization npcscOrgId,.approve)]⟩

@[legal_model] def regionalProcedureMapping : LegalModel.EnumerationMapping regionalProcedure :=
  { entries := [("自治区的自治条例和单行条例，报全国人民代表大会常务委员会批准后生效",[(.organization npcscOrgId,.approve)])] }

@[norm_projection] def regionalProcedureProjection : LegalModel.EnumerationProjection regionalProcedure :=
  { relation := .procedure, paragraphRelations := [.authority,.procedure,.procedure]
    actor := "自治区的自治条例和单行条例", prerequisites := []
    decode := fun text =>
      if text == "报全国人民代表大会常务委员会备案" then
        some [(.organization npcscOrgId,.file)]
      else regionalProcedureMapping.decode ("自治区的自治条例和单行条例，" ++ text)
    wrongStatements := ["报全国人民代表大会常务委员会备案"] }

@[legal_model] def lowerProcedure : LegalModel (List (OrgRef × Action)) :=
  ⟨ordinanceBinding.reading,[(.organizationType localStandingCommitteeType,.approve),
    (.organization npcscOrgId,.file)]⟩

@[legal_model] def lowerProcedureMapping : LegalModel.EnumerationMapping lowerProcedure :=
  { entries := [("自治州、自治县的自治条例和单行条例，报省或者自治区的人民代表大会常务委员会批准后生效",[(.organizationType localStandingCommitteeType,.approve)]),
    ("并报全国人民代表大会常务委员会备案",[(.organization npcscOrgId,.file)])]
    termsPresent := by simp
    distinctTerms := by simp }

@[norm_projection] def lowerProcedureProjection : LegalModel.EnumerationProjection lowerProcedure :=
  { relation := .procedure, paragraphRelations := [.authority,.procedure,.procedure]
    actor := "自治州、自治县的自治条例和单行条例", prerequisites := []
    decode := fun text => LegalModel.decodeCoveredClauses "，" (fun term =>
      lowerProcedureMapping.decode (if term.startsWith "报省" then "自治州、自治县的自治条例和单行条例，" ++ term else term)) text
    variants := [(fun t => t.replace "，并报全国人民代表大会常务委员会备案" "",some false)]
    auditModelOmissions := true }

/-- 生效条件只评价本条规定的批准，不将备案混为生效条件。下级条例须另核
批准主体所属省或自治区以及其身份；不凭机关类别相同推定。 -/
@[legal_model] def approvalEffect (area : Unit) (approvingActor : OrgRef)
    (sameParentProvinceOrRegion validApproval : FactStatus) : FactStatus :=
  if approvingActor == .unidentified then .undetermined else
  match area with
  | .autonomousRegion =>
      if approvingActor == .organization npcscOrgId then validApproval else .negated
  | .autonomousPrefecture | .autonomousCounty =>
      if approvingActor == .organizationType localStandingCommitteeType then
        FactStatus.and sameParentProvinceOrRegion validApproval else .negated
  | _ => .undetermined

@[legal_model] def approvalEffectBinding :
    LegalModel (Unit → OrgRef → FactStatus → FactStatus → FactStatus) :=
  ⟨ordinanceBinding.reading,approvalEffect⟩

example :
    approvalEffect .autonomousCounty (.organization npcscOrgId) .established .established = .negated ∧
    approvalEffect .autonomousCounty (.organizationType localStandingCommitteeType) .undetermined .established = .undetermined ∧
    approvalEffect .autonomousCounty .unidentified .established .established = .undetermined := by decide

/-- 两种批准路线独立保留事实依赖：自治区由全国人大常委会批准，
自治州县还须核对本省或自治区的对应关系。穷尽三态事实，
不因合法机关名称出现就认定批准已成立。 -/
example (sameParent approved : FactStatus) :
    approvalEffect .autonomousCounty (.organizationType localStandingCommitteeType) sameParent approved =
      sameParent.and approved := by
  cases sameParent <;> cases approved <;> decide

example (sameParent approved : FactStatus) :
    approvalEffect .autonomousRegion (.organization npcscOrgId) sameParent approved = approved := by
  cases sameParent <;> cases approved <;> decide

/-! ## 独立历史正文见证：仅核引文，不声称旧版 Norm 已抽取。 -/

@[norm_projection] def ordinanceVersionsHistoricalTexts : LegalModel.HistoricalQuotationProjection :=
  LegalModel.HistoricalQuotationProjection.ofModels ordinanceVersions.rules

end CnLaw.Semantics.Constitution.LocalOrgans.AutonomousLegislation
