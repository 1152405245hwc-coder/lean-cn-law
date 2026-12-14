import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.StandingCommitteeTerm
import CnLaw.Semantics.Shared.NumericBounds
import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Personnel

/-!
# 人民法院及检察院首长届期、连任限制与组织法保留
2018年第129、135条，1982—2004年旧第124、130条，以及现行第124条第七款。

最高人民法院院长与最高人民检察院检察长均为每届任期同全国人大、
连续任职不超过两届；本条未规定所有地方法院院长、检察长也受同一上限。
组织或职权由法律规定只标示需要法定依据，不直接授予某个具体职权。
-/
namespace CnLaw.Semantics.Constitution.JudiciaryTenure

open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.ComparisonConditions

/-- 同届期与不超过两届是相互独立的条件；具体届数及全国人大届期由证据提供。 -/
@[legal_model] def tenureWithin (bound : Bound) (officeTerm congressTerm consecutiveTerms : Nat) : Bool :=
  StandingCommitteeTerm.sameTerm officeTerm congressTerm && decide (bound.holds consecutiveTerms)

@[legal_versioned_model] def courtTermHistorical :=
  LegalModel.Versioned.fromEditions constitutionFamily (fun (_ : _root_.Unit) =>
    (⟨.le,2,.count,⟨"最高人民法院院长","连续任职届数"⟩⟩ : Bound)) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004] 124 "2"
      "最高人民法院院长每届任期同全国人民代表大会每届任期相同，连续任职不得超过两届。"
      (fun source => { source := source, methods := [.literal,.historical]
                       conclusion := "最高法院院长连任上限为两届；每届任期同全国人大。"
                       scopeNote := "仅本条明文及该职位，不能推定副职或地方机关同样限制。" }) ()
  ]

@[legal_model] def courtTerm : LegalModel Bound :=
  ⟨{ source := constitutionFamily.source .amended2018 129 "2"
        "最高人民法院院长每届任期同全国人民代表大会每届任期相同，连续任职不得超过两届。"
     methods := [.literal,.historical]
     conclusion := "最高法院院长连任上限为两届；每届任期同全国人大。"
     scopeNote := "旧条正文同文，新条号的全仓沿革登记尚待补；只核该职位。"
     supporting := [⟨constitutionFamily.source .amended2004 124 "2"
        "最高人民法院院长每届任期同全国人民代表大会每届任期相同，连续任职不得超过两届。",
        .historicalText,"旧版同文。 "⟩] },
    courtTermHistorical.expectedAt (CnLaw.Edition.select .enacted1982)⟩

@[legal_model] def courtTenureBinding : LegalModel (Nat → Nat → Nat → Bool) :=
  ⟨courtTerm.reading,tenureWithin courtTerm.expected⟩

@[norm_projection] def courtTenureHistoricalTexts : LegalModel.HistoricalQuotationProjection :=
  LegalModel.HistoricalQuotationProjection.ofModels (courtTermHistorical.rules ++ [courtTerm])

@[legal_versioned_model] def procuratorTermHistorical :=
  LegalModel.Versioned.fromEditions constitutionFamily (fun (_ : _root_.Unit) =>
    (⟨.le,2,.count,⟨"最高人民检察院检察长","连续任职届数"⟩⟩ : Bound)) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004] 130 "2"
      "最高人民检察院检察长每届任期同全国人民代表大会每届任期相同，连续任职不得超过两届。"
      (fun source => { source := source, methods := [.literal,.historical]
                       conclusion := "最高检察院检察长连任上限为两届；每届任期同全国人大。"
                       scopeNote := "不推定副职或地方检察长同样限制。" }) ()
  ]

@[legal_model] def procuratorTerm : LegalModel Bound :=
  ⟨{ source := constitutionFamily.source .amended2018 135 "2"
        "最高人民检察院检察长每届任期同全国人民代表大会每届任期相同，连续任职不得超过两届。"
     methods := [.literal,.historical]
     conclusion := "最高检察院检察长连任上限为两届；每届任期同全国人大。"
     scopeNote := "旧条同文；不从条号移位本身推定个案任职效力。"
     supporting := [⟨constitutionFamily.source .amended2004 130 "2"
        "最高人民检察院检察长每届任期同全国人民代表大会每届任期相同，连续任职不得超过两届。",
        .historicalText,"旧版同文。 "⟩] },
    procuratorTermHistorical.expectedAt (CnLaw.Edition.select .enacted1982)⟩

@[legal_model] def procuratorTenureBinding : LegalModel (Nat → Nat → Nat → Bool) :=
  ⟨procuratorTerm.reading,tenureWithin procuratorTerm.expected⟩

@[norm_projection] def procuratorTenureHistoricalTexts : LegalModel.HistoricalQuotationProjection :=
  LegalModel.HistoricalQuotationProjection.ofModels (procuratorTermHistorical.rules ++ [procuratorTerm])

-- 当前真实抽取分别把届期、连任限制写入 when/amt 及不同记录；
-- 下方专门核验数量和期间；模型证明不能代替实际 Norm 对照。
example : courtTenureBinding.expected 5 5 2 = true ∧
    courtTenureBinding.expected 5 5 3 = false ∧
    procuratorTenureBinding.expected 4 5 2 = false := by decide

/-! ## 法律保留：第124条第七款、第129及135条第三款 -/

@[legal_model, legal_non_action] inductive ReservedMatter where
  | organization | competence deriving DecidableEq, Repr

@[legal_model] def supervisionReserved : LegalModel (List ReservedMatter) :=
  ⟨{ source := constitutionFamily.source .amended2018 124 "7" "监察委员会的组织和职权由法律规定。"
     methods := [.literal]
     conclusion := "监察委员会组织和职权均由法律规定。"
     scopeNote := "没有具体法定授权证据不自行推出权限。" },[.organization,.competence]⟩

@[legal_model] def supervisionReservedMapping : LegalModel.EnumerationMapping supervisionReserved :=
  { entries := [("组织",[.organization]),("职权",[.competence])] }

@[norm_projection] def supervisionReservedProjection : LegalModel.EnumerationProjection supervisionReserved :=
  { relation := .other, actor := "监察委员会", prerequisites := []
    decode := fun text => do
      let terms ← text.dropSuffix? "由法律规定"
      LegalModel.decodeCoveredClauses "和" supervisionReservedMapping.decode terms.toString,
    auditModelOmissions := true }

@[legal_model] def courtReserved : LegalModel (List ReservedMatter) :=
  ⟨{ source := constitutionFamily.source .amended2018 129 "3" "人民法院的组织由法律规定。"
     methods := [.literal]
     conclusion := "法院组织须由法律规定。"
     scopeNote := "本款本身没有列出法院所有具体权限。" },[.organization]⟩

@[legal_model] def courtReservedMapping : LegalModel.EnumerationMapping courtReserved :=
  { entries := [("组织",[.organization])] }

@[norm_projection] def courtReservedProjection : LegalModel.EnumerationProjection courtReserved :=
  { relation := .other, actor := "人民法院", prerequisites := []
    decode := fun text => do
      let terms ← text.dropSuffix? "由法律规定"
      courtReservedMapping.decode terms.toString }

@[legal_model] def procuratorReserved : LegalModel (List ReservedMatter) :=
  ⟨{ source := constitutionFamily.source .amended2018 135 "3" "人民检察院的组织由法律规定。"
     methods := [.literal]
     conclusion := "检察院组织须由法律规定。"
     scopeNote := "本款不能推定任何具体检察权。" },[.organization]⟩

@[legal_model] def procuratorReservedMapping : LegalModel.EnumerationMapping procuratorReserved :=
  { entries := [("组织",[.organization])] }

@[norm_projection] def procuratorReservedProjection : LegalModel.EnumerationProjection procuratorReserved :=
  { relation := .other, actor := "人民检察院", prerequisites := []
    decode := fun text => do
      let terms ← text.dropSuffix? "由法律规定"
      procuratorReservedMapping.decode terms.toString }

/-! ## 现行条款的设立范围与实际数值核验
共同数值规则由前述 Bound 及 tenureWithin 给出。类型化设立范围区分国家级、
地方及军事等专门机关；开放类别不自动生成未列具名机关。 -/
open CnLaw.Semantics.Shared.ActionVocabulary (Action)

@[legal_model, legal_non_action] inductive TenureRule where
  | equalCongressTerm (office : Personnel.Office)
  | consecutiveLimit (office : Personnel.Office) (comparison : Comparison) (number : Nat) (unit : CnLaw.Semantics.ComparisonConditions.Unit)
  deriving DecidableEq

@[legal_model] def courtEstablishedOrgans : LegalModel (List OrgRef) :=
  ⟨{ source := constitutionFamily.source .amended2018 129 "1" "中华人民共和国设立最高人民法院、地方各级人民法院和军事法院等专门人民法院。"
     methods := [.literal]
     conclusion := "国家级、地方及军事等专门机关分别为明列或开放类别。"
     scopeNote := "军事机关是专门机关示例；等所容纳的其他具体机关须依法另核。" },
   [.organization supremeCourtOrgId,.organizationType localCourtType,.organizationType militaryCourtType,.organizationType specialCourtType]⟩

@[legal_model] def courtEstablishedOrgansMapping : LegalModel.EnumerationMapping courtEstablishedOrgans :=
  { entries := [("最高人民法院",[.organization supremeCourtOrgId]),("地方各级人民法院和军事法院等专门人民法院",
    [.organizationType localCourtType,.organizationType militaryCourtType,.organizationType specialCourtType])] }

@[norm_projection] def courtEstablishedOrgansProjection : LegalModel.EnumerationProjection courtEstablishedOrgans :=
  { relation := .authority, actor := "中华人民共和国", prerequisites := []
    decode := fun text => do
      let rest ← text.dropPrefix? "设立"
      LegalModel.decodeCoveredClauses "、" courtEstablishedOrgansMapping.decode rest.toString,
    auditModelOmissions := true }

@[legal_model] def courtEstablishmentAction : LegalModel (List Action) :=
  ⟨courtEstablishedOrgans.reading,[.establish]⟩

@[legal_model] def courtEstablishmentActionMapping : LegalModel.EnumerationMapping courtEstablishmentAction :=
  { entries := [("中华人民共和国设立",[.establish])] }

@[norm_projection] def courtEstablishmentActionProjection : LegalModel.EnumerationProjection courtEstablishmentAction :=
  { relation := .authority, focus := .subject "设立最高人民法院、地方各级人民法院和军事法院等专门人民法院"
    prerequisites := [], decode := fun text => courtEstablishmentActionMapping.decode (text ++ "设立") }

@[legal_model] def courtTenureRules : LegalModel (List TenureRule) :=
  ⟨courtTerm.reading,[.equalCongressTerm .courtPresident,.consecutiveLimit .courtPresident courtTerm.expected.op courtTerm.expected.value courtTerm.expected.unit]⟩

@[legal_model] def courtTenureRulesMapping : LegalModel.EnumerationMapping courtTenureRules :=
  { entries := [("最高人民法院院长每届任期同全国人民代表大会每届任期相同",[.equalCongressTerm .courtPresident]),
    ("连续任职不得超过两届",[.consecutiveLimit .courtPresident .le 2 .count])] }

@[norm_projection] def courtTenureRulesProjection : LegalModel.EnumerationProjection courtTenureRules :=
  { relation := .procedure, actor := "最高人民法院院长",
    prerequisites := [], proceduralTiming := some "每届任期同全国人民代表大会每届任期相同",
    quantityConstraint := some "连续任职不得超过两届", decode := fun text =>
      LegalModel.decodeCoveredClauses "，" courtTenureRulesMapping.decode ("最高人民法院院长" ++ text),
    auditModelOmissions := true }

@[legal_model] def procuratorEstablishedOrgans : LegalModel (List OrgRef) :=
  ⟨{ source := constitutionFamily.source .amended2018 135 "1" "中华人民共和国设立最高人民检察院、地方各级人民检察院和军事检察院等专门人民检察院。"
     methods := [.literal]
     conclusion := "国家级、地方及军事等专门机关分别为明列或开放类别。"
     scopeNote := "军事机关是专门机关示例；等所容纳的其他具体机关须依法另核。" },
   [.organization supremeProcuratorateOrgId,.organizationType localProcuratorateType,.organizationType militaryProcuratorateType,.organizationType specialProcuratorateType]⟩

@[legal_model] def procuratorEstablishedOrgansMapping : LegalModel.EnumerationMapping procuratorEstablishedOrgans :=
  { entries := [("最高人民检察院",[.organization supremeProcuratorateOrgId]),("地方各级人民检察院和军事检察院等专门人民检察院",
    [.organizationType localProcuratorateType,.organizationType militaryProcuratorateType,.organizationType specialProcuratorateType])] }

@[norm_projection] def procuratorEstablishedOrgansProjection : LegalModel.EnumerationProjection procuratorEstablishedOrgans :=
  { relation := .authority, actor := "中华人民共和国", prerequisites := []
    decode := fun text => do
      let rest ← text.dropPrefix? "设立"
      LegalModel.decodeCoveredClauses "、" procuratorEstablishedOrgansMapping.decode rest.toString,
    auditModelOmissions := true }

@[legal_model] def procuratorEstablishmentAction : LegalModel (List Action) :=
  ⟨procuratorEstablishedOrgans.reading,[.establish]⟩

@[legal_model] def procuratorEstablishmentActionMapping : LegalModel.EnumerationMapping procuratorEstablishmentAction :=
  { entries := [("中华人民共和国设立",[.establish])] }

@[norm_projection] def procuratorEstablishmentActionProjection : LegalModel.EnumerationProjection procuratorEstablishmentAction :=
  { relation := .authority, focus := .subject "设立最高人民检察院、地方各级人民检察院和军事检察院等专门人民检察院"
    prerequisites := [], decode := fun text => procuratorEstablishmentActionMapping.decode (text ++ "设立") }

@[legal_model] def procuratorTermEquality : LegalModel (List TenureRule) :=
  ⟨{ procuratorTerm.reading with
      source := constitutionFamily.source .amended2018 135 "2"
        "最高人民检察院检察长每届任期同全国人民代表大会每届任期相同"
      supporting := [] },
    [.equalCongressTerm .procuratorGeneral]⟩

@[legal_model] def procuratorTermEqualityMapping : LegalModel.EnumerationMapping procuratorTermEquality :=
  { entries := [("最高人民检察院检察长每届任期同全国人民代表大会每届任期相同",[.equalCongressTerm .procuratorGeneral])] }

@[norm_projection] def procuratorTermEqualityProjection : LegalModel.EnumerationProjection procuratorTermEquality :=
  { relation := .other, actor := "最高人民检察院检察长"
    prerequisites := [], proceduralTiming := some "每届任期", quantityConstraint := some "同全国人民代表大会每届任期相同"
    decode := fun text => procuratorTermEqualityMapping.decode ("最高人民检察院检察长" ++ text) }

@[legal_model] def procuratorConsecutiveLimit : LegalModel (List TenureRule) :=
  ⟨{ procuratorTerm.reading with
      source := constitutionFamily.source .amended2018 135 "2" "连续任职不得超过两届。"
      supporting := [⟨procuratorTermEquality.reading.source,.relatedProvision,"同款所涉职务。 "⟩] },
    [.consecutiveLimit .procuratorGeneral procuratorTerm.expected.op procuratorTerm.expected.value procuratorTerm.expected.unit]⟩

@[legal_model] def procuratorConsecutiveLimitMapping : LegalModel.EnumerationMapping procuratorConsecutiveLimit :=
  { entries := [("连续任职不得超过两届",[.consecutiveLimit .procuratorGeneral .le 2 .count])] }

@[norm_projection] def procuratorConsecutiveLimitProjection : LegalModel.EnumerationProjection procuratorConsecutiveLimit :=
  { relation := .prohibition, actor := "最高人民检察院检察长"
    prerequisites := [], proceduralTiming := some "连续任职", quantityConstraint := some "不得超过两届"
    decode := procuratorConsecutiveLimitMapping.decode }

@[legal_model] def courtReservationActor : LegalModel (List OrgType) :=
  ⟨courtReserved.reading,[peopleCourtType]⟩

@[legal_model] def courtReservationActorMapping : LegalModel.EnumerationMapping courtReservationActor :=
  { entries := [("人民法院的",[peopleCourtType])] }

@[norm_projection] def courtReservationActorProjection : LegalModel.EnumerationProjection courtReservationActor :=
  { relation := .other, focus := .subject "组织由法律规定"
    prerequisites := [], decode := fun text => courtReservationActorMapping.decode (text ++ "的") }

@[legal_model] def courtReservationRuleMapping : LegalModel.EnumerationMapping courtReserved :=
  { entries := [("组织由法律规定",[.organization])] }

@[norm_projection] def courtReservationRuleProjection : LegalModel.EnumerationProjection courtReserved :=
  { relation := .other, actor := "人民法院"
    prerequisites := [], decode := courtReservationRuleMapping.decode }

@[legal_model] def procuratorReservationActor : LegalModel (List OrgType) :=
  ⟨procuratorReserved.reading,[peopleProcuratorateType]⟩

@[legal_model] def procuratorReservationActorMapping : LegalModel.EnumerationMapping procuratorReservationActor :=
  { entries := [("人民检察院的",[peopleProcuratorateType])] }

@[norm_projection] def procuratorReservationActorProjection : LegalModel.EnumerationProjection procuratorReservationActor :=
  { relation := .other, focus := .subject "组织由法律规定"
    prerequisites := [], decode := fun text => procuratorReservationActorMapping.decode (text ++ "的") }

@[legal_model] def procuratorReservationRuleMapping : LegalModel.EnumerationMapping procuratorReserved :=
  { entries := [("组织由法律规定",[.organization])] }

@[norm_projection] def procuratorReservationRuleProjection : LegalModel.EnumerationProjection procuratorReserved :=
  { relation := .other, actor := "人民检察院"
    prerequisites := [], decode := procuratorReservationRuleMapping.decode }

@[legal_model] def supervisionReservationActor : LegalModel (List OrgType) :=
  ⟨supervisionReserved.reading,[supervisionType]⟩

@[legal_model] def supervisionReservationActorMapping : LegalModel.EnumerationMapping supervisionReservationActor :=
  { entries := [("监察委员会的",[supervisionType])] }

@[norm_projection] def supervisionReservationActorProjection : LegalModel.EnumerationProjection supervisionReservationActor :=
  { relation := .other, focus := .subject "组织和职权由法律规定"
    prerequisites := [], decode := fun text => supervisionReservationActorMapping.decode (text ++ "的") }

@[legal_model] def supervisionReservationRuleMapping : LegalModel.EnumerationMapping supervisionReserved :=
  { entries := [("组织和职权由法律规定",[.organization,.competence])] }

@[norm_projection] def supervisionReservationRuleProjection : LegalModel.EnumerationProjection supervisionReserved :=
  { relation := .other, actor := "监察委员会"
    prerequisites := [], decode := supervisionReservationRuleMapping.decode }

end CnLaw.Semantics.Constitution.JudiciaryTenure
