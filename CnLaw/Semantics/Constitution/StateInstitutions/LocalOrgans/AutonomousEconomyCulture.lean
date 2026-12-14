import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.AutonomousPowers
import CnLaw.Semantics.Shared.PublicAffairs
import CnLaw.Semantics.Shared.ActionManners

/-!
# 民族自治机关的财政、经济及文化事业（宪法第117—119条）

区分自治机关的管理权限与国家照顾自治地方利益的义务；财政收入归属、
国家计划、本地方事项及实际自治机关身份分别查证。文化遗产和文化发展的
职责与教育、科学、文化、卫生、体育事业的管理是不同事项。
-/
namespace CnLaw.Semantics.Constitution.LocalOrgans.AutonomousEconomyCulture

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.LocalOrgans

@[legal_model, legal_non_action] inductive Function where
  | fiscalManagement | localRevenueUse | localEconomicConstruction | considerLocalInterest
  | education | science | culture | health | sports | culturalHeritage | culturalDevelopment
  deriving DecidableEq, Repr

/-! ## 第117条第1款：财政管理自治权不等于确认具体收入归属。 -/

@[legal_versioned_model] def fiscalVersions :=
  LegalModel.Versioned.fromEditions constitutionFamily (fun (_ : _root_.Unit) =>
    ([.fiscalManagement] : List Function)) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018] 117 "1"
      "民族自治地方的自治机关有管理地方财政的自治权。凡是依照国家财政体制属于民族自治地方的财政收入，都应当由民族自治地方的自治机关自主地安排使用。"
      (fun source => { source := source, methods := [.literal,.systematic]
                       conclusion := "财政管理自治权不等于确认具体收入归属。"
                       scopeNote := "具体机关、事项归属与法定条件须核实，不由类型自动推出权限。" }) ()
  ] (namedProjections := [(.amended2018,"fiscalBinding")])

@[legal_model, legal_versioned_mapping fiscalVersions] def fiscalMapping : LegalModel.EnumerationMapping fiscalBinding :=
  { entries := [("民族自治地方的自治机关有管理地方财政的自治权",[.fiscalManagement])] }

@[norm_projection] def fiscalHistoricalTexts : LegalModel.HistoricalQuotationProjection :=
  LegalModel.HistoricalQuotationProjection.ofModels fiscalVersions.rules

/-! ## 第117条第1款：依国家财政体制归属本地的财政收入应由自治机关自主安排使用。 -/

@[legal_versioned_model] def revenueVersions :=
  LegalModel.Versioned.fromEditions constitutionFamily (fun (_ : _root_.Unit) =>
    ([.localRevenueUse] : List Function)) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018] 117 "1"
      "民族自治地方的自治机关有管理地方财政的自治权。凡是依照国家财政体制属于民族自治地方的财政收入，都应当由民族自治地方的自治机关自主地安排使用。"
      (fun source => { source := source, methods := [.literal,.systematic]
                       conclusion := "依国家财政体制归属本地的财政收入应由自治机关自主安排使用。"
                       scopeNote := "具体机关、事项归属与法定条件须核实，不由类型自动推出权限。" }) ()
  ] (namedProjections := [(.amended2018,"revenueBinding")])

@[legal_model, legal_versioned_mapping revenueVersions] def revenueMapping : LegalModel.EnumerationMapping revenueBinding :=
  { entries := [("凡是依照国家财政体制属于民族自治地方的财政收入，都应当由民族自治地方的自治机关自主地安排使用",[.localRevenueUse])]
    termsPresent := by simp }

@[norm_projection] def revenueHistoricalTexts : LegalModel.HistoricalQuotationProjection :=
  LegalModel.HistoricalQuotationProjection.ofModels revenueVersions.rules

/-! ## 第118条第1款：国家计划指导下的地方性经济建设事业。 -/

@[legal_versioned_model] def economyVersions :=
  LegalModel.Versioned.fromEditions constitutionFamily (fun (_ : _root_.Unit) =>
    ([.localEconomicConstruction] : List Function)) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018] 118 "1"
      "民族自治地方的自治机关在国家计划的指导下，自主地安排和管理地方性的经济建设事业。"
      (fun source => { source := source, methods := [.literal,.systematic]
                       conclusion := "国家计划指导下的地方性经济建设事业。"
                       scopeNote := "具体机关、事项归属与法定条件须核实，不由类型自动推出权限。" }) ()
  ] (namedProjections := [(.amended2018,"economyBinding")])

@[legal_model, legal_versioned_mapping economyVersions] def economyMapping : LegalModel.EnumerationMapping economyBinding :=
  { entries := [("民族自治地方的自治机关在国家计划的指导下，自主地安排和管理地方性的经济建设事业",[.localEconomicConstruction])] }

@[norm_projection] def economyHistoricalTexts : LegalModel.HistoricalQuotationProjection :=
  LegalModel.HistoricalQuotationProjection.ofModels economyVersions.rules

/-! ## 第118条第2款：国家开发资源或建设企业时的利益照顾义务。 -/

@[legal_versioned_model] def interestVersions :=
  LegalModel.Versioned.fromEditions constitutionFamily (fun (_ : _root_.Unit) =>
    ([.considerLocalInterest] : List Function)) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018] 118 "2"
      "国家在民族自治地方开发资源、建设企业的时候，应当照顾民族自治地方的利益。"
      (fun source => { source := source, methods := [.literal,.systematic]
                       conclusion := "国家开发资源或建设企业时的利益照顾义务。"
                       scopeNote := "具体机关、事项归属与法定条件须核实，不由类型自动推出权限。" }) ()
  ] (namedProjections := [(.amended2018,"interestBinding")])

@[legal_model, legal_versioned_mapping interestVersions] def interestMapping : LegalModel.EnumerationMapping interestBinding :=
  { entries := [("国家在民族自治地方开发资源、建设企业的时候，应当照顾民族自治地方的利益",[.considerLocalInterest])] }

@[norm_projection] def interestHistoricalTexts : LegalModel.HistoricalQuotationProjection :=
  LegalModel.HistoricalQuotationProjection.ofModels interestVersions.rules

/-! ## 第119条第1款：地方五类事业的管理、文化遗产保护整理和民族文化发展繁荣分别列明。 -/

@[legal_versioned_model] def cultureVersions :=
  LegalModel.Versioned.fromEditions constitutionFamily (fun (_ : _root_.Unit) =>
    ([.education,.science,.culture,.health,.sports,.culturalHeritage,.culturalDevelopment] : List Function)) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018] 119 "1"
      "民族自治地方的自治机关自主地管理本地方的教育、科学、文化、卫生、体育事业，保护和整理民族的文化遗产，发展和繁荣民族文化。"
      (fun source => { source := source, methods := [.literal,.systematic]
                       conclusion := "地方五类事业的管理、文化遗产保护整理和民族文化发展繁荣分别列明。"
                       scopeNote := "具体机关、事项归属与法定条件须核实，不由类型自动推出权限。" }) ()
  ] (namedProjections := [(.amended2018,"cultureBinding")])

@[legal_model, legal_versioned_mapping cultureVersions] def cultureMapping : LegalModel.EnumerationMapping cultureBinding :=
  { entries := [("教育",[.education]),("科学",[.science]),("文化",[.culture]),("卫生",[.health]),("体育事业",[.sports]),("保护和整理民族的文化遗产",[.culturalHeritage]),("发展和繁荣民族文化",[.culturalDevelopment])] }

@[norm_projection] def cultureHistoricalTexts : LegalModel.HistoricalQuotationProjection :=
  LegalModel.HistoricalQuotationProjection.ofModels cultureVersions.rules

@[norm_projection] def fiscalProjection : LegalModel.EnumerationProjection fiscalBinding :=
  { relation := .authority, paragraphRelations := [.authority,.duty]
    actor := "民族自治地方的自治机关", prerequisites := []
    decode := fun text => fiscalMapping.decode ("民族自治地方的自治机关有" ++ text) }

@[norm_projection] def revenueProjection : LegalModel.EnumerationProjection revenueBinding :=
  { relation := .duty, paragraphRelations := [.authority,.duty]
    actor := "民族自治地方的自治机关"
    prerequisites := ["依照国家财政体制属于民族自治地方的财政收入"]
    decode := fun text => do
      let leading ← text.dropSuffix? "属于民族自治地方的财政收入"
      revenueMapping.decode ("凡是依照国家财政体制属于民族自治地方的财政收入，都应当由民族自治地方的自治机关" ++ leading.toString) }

@[norm_projection] def economyProjection : LegalModel.EnumerationProjection economyBinding :=
  { relation := .authority
    actor := "民族自治地方的自治机关", prerequisites := ["在国家计划的指导下"]
    decode := fun text => economyMapping.decode ("民族自治地方的自治机关在国家计划的指导下，" ++ text) }

@[norm_projection] def interestProjection : LegalModel.EnumerationProjection interestBinding :=
  { relation := .duty
    actor := "国家", prerequisites := ["在民族自治地方开发资源、建设企业的时候"]
    decode := fun text => interestMapping.decode ("国家在民族自治地方开发资源、建设企业的时候，应当" ++ text) }

@[norm_projection] def cultureProjection : LegalModel.EnumerationProjection cultureBinding :=
  { relation := .authority
    actor := "民族自治地方的自治机关", prerequisites := []
    decode := fun text => do
      let rest ← text.dropPrefix? "自主地管理本地方的"
      let [sectors,heritage,development] := rest.toString.splitOn "，" | none
      let a ← LegalModel.decodeCoveredClauses "、" cultureMapping.decode sectors
      let b ← cultureMapping.decode heritage
      let c ← cultureMapping.decode development
      return a ++ b ++ c
    variants := [(fun t => t.replace "科学、" "",some false),
                 (fun t => t.replace "教育、科学" "科学、教育",some true)]
    auditModelOmissions := true }

/-- 第119条主体复用第112条的自治机关角色，实际成员身份另查。 -/
@[legal_model] def cultureActor : LegalModel (List OrgType) :=
  ⟨cultureBinding.reading,[autonomousOrganRoleType]⟩

@[legal_model] def cultureActorMapping : LegalModel.EnumerationMapping cultureActor :=
  { entries := [("民族自治地方的自治机关",[autonomousOrganRoleType])] }

@[legal_model, legal_organization_use] def cultureActorRefs :
    OrganizationReferences cultureActorMapping := ⟨fun kind => some (.organizationType kind)⟩

@[norm_projection] def cultureActorProjection : LegalModel.EnumerationProjection cultureActor :=
  { relation := .authority
    focus := .subject "自主地管理本地方的教育、科学、文化、卫生、体育事业，保护和整理民族的文化遗产，发展和繁荣民族文化"
    prerequisites := [],decode := cultureActorMapping.decode }

@[legal_model, legal_non_action] inductive CultureScope where
  | autonomousLocalManagement deriving DecidableEq, Repr

/-- 自主性及本地方范围不能因文化事项名称相同而丢失。 -/
@[legal_model] def cultureScope : LegalModel (List CultureScope) :=
  ⟨cultureBinding.reading,[.autonomousLocalManagement]⟩

@[legal_model] def cultureScopeMapping : LegalModel.EnumerationMapping cultureScope :=
  { entries := [("自主地管理本地方的",[.autonomousLocalManagement])] }

@[norm_projection] def cultureScopeProjection : LegalModel.EnumerationProjection cultureScope :=
  { relation := .authority,
    actor := "民族自治地方的自治机关",prerequisites := []
    decode := fun text => do
      let _ ← cultureProjection.decode text
      guard (text.startsWith "自主地管理本地方的")
      cultureScopeMapping.decode "自主地管理本地方的" }

/-- 归属是个案事实，不把管理财政权限当作全部财政收入归属本地。 -/
@[legal_model] def revenueUse (area : Unit) (actor : OrgType) (belongsLocally : FactStatus) : FactStatus :=
  if (autonomousOrganTypes area).contains actor then belongsLocally else .undetermined

@[legal_model] def revenueUseBinding : LegalModel (Unit → OrgType → FactStatus → FactStatus) :=
  ⟨revenueBinding.reading,revenueUse⟩

/-- 国家计划指导与地方性事业范围是相互独立的事实。 -/
@[legal_model] def economyAuthority (area : Unit) (actor : OrgType)
    (underNationalPlan localEnterprise : FactStatus) : FactStatus :=
  if (autonomousOrganTypes area).contains actor then FactStatus.and underNationalPlan localEnterprise
  else .undetermined

@[legal_model] def economyAuthorityBinding : LegalModel (Unit → OrgType → FactStatus → FactStatus → FactStatus) :=
  ⟨economyBinding.reading,economyAuthority⟩

/-- 国家是本款义务主体；开发资源或建设企业之一即可触发，不要求二者同时发生。
是否照顾利益，亦须另有证据。 -/
@[legal_model] def considerInterests (area : Unit) (stateActor developsResources buildsEnterprise
    interestsConsidered : FactStatus) : FactStatus :=
  if ethnicAutonomousAreas.contains area &&
      FactStatus.and stateActor (FactStatus.or developsResources buildsEnterprise) == .established
  then interestsConsidered else .undetermined

@[legal_model] def considerInterestsBinding :
    LegalModel (Unit → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨interestBinding.reading,considerInterests⟩

/-- 仅第119条明列事项，且限自治机关本地方职责；不能据同名文化概念取得跨地域权限。 -/
@[legal_model] def culturalFunctions (area : Unit) (actor : OrgType) (function : Function)
    (localScope : FactStatus) : FactStatus :=
  if (autonomousOrganTypes area).contains actor && cultureBinding.expected.contains function
  then localScope else .undetermined

@[legal_model] def culturalFunctionsBinding : LegalModel (Unit → OrgType → Function → FactStatus → FactStatus) :=
  ⟨cultureBinding.reading,culturalFunctions⟩

/-- 事业主题复用公共类型，法律上的管理范围仍保留本条对应的 Function。
公共“卫生”等主题标签不意味着国务院与自治机关取得相同职权或地域范围。 -/
@[legal_model] def cultureFieldFunctions : LegalModel
    (List (CnLaw.Semantics.Shared.PublicAffairs.Field × Function)) :=
  ⟨{ cultureBinding.reading with
      conclusion := "本地方教育、科学、文化、卫生、体育五领域分别对应本条管理职能。"
      scopeNote := "共享主题不是统一法律定义；本条自主性、地域及其他文化职责继续由原模型核对。" },
    [(.education,.education),(.science,.science),(.culture,.culture),(.health,.health),(.sports,.sports)]⟩

@[legal_model] def cultureFieldFunctionsMapping : LegalModel.EnumerationMapping cultureFieldFunctions :=
  { entries := [("教育",[(.education,.education)]),("科学",[(.science,.science)]),
      ("文化",[(.culture,.culture)]),("卫生",[(.health,.health)]),("体育事业",[(.sports,.sports)])] }

@[norm_projection] def cultureFieldFunctionsProjection : LegalModel.EnumerationProjection cultureFieldFunctions :=
  { relation := .authority,actor := "民族自治地方的自治机关",prerequisites := []
    decode := fun text => do
      let rest ← text.dropPrefix? "自主地管理本地方的"
      let [fields,_,_] := rest.toString.splitOn "，" | none
      LegalModel.decodeCoveredClauses "、" cultureFieldFunctionsMapping.decode fields
    auditModelOmissions := true }

/-- 按唯一的法条关联取得领域权限；未对应或多重对应不猜测。
不能把不在本条五领域中的技术等其他主题，直接当作“科学”的同义项。 -/
@[legal_model] def cultureFieldAuthority (area : Unit) (actor : OrgType)
    (field : CnLaw.Semantics.Shared.PublicAffairs.Field) (localScope : FactStatus) : FactStatus :=
  match cultureFieldFunctions.expected.filter (fun entry => entry.1 == field) with
  | [(_, function)] => culturalFunctions area actor function localScope
  | _ => .undetermined

@[legal_model] def cultureFieldAuthorityBinding : LegalModel
    (Unit → OrgType → CnLaw.Semantics.Shared.PublicAffairs.Field → FactStatus → FactStatus) :=
  ⟨cultureFieldFunctions.reading,cultureFieldAuthority⟩

/-! ### “自主地”的管理决定归属
这是自主安排的一项必要方面，不推出不受法律约束、无需一切审批或排除监督。
“决定归属机关”与实际承办或签字人员不同，合法代理的依据另核。
-/

@[legal_model] def autonomousManagementRule : LegalModel
    (CnLaw.Semantics.Shared.ActionManners.MannerRule (OrgId × Option OrgId)) :=
  ⟨{ cultureBinding.reading with
      conclusion := "自主管理中的决定归属于该自治机关；不能从主题相同推出别的机关可代为决定。"
      scopeNote := "只核验这一必要方面；不裁定所有监督、审批或代理规则，亦不把自主等同自由。"
      externalFacts := ["同一案件的实际自治机关身份、事项属地与决定归属机关。"] },
    ⟨.manage,.autonomous,CnLaw.Semantics.Shared.ActionManners.ownerMatches⟩⟩

@[legal_model] def autonomousManagementManner : LegalModel
    (List (CnLaw.Semantics.Shared.ActionVocabulary.Action × CnLaw.Semantics.Shared.ActionManners.Manner)) :=
  ⟨autonomousManagementRule.reading,[(.manage,.autonomous)]⟩

@[legal_model] def autonomousManagementMannerMapping : LegalModel.EnumerationMapping autonomousManagementManner :=
  { entries := [("自主地管理本地方的",[(.manage,.autonomous)])] }

@[norm_projection] def autonomousManagementMannerProjection : LegalModel.EnumerationProjection autonomousManagementManner :=
  { relation := .authority,actor := "民族自治地方的自治机关",prerequisites := []
    decode := fun text => do
      guard (text.startsWith "自主地管理本地方的")
      autonomousManagementMannerMapping.decode "自主地管理本地方的" }

@[legal_model] def cultureAutonomousManagement (area : Unit) (kind : OrgType)
    (field : CnLaw.Semantics.Shared.PublicAffairs.Field) (localScope actualRole : FactStatus)
    (facts : OrgId × Option OrgId) : FactStatus :=
  CnLaw.Semantics.Shared.ActionManners.qualify (some autonomousManagementRule.expected) .manage .autonomous
    ((cultureFieldAuthority area kind field localScope).and actualRole) facts

@[legal_model] def cultureAutonomousManagementBinding : LegalModel
    (Unit → OrgType → CnLaw.Semantics.Shared.PublicAffairs.Field → FactStatus → FactStatus →
      (OrgId × Option OrgId) → FactStatus) :=
  ⟨autonomousManagementRule.reading,cultureAutonomousManagement⟩

/-- 第117条复用纯身份核对，但依本款自己的财政归属与自主安排解释绑定。
本接口只查复合事项决定归属这一必要方面；`.manage` 是本地事项的粗粒度标签，
不证明原文“安排”“使用”与“管理”同义，也不替代分别建模其行为内容。 -/
@[legal_model] def revenueAutonomyRule : LegalModel
    (CnLaw.Semantics.Shared.ActionManners.MannerRule (OrgId × Option OrgId)) :=
  ⟨{ revenueBinding.reading with
      conclusion := "本款财政管理中的自主安排，以决定归属于该自治机关为必要方面。"
      scopeNote := "仍须依国家财政体制属于本地方；不排除其他法律上的监督或程序。"
      externalFacts := ["同一事项的实际自治机关、财政归属及决定归属机关须另证。"] },
    ⟨.manage,.autonomous,CnLaw.Semantics.Shared.ActionManners.ownerMatches⟩⟩

@[legal_model] def revenueAutonomy (area : Unit) (kind : OrgType)
    (belongsLocally actualRole : FactStatus) (facts : OrgId × Option OrgId) : FactStatus :=
  CnLaw.Semantics.Shared.ActionManners.qualify (some revenueAutonomyRule.expected) .manage .autonomous
    ((revenueUse area kind belongsLocally).and actualRole) facts

@[legal_model] def revenueAutonomyBinding :
    LegalModel (Unit → OrgType → FactStatus → FactStatus → (OrgId × Option OrgId) → FactStatus) :=
  ⟨revenueAutonomyRule.reading,revenueAutonomy⟩

/-- 第118条自己的国家计划与地方性前提不因“自主”而消失。
这里仅复用安排和管理事项的决定归属核验，不把两种动作压成已证明的同义词。 -/
@[legal_model] def economyAutonomyRule : LegalModel
    (CnLaw.Semantics.Shared.ActionManners.MannerRule (OrgId × Option OrgId)) :=
  ⟨{ economyBinding.reading with
      conclusion := "地方性经济建设的自主安排管理，保留国家计划指导及决定归属。"
      scopeNote := "本条不是不受国家计划约束的自由，也不判定其他审批制度。"
      externalFacts := ["国家计划适用、本地方经济事项、实际自治机关及决定归属须另证。"] },
    ⟨.manage,.autonomous,CnLaw.Semantics.Shared.ActionManners.ownerMatches⟩⟩

@[legal_model] def economyAutonomy (area : Unit) (kind : OrgType)
    (nationalPlan localMatter actualRole : FactStatus) (facts : OrgId × Option OrgId) : FactStatus :=
  CnLaw.Semantics.Shared.ActionManners.qualify (some economyAutonomyRule.expected) .manage .autonomous
    ((economyAuthority area kind nationalPlan localMatter).and actualRole) facts

@[legal_model] def economyAutonomyBinding : LegalModel
    (Unit → OrgType → FactStatus → FactStatus → FactStatus → (OrgId × Option OrgId) → FactStatus) :=
  ⟨economyAutonomyRule.reading,economyAutonomy⟩

/-- 决定归属已核实，也不能删去属地或实际机关资格条件。 -/
example (actor : OrgId) (localScope actualRole : FactStatus) :
    cultureAutonomousManagement .autonomousCounty localGovernmentType .health
      localScope actualRole (actor,some actor) = localScope.and actualRole := by
  have scopeResult : cultureFieldAuthority .autonomousCounty localGovernmentType .health localScope = localScope := by
    cases localScope <;> decide
  unfold cultureAutonomousManagement
  rw [scopeResult]
  dsimp only [autonomousManagementRule]
  rw [CnLaw.Semantics.Shared.ActionManners.matched_rule]
  simp [CnLaw.Semantics.Shared.ActionManners.ownerMatches,FactStatus.ofBool,FactStatus.and_established]

/-- 没有决定归属证据时不能从一般管理权限推出本次自主安排已经证实。 -/
example (actor : OrgId) :
    cultureAutonomousManagement .autonomousCounty localGovernmentType .health
      .established .established (actor,none) = .undetermined := rfl

example : economyAuthority .autonomousCounty localGovernmentType .undetermined .established = .undetermined ∧
    considerInterests .autonomousCounty .established .negated .established .negated = .negated ∧
    culturalFunctions .autonomousCounty localGovernmentType .health .established = .established := by decide

end CnLaw.Semantics.Constitution.LocalOrgans.AutonomousEconomyCulture
