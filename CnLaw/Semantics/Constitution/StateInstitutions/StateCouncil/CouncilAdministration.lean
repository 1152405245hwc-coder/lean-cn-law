import CnLaw.Semantics.Constitution.StateInstitutions.StateCouncil.Organization
import CnLaw.Semantics.Constitution.Editions
import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeDecisions

/-!
# 国务院的审查、区划、局部紧急状态与行政人事（第89条第13—17项）

第13、14项区分两类文件改变撤销权限，第15项区划与建置，第16项各版名称及地域限制，第17项编制和依法行政人事。
不适当、地域、适用依据及人员身份须另核；第18项的个别授权另由相关模型处理。

## 明列文件和行政层级的区别
第89条第13、14项均可改变或撤销不适当文件，但部委文件与地方行政机关文件的类型不同。
第15项仅明列省级单位区域划分、其他所列单位的建置及区域划分；不能将省级建置纳入本项。
第16项1982为戒严、2004和2018为依法决定部分地区紧急状态；历史名称变化不等于自动获得现实授权。
第17项编制审定及依法任免、培训、考核、奖惩行政人员分列；真实身份和具体法律依据仍须查证。
模型是本条授权条件范围的抽象核验，非现实治理措施的合法性或操作指导。
-/

namespace CnLaw.Semantics.Constitution.CouncilAdministration

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 第89条第13、14项：改变与撤销权限 -/

/-- 文件发布机关区分国务院各部、各委员会与地方各级国家行政机关，两个条款对象不能交叉。 -/
@[legal_model, legal_non_action] inductive Issuer where | ministry | commission | localAdministrativeOrgan deriving DecidableEq

/-- 第89条第13、14项列举的文件种类，须与相应发布机关匹配。 -/
@[legal_model, legal_non_action] inductive Instrument where | order | instruction | rule | decision deriving DecidableEq

/-- 改变与撤销是明列动作；实际对象不适当须先依法认定。 -/
@[legal_model, legal_action] inductive ReviewAction where | alter | revoke deriving DecidableEq

/-- 改变和撤销均以该发布机关的同一文件被认定为不适当为条件。
第13、14项都有改变或撤销动作，但须按发布机关和文件类型匹配，并核定文件不适当；未知不适当事实不自动成立。 -/
@[legal_model] def review (actor : OrgId) (_ : ReviewAction) (issuer : Issuer) (document : Instrument)
    (inappropriate : FactStatus) : FactStatus :=
  let listed := match issuer with
    | .ministry | .commission => [Instrument.order,.instruction,.rule].contains document
    | .localAdministrativeOrgan => [Instrument.decision,.order].contains document
  (FactStatus.ofBool (actor == stateCouncilOrgId && listed)).and inappropriate


@[legal_model] def administrativeReviewModelBinding : CnLaw.LegalModel (OrgId → ReviewAction → Issuer → Instrument → FactStatus → FactStatus) :=
  ⟨{ source := (constitutionFamily.source .amended2018 (.ordinary 89) "1.13" "（十三）改变或者撤销各部、各委员会发布的不适当的命令、指示和规章；"), methods := [.literal]
     conclusion := "国务院可改变或撤销部委不适当的命令、指示、规章，或地方行政机关不适当的决定、命令。"
     scopeNote := "两项明列对象不同；不适当须依法认定，而非由文件类别推断。"
     supporting := [⟨(constitutionFamily.source .amended2018 (.ordinary 89) "1.14" "（十四）改变或者撤销地方各级国家行政机关的不适当的决定和命令；"),.relatedProvision,"地方行政机关的文件范围。"⟩] },
   review⟩

@[legal_model] def departmentIssuers : CnLaw.LegalModel (List Issuer) :=
  ⟨{ source := administrativeReviewModelBinding.reading.source, methods := [.literal]
     conclusion := "第13项明列部委发布机关。"
     scopeNote := "不同于第14项地方国家行政机关。" }, [.ministry,.commission]⟩

@[legal_model] def departmentIssuerMapping : CnLaw.LegalModel.EnumerationMapping departmentIssuers :=
  { entries := [("各部",[.ministry]), ("各委员会",[.commission])] }

/-- 部委类别采用已声明的宪法第86条组织模型，不另造同名主体。 -/
@[legal_model, legal_organization_use] def departmentIssuerRefs :
    CnLaw.Organization.OrganizationReferences departmentIssuerMapping :=
  ⟨fun
    | .ministry => some (.organizationType StateCouncil.ministryType)
    | .commission => some (.organizationType StateCouncil.commissionType)
    | .localAdministrativeOrgan => none⟩

@[legal_model] def localIssuers : CnLaw.LegalModel (List Issuer) :=
  ⟨{ source := (constitutionFamily.source .amended2018 (.ordinary 89) "1.14" "（十四）改变或者撤销地方各级国家行政机关的不适当的决定和命令；"), methods := [.literal]
     conclusion := "第14项明列地方国家行政机关。"
     scopeNote := "不据此扩大部委文件范围。" }, [.localAdministrativeOrgan]⟩

@[legal_model] def localIssuerMapping : CnLaw.LegalModel.EnumerationMapping localIssuers :=
  { entries := [("地方各级国家行政机关",[.localAdministrativeOrgan])] }

@[legal_model] def departmentInstruments : CnLaw.LegalModel (List Instrument) :=
  ⟨{ source := administrativeReviewModelBinding.reading.source, methods := [.literal]
     conclusion := "明列部委三类文件。"
     scopeNote := "仍须有不适当的事实。" }, [.order,.instruction,.rule]⟩

@[legal_model] def departmentInstrumentMapping : CnLaw.LegalModel.EnumerationMapping departmentInstruments :=
  { entries := [("命令",[.order]), ("指示",[.instruction]), ("规章",[.rule])] }

@[legal_model] def localInstruments : CnLaw.LegalModel (List Instrument) :=
  ⟨{ source := localIssuers.reading.source, methods := [.literal]
     conclusion := "明列地方行政机关两类文件。"
     scopeNote := "仍须有不适当的事实。" }, [.decision,.order]⟩

@[legal_model] def localInstrumentMapping : CnLaw.LegalModel.EnumerationMapping localInstruments :=
  { entries := [("决定",[.decision]), ("命令",[.order])] }

@[legal_model] def reviewActions : CnLaw.LegalModel (List ReviewAction) :=
  CnLaw.LegalModel.mk administrativeReviewModelBinding.reading [.alter,.revoke]

@[legal_model] def reviewActionMapping : CnLaw.LegalModel.EnumerationMapping reviewActions :=
  { entries := [("改变",[.alter]), ("撤销",[.revoke])] }


/-! ## 第89条第15项：行政区划及建置 -/

/-- 第15项区分省、自治区、直辖市与自治州、县、自治县、市等行政单位；只有后四类另列建置。 -/
@[legal_model, legal_non_action] inductive Division where
  | province | autonomousRegion | municipality | autonomousPrefecture | county | autonomousCounty | city
  deriving DecidableEq

/-- 第89条第15项分别规定区域划分和建置，不把省级区域划分扩张为其建置权限。 -/
@[legal_model, legal_action] inductive Approval where | establishment | territorialDivision deriving DecidableEq

/-- 第15项分两组列举。对省级三类单位，本项明列的是批准区域划分。
仅国务院且行为对象属于第15项相应组时判定明列权限。不能将区域划分解释为对同一单位拥有建置权。 -/
@[legal_model] def approves (actor : OrgId) (action : Approval) (unit : Division) :=
  actor == stateCouncilOrgId && (action == .territorialDivision ||
    [Division.autonomousPrefecture,.county,.autonomousCounty,.city].contains unit)


@[legal_model] def provincialDivisionBinding : CnLaw.LegalModel
    (List Division × (OrgId → Approval → Division → Bool)) :=
  ⟨{ source := (constitutionFamily.source .amended2018 (.ordinary 89) "1.15" "（十五）批准省、自治区、直辖市的区域划分，批准自治州、县、自治县、市的建置和区域划分；"), methods := [.literal]
     conclusion := "省级三类单位仅明列区域划分，其他四类列建置与区域划分。"
     scopeNote := "列举为区域划分对象，批准行为另分建置与区域划分；具体审批程序另查。" },
   ([Division.province,.autonomousRegion,.municipality,.autonomousPrefecture,.county,.autonomousCounty,.city].filter
     (fun d => approves stateCouncilOrgId .territorialDivision d), approves)⟩

@[legal_model] def territorialDivisions : CnLaw.LegalModel (List Division) :=
  CnLaw.LegalModel.mk provincialDivisionBinding.reading provincialDivisionBinding.expected.1

@[legal_model] def territorialDivisionMapping : CnLaw.LegalModel.EnumerationMapping territorialDivisions :=
  { entries := [("省、自治区、直辖市",[.province,.autonomousRegion,.municipality]), ("自治州、县、自治县、市",[.autonomousPrefecture,.county,.autonomousCounty,.city])] }

@[legal_model] def approvalActions : CnLaw.LegalModel (List Approval) :=
  CnLaw.LegalModel.mk provincialDivisionBinding.reading [.establishment,.territorialDivision]

@[legal_model] def approvalActionMapping : CnLaw.LegalModel.EnumerationMapping approvalActions :=
  { entries := [("建置",[.establishment]), ("区域划分",[.territorialDivision])] }

@[legal_model] def establishmentDivisions : CnLaw.LegalModel (List Division) :=
  ⟨{ source := ⟨provincialDivisionBinding.reading.source.provision,
       "批准自治州、县、自治县、市的建置和区域划分；"⟩, methods := [.literal]
     conclusion := "本项只明列自治州、县、自治县、市的建置权限。"
     scopeNote := "仅建置对象，与相同条文的区域划分对象区分。" },
   provincialDivisionBinding.expected.1.filter (approves stateCouncilOrgId .establishment)⟩

@[legal_model] def establishmentDivisionMapping : CnLaw.LegalModel.EnumerationMapping establishmentDivisions :=
  { entries := [("自治州、县、自治县、市",[.autonomousPrefecture,.county,.autonomousCounty,.city])] }


/-! ## 第89条第16项：各版本名称与地域范围 -/

@[legal_model, legal_non_action] inductive Regime where | martialLaw | emergency deriving DecidableEq

/-- 第16项（2004、2018文本）。地域须经核定为省、自治区、直辖市范围内的部分地区；
适用法律依据另查。1982年的戒严条文仅在 namedRegime 中作历史定位。
第16项依法决定省级行政单位范围内部分地区进入紧急状态，实际地域和适用法律须外部提供；不是认定紧急状态已经发生。 -/
@[legal_model] def emergency (actor : OrgId) (area : Option CommitteeDecisions.Area) (basis : FactStatus) :=
  FactStatus.all [.ofBool (actor == stateCouncilOrgId),
    (area.map (fun a => FactStatus.ofBool (a == .subprovincial))).getD .undetermined,basis]

/- 本项两处语义绑定共享核对后的国务院紧急状态权限原文。 -/


/-- 第16项名称沿革独立派生已建模版别，不再依赖第1—12项的版别范围。
1988、1993、1999年按核对修正案重建的第89条第16项仍与1982年原文相同；
2004和2018采用紧急状态用语。没有据历史名称判断具体行权。 -/
@[legal_versioned_model]
def regimeModel :=
  let oldText := "（十六）决定省、自治区、直辖市的范围内部分地区的戒严；"
  let oldReading := fun source : CnLaw.LawSource.SourceText =>
    ({ source := source, methods := [.literal]
       conclusion := "本项使用戒严。"
       scopeNote := "仅早期用语，不推定后来的行权条件。" } : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText)
  CnLaw.LegalModel.Versioned.fromEditions constitutionFamily (fun (name : Regime) => name) [
    .at .enacted1982 (.ordinary 89) "1.16" oldText
      (fun source => { (oldReading source) with conclusion := "1982年本项使用戒严。" }) .martialLaw,
    .retained [.amended1988,.amended1993,.amended1999] (.ordinary 89) "1.16" oldText oldReading .martialLaw,
    .at .amended2004 (.ordinary 89) "1.16" "（十六）依照法律规定决定省、自治区、直辖市的范围内部分地区进入紧急状态；"
      (fun source =>
        { source := source, methods := [.literal]
          conclusion := "2004年本项改为依法决定进入紧急状态。"
          scopeNote := "名称沿革，具体适用须按本版法律。" }) .emergency,
    .at .amended2018 (.ordinary 89) "1.16" ((constitutionFamily.source .amended2018 (.ordinary 89) "1.16" "（十六）依照法律规定决定省、自治区、直辖市的范围内部分地区进入紧急状态；")).quotation
      (fun source =>
        { source := source, methods := [.literal]
          conclusion := "2018年本项使用紧急状态。"
          scopeNote := "仅本项明列用语，具体适用须另核。" }) .emergency
  ] (namedProjections := [(.enacted1982,"originalRegimeBinding"),(.amended2004,"historicRegimeBinding")])

@[edition_selection]
abbrev RegimeEdition := CnLaw.Edition.Selection regimeModel.supported

/-- 由该项实际绑定取得这一版的术语。 -/
@[legal_model] def namedRegime (edition : RegimeEdition) : Regime :=
  regimeModel.expectedAt edition

@[legal_model] def administrativeEmergencyModelBinding : CnLaw.LegalModel ((RegimeEdition → Regime) × (OrgId → Option CommitteeDecisions.Area → FactStatus → FactStatus)) :=
  ⟨{ source := ((constitutionFamily.source .amended2018 (.ordinary 89) "1.16" "（十六）依照法律规定决定省、自治区、直辖市的范围内部分地区进入紧急状态；")), methods := [.literal]
     conclusion := "现行条文规定国务院依法决定省级行政区范围内部分地区的紧急状态。"
     scopeNote := "地域和适用法律须核实；早期戒严仅保留名称沿革。"
     supporting := [⟨originalRegimeBinding.reading.source,.relatedProvision,"1982年戒严表述。"⟩,⟨historicRegimeBinding.reading.source,.relatedProvision,"2004年紧急状态表述。"⟩] },
   (namedRegime, emergency)⟩

@[legal_model] def originalRegimes : CnLaw.LegalModel (List Regime) :=
  CnLaw.LegalModel.mk originalRegimeBinding.reading [originalRegimeBinding.expected]

@[legal_model] def originalRegimeMapping : CnLaw.LegalModel.EnumerationMapping originalRegimes :=
  { entries := [("戒严",[.martialLaw])] }

@[legal_model] def historicRegimes : CnLaw.LegalModel (List Regime) :=
  CnLaw.LegalModel.mk historicRegimeBinding.reading [historicRegimeBinding.expected]

@[legal_model] def historicRegimeMapping : CnLaw.LegalModel.EnumerationMapping historicRegimes :=
  { entries := [("紧急状态",[.emergency])] }

@[legal_model] def currentRegimes : CnLaw.LegalModel (List Regime) :=
  CnLaw.LegalModel.mk administrativeEmergencyModelBinding.reading [namedRegime (CnLaw.Edition.select .amended2018)]

@[legal_model] def currentRegimeMapping : CnLaw.LegalModel.EnumerationMapping currentRegimes :=
  { entries := [("紧急状态",[.emergency])] }


/-! ## 第89条第17项：编制及行政人事 -/

/-- 第17项列任免、培训、考核、奖惩，均与行政人员及依法前提相联系，区别于编制审定。 -/
@[legal_model, legal_action] inductive PersonnelAction where | appoint | remove | train | assess | reward | discipline deriving DecidableEq

/-- 第17项前段的审定编制与后段的依法管理行政人员分列。
检查国务院及行政机构性质，仅核验编制审定的本条权限，不判断某编制已获批准。 -/
@[legal_model] def approvesStaffing (actor : OrgId) (administrativeInstitution : FactStatus) :=
  (FactStatus.ofBool (actor == stateCouncilOrgId)).and administrativeInstitution

/-- 第89条第17项人事管理须确定行政人员身份和适用该行为的法律依据。 -/
@[legal_model] def personnel (actor : OrgId) (action : PersonnelAction) (administrativePersonnel : FactStatus)
    (applicableBasis : PersonnelAction → FactStatus) :=
  FactStatus.all [.ofBool (actor == stateCouncilOrgId),administrativePersonnel,applicableBasis action]


@[legal_model] def staffingAndPersonnelModelBinding : CnLaw.LegalModel ((OrgId → FactStatus → FactStatus) × (OrgId → PersonnelAction → FactStatus → (PersonnelAction → FactStatus) → FactStatus)) :=
  ⟨{ source := (constitutionFamily.source .amended2018 (.ordinary 89) "1.17" "（十七）审定行政机构的编制，依照法律规定任免、培训、考核和奖惩行政人员；"), methods := [.literal]
     conclusion := "审定行政机构编制和依法管理行政人员是分列事项。"
     scopeNote := "机构及人员身份、任免等具体依据须核实。" },
   (approvesStaffing, personnel)⟩

@[legal_model] def personnelActions : CnLaw.LegalModel (List PersonnelAction) :=
  CnLaw.LegalModel.mk staffingAndPersonnelModelBinding.reading [.appoint,.remove,.train,.assess,.reward,.discipline]

@[legal_model] def personnelActionsMapping : CnLaw.LegalModel.EnumerationMapping personnelActions :=
  { entries := [("任免",[.appoint,.remove]), ("培训",[.train]), ("考核",[.assess]), ("奖惩",[.reward,.discipline])] }


/-! ## 共享动作概念的本条解释适配
只提供该法律语境下的动作词义成分，不改变主体、对象、程序及外部事实条件。 -/

@[legal_model] def reviewActionConcepts : CnLaw.LegalModel (ReviewAction → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk administrativeReviewModelBinding.reading
    (fun
      | .alter => [.change]
      | .revoke => [.revoke])

@[legal_model] def approvalActionConcepts : CnLaw.LegalModel (Approval → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk provincialDivisionBinding.reading
    (fun
      | .establishment => [.approve,.establish]
      | .territorialDivision => [.approve,.divide])

@[legal_model] def personnelActionConcepts : CnLaw.LegalModel (PersonnelAction → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk staffingAndPersonnelModelBinding.reading
    (fun
      | .appoint => [.appoint]
      | .remove => [.remove]
      | .train => [.train]
      | .assess => [.assess]
      | .reward => [.reward]
      | .discipline => [.discipline])


/-! ## 第89条第13—17项真实文本的逐项对照
改变、撤销、区划批准、部分地区紧急状态与行政人事均有独立对象和前提。 -/
open CnLaw.Semantics.Shared.ActionVocabulary (Action)

@[legal_model, legal_non_action] inductive ReviewRequirement where
  | inappropriate deriving DecidableEq

@[legal_model] def departmentReviewRules : CnLaw.LegalModel (List (Action × Issuer × Instrument)) :=
  ⟨departmentIssuers.reading,([.ministry,.commission] : List Issuer).flatMap (fun issuer => [.order,.instruction,.rule].flatMap (fun doc => [ReviewAction.alter,.revoke].filterMap (fun act => if review stateCouncilOrgId act issuer doc .established == .established then some ((if act == .alter then Action.change else Action.revoke),issuer,doc) else none)))⟩

@[legal_model] def departmentReviewRulesMapping : CnLaw.LegalModel.EnumerationMapping departmentReviewRules :=
  { entries := [("改变或者撤销各部、各委员会发布的不适当的命令、指示和规章",[(.change,.ministry,.order),(.change,.ministry,.instruction),(.change,.ministry,.rule),(.change,.commission,.order),(.change,.commission,.instruction),(.change,.commission,.rule),(.revoke,.ministry,.order),(.revoke,.ministry,.instruction),(.revoke,.ministry,.rule),(.revoke,.commission,.order),(.revoke,.commission,.instruction),(.revoke,.commission,.rule)])] }

@[norm_projection] def departmentReviewRulesProjection : CnLaw.LegalModel.EnumerationProjection departmentReviewRules :=
  { relation := .authority, actor := "国务院"
    prerequisites := [], decode := departmentReviewRulesMapping.decode, auditModelOmissions := true }

@[legal_model] def departmentReviewRequirement : CnLaw.LegalModel (List ReviewRequirement) :=
  ⟨departmentIssuers.reading,[.inappropriate]⟩

@[legal_model] def departmentReviewRequirementMapping : CnLaw.LegalModel.EnumerationMapping departmentReviewRequirement :=
  { entries := [("不适当",[.inappropriate])] }

@[norm_projection] def departmentReviewRequirementProjection : CnLaw.LegalModel.EnumerationProjection departmentReviewRequirement :=
  { relation := .authority, actor := "国务院"
    prerequisites := [], decode := fun text => do
      guard (text == "改变或者撤销各部、各委员会发布的不适当的命令、指示和规章")
      departmentReviewRequirementMapping.decode "不适当" }

@[legal_model] def localReviewRules : CnLaw.LegalModel (List (Action × Issuer × Instrument)) :=
  ⟨localIssuers.reading,([.localAdministrativeOrgan] : List Issuer).flatMap (fun issuer => [.decision,.order].flatMap (fun doc => [ReviewAction.alter,.revoke].filterMap (fun act => if review stateCouncilOrgId act issuer doc .established == .established then some ((if act == .alter then Action.change else Action.revoke),issuer,doc) else none)))⟩

@[legal_model] def localReviewRulesMapping : CnLaw.LegalModel.EnumerationMapping localReviewRules :=
  { entries := [("改变或者撤销地方各级国家行政机关的不适当的决定和命令",[(.change,.localAdministrativeOrgan,.decision),(.change,.localAdministrativeOrgan,.order),(.revoke,.localAdministrativeOrgan,.decision),(.revoke,.localAdministrativeOrgan,.order)])] }

@[norm_projection] def localReviewRulesProjection : CnLaw.LegalModel.EnumerationProjection localReviewRules :=
  { relation := .authority, actor := "国务院"
    prerequisites := [], decode := localReviewRulesMapping.decode, auditModelOmissions := true }

@[legal_model] def localReviewRequirement : CnLaw.LegalModel (List ReviewRequirement) :=
  ⟨localIssuers.reading,[.inappropriate]⟩

@[legal_model] def localReviewRequirementMapping : CnLaw.LegalModel.EnumerationMapping localReviewRequirement :=
  { entries := [("不适当",[.inappropriate])] }

@[norm_projection] def localReviewRequirementProjection : CnLaw.LegalModel.EnumerationProjection localReviewRequirement :=
  { relation := .authority, actor := "国务院"
    prerequisites := [], decode := fun text => do
      guard (text == "改变或者撤销地方各级国家行政机关的不适当的决定和命令")
      localReviewRequirementMapping.decode "不适当" }

/-- 第15项的七类区划对象不是同一种批准权限；依现有 approves 逐个判断组合。 -/
@[legal_model] def territorialApprovalRules : CnLaw.LegalModel (List (Approval × Division)) :=
  ⟨provincialDivisionBinding.reading,territorialDivisions.expected.flatMap (fun d =>
    [Approval.territorialDivision,.establishment].filterMap (fun a =>
      if approves stateCouncilOrgId a d then some (a,d) else none))⟩

@[legal_model] def territorialApprovalRulesMapping : CnLaw.LegalModel.EnumerationMapping territorialApprovalRules :=
  { entries := [("批准省、自治区、直辖市的区域划分",[(.territorialDivision,.province),(.territorialDivision,.autonomousRegion),(.territorialDivision,.municipality)]),
    ("批准自治州、县、自治县、市的建置和区域划分",
      [(.territorialDivision,.autonomousPrefecture),(.establishment,.autonomousPrefecture),
       (.territorialDivision,.county),(.establishment,.county),(.territorialDivision,.autonomousCounty),
       (.establishment,.autonomousCounty),(.territorialDivision,.city),(.establishment,.city)])] }

@[norm_projection] def territorialApprovalRulesProjection : CnLaw.LegalModel.EnumerationProjection territorialApprovalRules :=
  { relation := .authority, actor := "国务院"
    prerequisites := [], decode := CnLaw.LegalModel.decodeCoveredClauses "，" territorialApprovalRulesMapping.decode,
    auditModelOmissions := true }

/-- 部分地区、法律依据和紧急状态不可择一；实际法定授权仍须核实。
这里不涉及个案军事或行政措施。 -/
@[legal_model, legal_non_action] inductive EmergencyScopeRule where
  | statutoryBasis | declaredRegime (regime : Regime) (area : CommitteeDecisions.Area)
  deriving DecidableEq

@[legal_model] def emergencyScopeRules : CnLaw.LegalModel (List EmergencyScopeRule) :=
  ⟨currentRegimes.reading,[.statutoryBasis,.declaredRegime .emergency .subprovincial]⟩

@[legal_model] def emergencyScopeRulesMapping : CnLaw.LegalModel.EnumerationMapping emergencyScopeRules :=
  { entries := [("依照法律规定",[.statutoryBasis]),("决定省、自治区、直辖市的范围内部分地区进入紧急状态",
    [.declaredRegime .emergency .subprovincial])] }

@[norm_projection] def emergencyScopeRulesProjection : CnLaw.LegalModel.EnumerationProjection emergencyScopeRules :=
  { relation := .authority, actor := "国务院"
    prerequisites := ["依照法律规定"], decode := fun text => do
      let rest ← text.dropPrefix? "依照法律规定"
      let basis ← emergencyScopeRulesMapping.decode "依照法律规定"
      let scope ← emergencyScopeRulesMapping.decode rest.toString
      return basis ++ scope, auditModelOmissions := true }

@[legal_model, legal_non_action] inductive PersonnelScope where
  | administrativeStaffing | statutoryPersonnelManagement deriving DecidableEq

@[legal_model] def staffingPersonnelScopes : CnLaw.LegalModel (List PersonnelScope) :=
  ⟨staffingAndPersonnelModelBinding.reading,[.administrativeStaffing,.statutoryPersonnelManagement]⟩

@[legal_model] def staffingPersonnelScopesMapping : CnLaw.LegalModel.EnumerationMapping staffingPersonnelScopes :=
  { entries := [("审定行政机构的编制",[.administrativeStaffing]),
    ("依照法律规定任免、培训、考核和奖惩行政人员",[.statutoryPersonnelManagement])] }

@[norm_projection] def staffingPersonnelScopesProjection : CnLaw.LegalModel.EnumerationProjection staffingPersonnelScopes :=
  { relation := .authority, actor := "国务院"
    prerequisites := ["依照法律规定"],
    decode := CnLaw.LegalModel.decodeCoveredClauses "，" staffingPersonnelScopesMapping.decode }

@[legal_model] def staffingPersonnelActions : CnLaw.LegalModel (List Action) :=
  ⟨staffingAndPersonnelModelBinding.reading,[.approve] ++ personnelActions.expected.flatMap personnelActionConcepts.expected⟩

@[legal_model] def staffingPersonnelActionsMapping : CnLaw.LegalModel.EnumerationMapping staffingPersonnelActions :=
  { entries := [("审定行政机构的编制",[.approve]),("任免、培训、考核和奖惩行政人员",[.appoint,.remove,.train,.assess,.reward,.discipline])] }

@[norm_projection] def staffingPersonnelActionsProjection : CnLaw.LegalModel.EnumerationProjection staffingPersonnelActions :=
  { relation := .authority, actor := "国务院"
    prerequisites := ["依照法律规定"], decode := fun text => do
      let rest ← text.dropPrefix? "审定行政机构的编制，依照法律规定"
      let staffing ← staffingPersonnelActionsMapping.decode "审定行政机构的编制"
      let people ← staffingPersonnelActionsMapping.decode rest.toString
      return staffing ++ people, auditModelOmissions := true }

end CnLaw.Semantics.Constitution.CouncilAdministration
