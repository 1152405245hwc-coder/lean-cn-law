import CnLaw.Semantics.Shared.PublicAffairs
import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Semantics.Constitution.Editions
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers

/-!
# 形式化范围：中华人民共和国宪法第89条第一至十二项
- 1982、1988、1993、1999、2004、2018年版第一至十二项的明列国务院职权逐项绑定。
- 第六、八项文本发生变化；其余十项已核对三版文本相同，复用解释、类型化集合和映射。1988、1993、1999年版由1982年正文及三次官方修正案重建，本条原文逐字保留；不是独立整合本。历史 Norm 尚待接入。
- 第一项依法依据、第八项明文开放范围分别判断；对应其他权力/授权在其他专题。
不推定具体措施的合法性。

## 国务院职能与版本化范围
第89条第一至十二项每项有独立的法定动作及对象，执行法律、提案、领导管理、计划预算、外交及其他工作不混同。
同一 Function 类型包含跨版代表性情形，具体版别 item 才决定明列项号；1978年等不同条文结构的未建模版本不由近似版自动补齐。
第一项“根据宪法和法律”保留依据参数，缺依据不得认定实际行政措施合法。
第八项2018年范围改变，不能把2004年“监察”直接保留在2018年国务院名列事项；另行开放授权有独立证据路径。
回归检验错议案相对机关、生态文明建设的版本变化及监察的删移；历史正文核对不能替代历史 Norm。
-/
namespace CnLaw.Semantics.Constitution.CouncilFunctions

open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 第一至十二项共用模型
各项的独立法源、解释及适用集合紧随其后。类型及函数全集是建模表示，
不是某一版法条赋予全部职权的结论。
-/


/-- 国务院第89条明列动作和事项的共用表示；跨版构造子全集不是某一版的授权全集。 -/
@[legal_model, legal_action] inductive Function where
  | prescribeMeasures | makeAdministrativeRegulations | issueDecisions | issueOrders
  | submitBill (recipient : OrgId)
  | assignMinistryAndCommissionDuties | leadMinistriesAndCommissions
  | leadNationalAdministrationOutsideDepartments
  | leadLocalAdministrativeOrgans | divideCentralAndProvincialAdministrativePowers
  | prepareDevelopmentPlan | implementDevelopmentPlan | prepareBudget | executeBudget
  | leadAndManageEconomy | leadAndManageUrbanRuralConstruction | leadAndManageEcologicalCivilization
  | leadManageEducation | leadManageScience | leadManageCulture | leadManageHealth | leadManageSports | leadManageFamilyPlanning
  | leadManageCivilAffairs | leadManagePublicSecurity | leadManageJudicialAdministration | leadManageSupervision
  | manageForeignAffairs | concludeTreatiesWithForeignStates | concludeAgreementsWithForeignStates
  | leadManageDefenseConstruction | leadManageEthnicAffairs | safeguardMinorityEquality | safeguardRegionalAutonomy
  | protectOverseasChineseLegitimateInterests | protectReturneeLawfulInterests | protectRelativesLawfulInterests
  deriving DecidableEq, Repr

/-! ## 各项逐版模型绑定 -/
/-- 第89条第1项：逐版核对原文，组内共享明列职权表示。 -/
@[legal_versioned_model]
def functionModel1 :=
  let text := "（一）根据宪法和法律，规定行政措施，制定行政法规，发布决定和命令；"
  let functions : List Function := [.prescribeMeasures,.makeAdministrativeRegulations,.issueDecisions,.issueOrders]
  let describe := fun source : LawSource.SourceText =>
    ({ source := source, methods := [.literal]
       conclusion := "行政措施、行政法规、决定、命令四类动作均以宪法和法律为依据。"
       scopeNote := "明列动作不意味着具体措施已有合法依据。" } : Interpretation.Reading LawSource.SourceText)
  CnLaw.LegalModel.Versioned.fromEditions constitutionFamily (fun (xs : List Function) => xs) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018] 89 "1.1" text describe functions
  ] (namedProjections := [(.amended2018,"functionBinding1")])

/-- 第89条第2项：逐版核对原文，组内共享明列职权表示。 -/
@[legal_versioned_model]
def functionModel2 :=
  let text := "（二）向全国人民代表大会或者全国人民代表大会常务委员会提出议案；"
  let functions : List Function := [.submitBill npcOrgId,.submitBill npcscOrgId]
  let describe := fun source : LawSource.SourceText =>
    ({ source := source, methods := [.literal]
       conclusion := "向全国人大或其常委会提出议案，不是最终制定法律。"
       scopeNote := "仅两类受案机关，Function.submitBill 可接收其他机关作为反例。" } : Interpretation.Reading LawSource.SourceText)
  CnLaw.LegalModel.Versioned.fromEditions constitutionFamily (fun (xs : List Function) => xs) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018] 89 "1.2" text describe functions
  ] (namedProjections := [(.amended2018,"functionBinding2")])

/-- 第89条第3项：逐版核对原文，组内共享明列职权表示。 -/
@[legal_versioned_model]
def functionModel3 :=
  let text := "（三）规定各部和各委员会的任务和职责，统一领导各部和各委员会的工作，并且领导不属于各部和各委员会的全国性的行政工作；"
  let functions : List Function := [.assignMinistryAndCommissionDuties,.leadMinistriesAndCommissions,.leadNationalAdministrationOutsideDepartments]
  let describe := fun source : LawSource.SourceText =>
    ({ source := source, methods := [.literal]
       conclusion := "规定各部委任务职责、统一领导其工作及不属于各部委的全国性行政工作。"
       scopeNote := "分别保留部门内与部门外的行政工作范围。" } : Interpretation.Reading LawSource.SourceText)
  CnLaw.LegalModel.Versioned.fromEditions constitutionFamily (fun (xs : List Function) => xs) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018] 89 "1.3" text describe functions
  ] (namedProjections := [(.amended2018,"functionBinding3")])

/-- 第89条第4项：逐版核对原文，组内共享明列职权表示。 -/
@[legal_versioned_model]
def functionModel4 :=
  let text := "（四）统一领导全国地方各级国家行政机关的工作，规定中央和省、自治区、直辖市的国家行政机关的职权的具体划分；"
  let functions : List Function := [.leadLocalAdministrativeOrgans,.divideCentralAndProvincialAdministrativePowers]
  let describe := fun source : LawSource.SourceText =>
    ({ source := source, methods := [.literal]
       conclusion := "统一领导全国地方各级国家行政机关，并规定中央与省级行政机关职权的具体划分。"
       scopeNote := "领导与划分是不同的明列动作，非任何地方事务的个案授权。" } : Interpretation.Reading LawSource.SourceText)
  CnLaw.LegalModel.Versioned.fromEditions constitutionFamily (fun (xs : List Function) => xs) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018] 89 "1.4" text describe functions
  ] (namedProjections := [(.amended2018,"functionBinding4")])

/-- 第89条第5项：逐版核对原文，组内共享明列职权表示。 -/
@[legal_versioned_model]
def functionModel5 :=
  let text := "（五）编制和执行国民经济和社会发展计划和国家预算；"
  let functions : List Function := [.prepareDevelopmentPlan,.implementDevelopmentPlan,.prepareBudget,.executeBudget]
  let describe := fun source : LawSource.SourceText =>
    ({ source := source, methods := [.literal]
       conclusion := "分别明列发展计划和国家预算的编制及执行。"
       scopeNote := "四个动作不等同于最终审批。" } : Interpretation.Reading LawSource.SourceText)
  CnLaw.LegalModel.Versioned.fromEditions constitutionFamily (fun (xs : List Function) => xs) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018] 89 "1.5" text describe functions
  ] (namedProjections := [(.amended2018,"functionBinding5")])

/-- 第89条第6项：逐版核对原文，组内共享明列职权表示。 -/
@[legal_versioned_model]
def functionModel6 :=
  let oldText := "（六）领导和管理经济工作和城乡建设；"
  let oldFunctions : List Function := [.leadAndManageEconomy,.leadAndManageUrbanRuralConstruction]
  CnLaw.LegalModel.Versioned.fromEditions constitutionFamily (fun (xs : List Function) => xs) [
    .at .enacted1982 89 "1.6" oldText
      (fun source =>
        { source := source, methods := [.literal]
          conclusion := "1982版第6项明列职能。"
          scopeNote := "历史文本见证，具体适用与结构化Norm另核。" }) oldFunctions,
    .at .amended1988 89 "1.6" oldText
      (fun source =>
        { source := source, methods := [.literal]
          conclusion := "1988版第6项明列职能。"
          scopeNote := "依原文与修正案重建文本；本项未变，具体适用与结构化Norm另核。" }) oldFunctions,
    .at .amended1993 89 "1.6" oldText
      (fun source =>
        { source := source, methods := [.literal]
          conclusion := "1993版第6项明列职能。"
          scopeNote := "依原文与修正案重建文本；本项未变，具体适用与结构化Norm另核。" }) oldFunctions,
    .at .amended1999 89 "1.6" oldText
      (fun source =>
        { source := source, methods := [.literal]
          conclusion := "1999版第6项明列职能。"
          scopeNote := "依原文与修正案重建文本；本项未变，具体适用与结构化Norm另核。" }) oldFunctions,
    .at .amended2004 89 "1.6" oldText
      (fun source =>
        { source := source, methods := [.literal]
          conclusion := "2004版第6项明列职能。"
          scopeNote := "历史文本见证，具体适用与结构化Norm另核。" }) oldFunctions,
    .at .amended2018 89 "1.6" "（六）领导和管理经济工作和城乡建设、生态文明建设；"
      (fun source =>
        { source := source, methods := [.literal,.historical]
          conclusion := "2018版明确增加生态文明建设，与经济和城乡建设同列。"
          scopeNote := "Function 的生态文明构造子在1982、2004版不属此项。" }) [.leadAndManageEconomy,.leadAndManageUrbanRuralConstruction,.leadAndManageEcologicalCivilization]
  ] (namedProjections := [(.enacted1982,"historicalFunctions1982Item6"),(.amended2004,"historicalFunctions2004Item6"),(.amended2018,"functionBinding6")])

/-- 第89条第7项：逐版核对原文，组内共享明列职权表示。 -/
@[legal_versioned_model]
def functionModel7 :=
  let text := "（七）领导和管理教育、科学、文化、卫生、体育和计划生育工作；"
  let functions : List Function := [.leadManageEducation,.leadManageScience,.leadManageCulture,.leadManageHealth,.leadManageSports,.leadManageFamilyPlanning]
  let describe := fun source : LawSource.SourceText =>
    ({ source := source, methods := [.literal]
       conclusion := "明确列举教育、科学、文化、卫生、体育和计划生育工作。"
       scopeNote := "仅比较该款明列事项。" } : Interpretation.Reading LawSource.SourceText)
  CnLaw.LegalModel.Versioned.fromEditions constitutionFamily (fun (xs : List Function) => xs) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018] 89 "1.7" text describe functions
  ] (namedProjections := [(.amended2018,"functionBinding7")])

/-- 第89条第8项：逐版核对原文，组内共享明列职权表示。 -/
@[legal_versioned_model]
def functionModel8 :=
  let oldText := "（八）领导和管理民政、公安、司法行政和监察等工作；"
  let oldFunctions : List Function := [.leadManageCivilAffairs,.leadManagePublicSecurity,.leadManageJudicialAdministration,.leadManageSupervision]
  CnLaw.LegalModel.Versioned.fromEditions constitutionFamily (fun (xs : List Function) => xs) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004] 89 "1.8" oldText
      (fun source =>
        { source := source, methods := [.literal,.historical]
          conclusion := "1982至2004五版第8项均明列监察等职能。"
          scopeNote := "各版分别核引；中间版由修正案重建，不推断个案适用或具体职权继受。" }) oldFunctions,
    .at .amended2018 89 "1.8" "（八）领导和管理民政、公安、司法行政等工作；"
      (fun source =>
        { source := source, methods := [.literal,.historical]
          conclusion := "2018版明列民政、公安、司法行政等工作，不再明列监察。"
          scopeNote := "构造子全集跨版保留监察；未明列事项须另有适用依据，不以等字自行授权。" }) [.leadManageCivilAffairs,.leadManagePublicSecurity,.leadManageJudicialAdministration]
  ] (namedProjections := [(.enacted1982,"historicalFunctions1982Item8"),(.amended2004,"historicalFunctions2004Item8"),(.amended2018,"functionBinding8")])

/-- 第8项历史引文逐版核对。只处理法源证据，不将旧版职权归属自动
继承至新版。修正后未明列监察也不是对其他法定授权的全面否定。 -/
@[norm_projection] def historicalItem8Quotations : CnLaw.LegalModel.HistoricalQuotationProjection :=
  CnLaw.LegalModel.HistoricalQuotationProjection.ofModels functionModel8.rules

/-- 第89条第9项：逐版核对原文，组内共享明列职权表示。 -/
@[legal_versioned_model]
def functionModel9 :=
  let text := "（九）管理对外事务，同外国缔结条约和协定；"
  let functions : List Function := [.manageForeignAffairs,.concludeTreatiesWithForeignStates,.concludeAgreementsWithForeignStates]
  let describe := fun source : LawSource.SourceText =>
    ({ source := source, methods := [.literal]
       conclusion := "管理对外事务并同外国缔结条约和协定。"
       scopeNote := "缔结不等于其他机关的批准、废除程序。" } : Interpretation.Reading LawSource.SourceText)
  CnLaw.LegalModel.Versioned.fromEditions constitutionFamily (fun (xs : List Function) => xs) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018] 89 "1.9" text describe functions
  ] (namedProjections := [(.amended2018,"functionBinding9")])

/-- 第89条第10项：逐版核对原文，组内共享明列职权表示。 -/
@[legal_versioned_model]
def functionModel10 :=
  let text := "（十）领导和管理国防建设事业；"
  let functions : List Function := [.leadManageDefenseConstruction]
  let describe := fun source : LawSource.SourceText =>
    ({ source := source, methods := [.literal]
       conclusion := "领导和管理国防建设事业。"
       scopeNote := "国防建设不等同于最高军事指挥。" } : Interpretation.Reading LawSource.SourceText)
  CnLaw.LegalModel.Versioned.fromEditions constitutionFamily (fun (xs : List Function) => xs) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018] 89 "1.10" text describe functions
  ] (namedProjections := [(.amended2018,"functionBinding10")])

/-- 第89条第11项：逐版核对原文，组内共享明列职权表示。 -/
@[legal_versioned_model]
def functionModel11 :=
  let text := "（十一）领导和管理民族事务，保障少数民族的平等权利和民族自治地方的自治权利；"
  let functions : List Function := [.leadManageEthnicAffairs,.safeguardMinorityEquality,.safeguardRegionalAutonomy]
  let describe := fun source : LawSource.SourceText =>
    ({ source := source, methods := [.literal]
       conclusion := "领导管理民族事务，保障少数民族平等权利、民族自治地方自治权利。"
       scopeNote := "两个保障对象不同，不把形式化存在当个案权利认定。" } : Interpretation.Reading LawSource.SourceText)
  CnLaw.LegalModel.Versioned.fromEditions constitutionFamily (fun (xs : List Function) => xs) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018] 89 "1.11" text describe functions
  ] (namedProjections := [(.amended2018,"functionBinding11")])

/-- 第89条第12项：逐版核对原文，组内共享明列职权表示。 -/
@[legal_versioned_model]
def functionModel12 :=
  let text := "（十二）保护华侨的正当的权利和利益，保护归侨和侨眷的合法的权利和利益；"
  let functions : List Function := [.protectOverseasChineseLegitimateInterests,.protectReturneeLawfulInterests,.protectRelativesLawfulInterests]
  let describe := fun source : LawSource.SourceText =>
    ({ source := source, methods := [.literal]
       conclusion := "分别保护华侨正当权益、归侨和侨眷合法权益。"
       scopeNote := "三类身份与权益是否正当或合法需要实际证据。" } : Interpretation.Reading LawSource.SourceText)
  CnLaw.LegalModel.Versioned.fromEditions constitutionFamily (fun (xs : List Function) => xs) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018] 89 "1.12" text describe functions
  ] (namedProjections := [(.amended2018,"functionBinding12")])


/-- 实际已绑定的逐项模型集合；不是第二份版别或职权名单。 -/
@[legal_auxiliary "汇集已绑定的十二项实际版本化规则"]
def functionModels : List (Nat × CnLaw.LegalModel.Versioned CnLaw.Semantics.Constitution.Edition (List Function)) :=
  [(1,functionModel1), (2,functionModel2), (3,functionModel3), (4,functionModel4), (5,functionModel5), (6,functionModel6), (7,functionModel7), (8,functionModel8), (9,functionModel9), (10,functionModel10), (11,functionModel11), (12,functionModel12)]

@[edition_selection]
abbrev Edition := CnLaw.Edition.Selection
  (CnLaw.LegalModel.Versioned.supportedAcross constitutionFamily (functionModels.map Prod.snd))

/-- 动作类型的有限索引，不直接赋予法律职权。 -/
@[legal_auxiliary "动作表示的索引；明列权限仍由具体版本的绑定集合核对"]
def itemCandidate (action : Function) : Option Nat := do
  match action with
  | .prescribeMeasures | .makeAdministrativeRegulations | .issueDecisions | .issueOrders => return 1
  | .submitBill _ => return 2
  | .assignMinistryAndCommissionDuties | .leadMinistriesAndCommissions
  | .leadNationalAdministrationOutsideDepartments => return 3
  | .leadLocalAdministrativeOrgans | .divideCentralAndProvincialAdministrativePowers => return 4
  | .prepareDevelopmentPlan | .implementDevelopmentPlan | .prepareBudget | .executeBudget => return 5
  | .leadAndManageEconomy | .leadAndManageUrbanRuralConstruction => return 6
  | .leadAndManageEcologicalCivilization => return 6

  | .leadManageEducation | .leadManageScience | .leadManageCulture | .leadManageHealth
  | .leadManageSports | .leadManageFamilyPlanning => return 7
  | .leadManageCivilAffairs | .leadManagePublicSecurity | .leadManageJudicialAdministration => return 8
  | .leadManageSupervision => return 8
  | .manageForeignAffairs | .concludeTreatiesWithForeignStates | .concludeAgreementsWithForeignStates => return 9
  | .leadManageDefenseConstruction => return 10
  | .leadManageEthnicAffairs | .safeguardMinorityEquality | .safeguardRegionalAutonomy => return 11
  | .protectOverseasChineseLegitimateInterests | .protectReturneeLawfulInterests | .protectRelativesLawfulInterests => return 12


/-- 核对指定版本、机关和动作的明列范围；没有绑定或不在绑定集合即返回 none。 -/
@[legal_model] def item (edition : Edition) (actor : OrgId) (action : Function) : Option Nat := do
  guard (actor == stateCouncilOrgId)
  let i ← itemCandidate action
  let (_,model) ← functionModels.find? (fun pair => pair.1 == i)
  let actions ← model.expectedAt? edition.val
  guard (actions.contains action)
  return i

/-- 供逐项逐版比较的有限代表输入全集，具体行权及另行授予须额外依据。 -/
@[legal_auxiliary "供 item 计算各版明列范围的有限输入全集，不是某版法定权限名单"] def functionUniverse : List Function :=
  [.prescribeMeasures,.makeAdministrativeRegulations,.issueDecisions,.issueOrders,
    .submitBill npcOrgId,.submitBill npcscOrgId,.assignMinistryAndCommissionDuties,.leadMinistriesAndCommissions,
    .leadNationalAdministrationOutsideDepartments,.leadLocalAdministrativeOrgans,.divideCentralAndProvincialAdministrativePowers,
    .prepareDevelopmentPlan,.implementDevelopmentPlan,.prepareBudget,.executeBudget,.leadAndManageEconomy,
    .leadAndManageUrbanRuralConstruction,.leadAndManageEcologicalCivilization,
    .leadManageEducation,.leadManageScience,.leadManageCulture,.leadManageHealth,.leadManageSports,.leadManageFamilyPlanning,
    .leadManageCivilAffairs,.leadManagePublicSecurity,.leadManageJudicialAdministration,.leadManageSupervision,
    .manageForeignAffairs,.concludeTreatiesWithForeignStates,.concludeAgreementsWithForeignStates,.leadManageDefenseConstruction,
    .leadManageEthnicAffairs,.safeguardMinorityEquality,.safeguardRegionalAutonomy,.protectOverseasChineseLegitimateInterests,
    .protectReturneeLawfulInterests,.protectRelativesLawfulInterests]

/-! ## 第89条第1项：行政措施、行政法规及决定命令 -/


@[legal_model, legal_versioned_mapping functionModel1] def functionMapping1 : CnLaw.LegalModel.EnumerationMapping functionBinding1 :=
  { entries := [("规定行政措施",[.prescribeMeasures]), ("制定行政法规",[.makeAdministrativeRegulations]), ("发布决定和命令",[.issueDecisions,.issueOrders])] }

/-- 第89条第1项规定“根据宪法和法律”。具体行为的依据由调用方提供，机关职权归属不能单独证明个案合法。
只有第一项的动作才参与相应依据事实核验；不由行政措施或行政法规名称推断其已取得宪法法律依据。 -/
@[legal_model] def firstItemBasis (actor : OrgId) (action : Function) (basis : FactStatus) :=
  (FactStatus.ofBool (item (CnLaw.Edition.select .amended2018) actor action == some 1)).and basis

@[legal_model] def firstItemBasisBinding : LegalModel (OrgId → Function → FactStatus → FactStatus) :=
  ⟨{ source := functionBinding1.reading.source, methods := [.literal,.systematic]
     conclusion := "明列第一项职权并不替代根据宪法和法律的事实核验。"
     scopeNote := "第89条第一项；配套立法法仅对制定行政法规明确依据，不覆盖所有其他动作。"
     supporting := [⟨⟨⟨.registered "cn_02_035","2023-03-13",72,"1"⟩,
       "国务院根据宪法和法律，制定行政法规。"⟩,.companionNorm,"2023年立法法第72条第一款。"⟩]
     externalFacts := ["具体行为的适用法源及依据是否成立。"] }, firstItemBasis⟩

example : firstItemBasis stateCouncilOrgId .makeAdministrativeRegulations .undetermined = .undetermined := by decide

/-! ## 第89条第2项：提出议案 -/


@[legal_model, legal_versioned_mapping functionModel2] def functionMapping2 : CnLaw.LegalModel.EnumerationMapping functionBinding2 :=
  { entries := [("向全国人民代表大会或者全国人民代表大会常务委员会提出议案",[.submitBill npcOrgId,.submitBill npcscOrgId])] }

example : item (CnLaw.Edition.select .amended2018) stateCouncilOrgId (.submitBill stateCouncilOrgId) = none := by decide

/-! ## 第89条第3项：部门职责与全国性行政工作 -/


@[legal_model, legal_versioned_mapping functionModel3] def functionMapping3 : CnLaw.LegalModel.EnumerationMapping functionBinding3 :=
  { entries := [("规定各部和各委员会的任务和职责",[.assignMinistryAndCommissionDuties]), ("统一领导各部和各委员会的工作",[.leadMinistriesAndCommissions]),
      ("领导不属于各部和各委员会的全国性的行政工作",[.leadNationalAdministrationOutsideDepartments])] }

/-! ## 第89条第4项：地方行政机关及职权划分 -/


@[legal_model, legal_versioned_mapping functionModel4] def functionMapping4 : CnLaw.LegalModel.EnumerationMapping functionBinding4 :=
  { entries := [("统一领导全国地方各级国家行政机关的工作",[.leadLocalAdministrativeOrgans]), ("规定中央和省、自治区、直辖市的国家行政机关的职权的具体划分",[.divideCentralAndProvincialAdministrativePowers])] }

/-! ## 第89条第5项：计划与预算 -/


@[legal_model, legal_versioned_mapping functionModel5] def functionMapping5 : CnLaw.LegalModel.EnumerationMapping functionBinding5 :=
  { entries := [("编制和执行国民经济和社会发展计划和国家预算",[.prepareDevelopmentPlan,.implementDevelopmentPlan,.prepareBudget,.executeBudget])] }

/-! ## 第89条第6项：经济、城乡及生态文明 -/


@[legal_model] def functionMapping6 : CnLaw.LegalModel.EnumerationMapping functionBinding6 :=
  { entries := [("经济工作",[.leadAndManageEconomy]), ("城乡建设",[.leadAndManageUrbanRuralConstruction]), ("生态文明建设",[.leadAndManageEcologicalCivilization])] }


example : item (CnLaw.Edition.select .amended2004) stateCouncilOrgId .leadAndManageEcologicalCivilization = none := by decide
example : item (CnLaw.Edition.select .amended2018) stateCouncilOrgId .leadAndManageEcologicalCivilization = some 6 := by decide

/-! ## 第89条第7项：教育等六方面 -/


@[legal_model, legal_versioned_mapping functionModel7] def functionMapping7 : CnLaw.LegalModel.EnumerationMapping functionBinding7 :=
  { entries := [("教育",[.leadManageEducation]), ("科学",[.leadManageScience]), ("文化",[.leadManageCulture]), ("卫生",[.leadManageHealth]), ("体育",[.leadManageSports]), ("计划生育",[.leadManageFamilyPlanning])] }

/-- 与自治机关共用事业主题词汇，但本条是国务院领导和管理工作，
不把公共主题标签当作相同的具体权限、地域范围或法律定义。 -/
@[legal_model] def publicAffairsFunctions : LegalModel
    (List (CnLaw.Semantics.Shared.PublicAffairs.Field × Function)) :=
  ⟨{ functionBinding7.reading with
      conclusion := "国务院领导和管理教育、科学、文化、卫生、体育、计划生育六方面工作。"
      scopeNote := "主题共用不表示权限共用；仅对应2018版第七项的明列工作。" },
    [(.education,.leadManageEducation),(.science,.leadManageScience),(.culture,.leadManageCulture),
     (.health,.leadManageHealth),(.sports,.leadManageSports),(.familyPlanning,.leadManageFamilyPlanning)]⟩

@[legal_model] def publicAffairsFunctionsMapping : LegalModel.EnumerationMapping publicAffairsFunctions :=
  { entries := [("教育",[(.education,.leadManageEducation)]),("科学",[(.science,.leadManageScience)]),
      ("文化",[(.culture,.leadManageCulture)]),("卫生",[(.health,.leadManageHealth)]),
      ("体育",[(.sports,.leadManageSports)]),("计划生育",[(.familyPlanning,.leadManageFamilyPlanning)])] }

@[norm_projection] def publicAffairsFunctionsProjection : LegalModel.EnumerationProjection publicAffairsFunctions :=
  { relation := .authority,actor := "国务院",prerequisites := []
    decode := fun text => do
      let rest ← text.dropPrefix? "领导和管理"
      let fields ← rest.toString.dropSuffix? "工作"
      LegalModel.decodeCoveredClauses "、" publicAffairsFunctionsMapping.decode (fields.toString.replace "和" "、")
    auditModelOmissions := true }

/-- 只给出明列工作所在项号，不据此判断个案行权的全部条件。
未知或非唯一主题对应保持未定，不能把技术一词自动等同科学。 -/
@[legal_model] def publicAffairsItem (actor : OrgId)
    (field : CnLaw.Semantics.Shared.PublicAffairs.Field) : Option Nat := do
  let [(_, function)] := publicAffairsFunctions.expected.filter (fun entry => entry.1 == field) | none
  item (CnLaw.Edition.select .amended2018) actor function

@[legal_model] def publicAffairsItemBinding :
    LegalModel (OrgId → CnLaw.Semantics.Shared.PublicAffairs.Field → Option Nat) :=
  ⟨publicAffairsFunctions.reading,publicAffairsItem⟩

/-! ## 第89条第8项：民政、公安与司法行政等 -/


@[legal_model] def functionMapping8 : CnLaw.LegalModel.EnumerationMapping functionBinding8 :=
  { entries := [("民政",[.leadManageCivilAffairs]), ("公安",[.leadManagePublicSecurity]), ("司法行政",[.leadManageJudicialAdministration])] }


/-- 第89条第8项明列的工作可直接核对。其他事项须有适用于该版本及事项的依据。 -/
@[legal_model] def eighthItemScope (edition : Edition) (action : Function)
    (applicableBasis : Edition → Function → FactStatus) : FactStatus :=
  if item edition stateCouncilOrgId action == some 8 then .established
  else applicableBasis edition action

@[legal_model] def eighthItemScopeBinding : LegalModel (Function → (Edition → Function → FactStatus) → FactStatus) :=
  ⟨{ source := functionBinding8.reading.source, methods := [.literal,.historical]
     conclusion := "明列的三类工作可以核对；其他工作包括未再明列的监察，须另有适用依据。"
     scopeNote := "2018版第八项，不能由等字作无范围的自授权。"
     externalFacts := ["是否另有适用于该版本与具体事项的依据。"] }, eighthItemScope (CnLaw.Edition.select .amended2018)⟩


/-- 两个历史版本保留同一计算与各自第六、八项法源。 -/
@[legal_model] def historicFunctions1982 : LegalModel
    ((OrgId → Function → Option Nat) × (Function → (Edition → Function → FactStatus) → FactStatus)) :=
  ⟨{ source := historicalFunctions1982Item6.reading.source, methods := [.literal,.historical]
     conclusion := "1982版第六项未列生态文明，第八项明列监察；其他事项不能无证扩张。"
     scopeNote := "两处变动分别核对；其他十项也有各版正文的独立绑定和映射，历史 Norm 尚待接入。"
     supporting := [⟨historicalFunctions1982Item8.reading.source,.relatedProvision,"本版第八项。"⟩] },
   (item (CnLaw.Edition.select .enacted1982), eighthItemScope (CnLaw.Edition.select .enacted1982))⟩


@[legal_model] def historicFunctions2004 : LegalModel
    ((OrgId → Function → Option Nat) × (Function → (Edition → Function → FactStatus) → FactStatus)) :=
  ⟨{ source := historicalFunctions2004Item6.reading.source, methods := [.literal,.historical]
     conclusion := "2004版第六项未列生态文明，第八项明列监察；其他事项不能无证扩张。"
     scopeNote := "两处变动分别核对，虽原文同1982版仍保留本版法源；其它十项也有各版绑定。"
     supporting := [⟨historicalFunctions2004Item8.reading.source,.relatedProvision,"本版第八项。"⟩] },
   (item (CnLaw.Edition.select .amended2004), eighthItemScope (CnLaw.Edition.select .amended2004))⟩

example : item (CnLaw.Edition.select .amended2004) stateCouncilOrgId .leadManageSupervision = some 8 := by decide
example : item (CnLaw.Edition.select .amended2018) stateCouncilOrgId .leadManageSupervision = none := by decide
example : eighthItemScope (CnLaw.Edition.select .amended2018) .leadManageSupervision (fun _ _ => .undetermined) = .undetermined := by decide


@[legal_model, legal_versioned_mapping functionModel6] def historicalFunctions1982Item6Mapping : CnLaw.LegalModel.EnumerationMapping historicalFunctions1982Item6 :=
  { entries := [("经济工作",[.leadAndManageEconomy]), ("城乡建设",[.leadAndManageUrbanRuralConstruction])] }

@[legal_model, legal_versioned_mapping functionModel8] def historicalFunctions1982Item8Mapping : CnLaw.LegalModel.EnumerationMapping historicalFunctions1982Item8 :=
  { entries := [("民政",[.leadManageCivilAffairs]), ("公安",[.leadManagePublicSecurity]), ("司法行政",[.leadManageJudicialAdministration]), ("监察",[.leadManageSupervision])] }

/-! ## 第89条第9项：对外事务及条约协定 -/


@[legal_model, legal_versioned_mapping functionModel9] def functionMapping9 : CnLaw.LegalModel.EnumerationMapping functionBinding9 :=
  { entries := [("管理对外事务",[.manageForeignAffairs]), ("同外国缔结条约和协定",[.concludeTreatiesWithForeignStates,.concludeAgreementsWithForeignStates])] }

/-! ## 第89条第10项：国防建设 -/


@[legal_model, legal_versioned_mapping functionModel10] def functionMapping10 : CnLaw.LegalModel.EnumerationMapping functionBinding10 :=
  { entries := [("领导和管理国防建设事业",[.leadManageDefenseConstruction])] }

/-! ## 第89条第11项：民族事务及两类保障 -/


@[legal_model, legal_versioned_mapping functionModel11] def functionMapping11 : CnLaw.LegalModel.EnumerationMapping functionBinding11 :=
  { entries := [("领导和管理民族事务",[.leadManageEthnicAffairs]), ("保障少数民族的平等权利",[.safeguardMinorityEquality]), ("民族自治地方的自治权利",[.safeguardRegionalAutonomy])] }

/-! ## 第89条第12项：华侨、归侨和侨眷权益 -/


@[legal_model, legal_versioned_mapping functionModel12] def functionMapping12 : CnLaw.LegalModel.EnumerationMapping functionBinding12 :=
  { entries := [("华侨的正当的权利和利益",[.protectOverseasChineseLegitimateInterests]), ("归侨和侨眷的合法的权利和利益",[.protectReturneeLawfulInterests,.protectRelativesLawfulInterests])] }

/-- 已有审核入口复用明确的各项绑定，避免另建第二份法源清单。 -/
@[legal_auxiliary "按零基索引读取已经独立绑定的职权清单，供审核入口使用，不新增权限判断"]
def councilFunctionBinding (i : Nat) : Option (CnLaw.LegalModel (List Function)) :=
  [functionBinding1, functionBinding2, functionBinding3, functionBinding4, functionBinding5, functionBinding6, functionBinding7, functionBinding8, functionBinding9, functionBinding10, functionBinding11, functionBinding12][i]?

/-! ## 共享动作概念的本条解释适配
只提供该法律语境下的动作词义成分，不改变主体、对象、程序及外部事实条件。 -/

@[legal_model] def councilActionConcepts : CnLaw.LegalModel (Function → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk { functionBinding1.reading with supporting :=
    ((functionModels.flatMap (·.2.rules)).filter (fun m =>
      m.reading.source != functionBinding1.reading.source)).map (fun m =>
        ⟨m.reading.source,
          if m.provision.edition == functionBinding1.provision.edition then .relatedProvision else .historicalText,
          "已逐项逐版绑定的明列职能；共享动作解释，不扩大职权范围。任何历史正文不代替现行法源。 "⟩) }
    (fun
      | .prescribeMeasures => [.prescribe]
      | .makeAdministrativeRegulations => [.enact]
      | .issueDecisions => [.issue]
      | .issueOrders => [.issue]
      | .submitBill _ => [.submit]
      | .assignMinistryAndCommissionDuties => [.prescribe]
      | .leadMinistriesAndCommissions => [.lead]
      | .leadNationalAdministrationOutsideDepartments => [.lead]
      | .leadLocalAdministrativeOrgans => [.lead]
      | .divideCentralAndProvincialAdministrativePowers => [.prescribe,.divide]
      | .prepareDevelopmentPlan => [.prepare]
      | .implementDevelopmentPlan => [.execute]
      | .prepareBudget => [.prepare]
      | .executeBudget => [.execute]
      | .leadAndManageEconomy => [.lead,.manage]
      | .leadAndManageUrbanRuralConstruction => [.lead,.manage]
      | .leadAndManageEcologicalCivilization => [.lead,.manage]
      | .leadManageEducation => [.lead,.manage]
      | .leadManageScience => [.lead,.manage]
      | .leadManageCulture => [.lead,.manage]
      | .leadManageHealth => [.lead,.manage]
      | .leadManageSports => [.lead,.manage]
      | .leadManageFamilyPlanning => [.lead,.manage]
      | .leadManageCivilAffairs => [.lead,.manage]
      | .leadManagePublicSecurity => [.lead,.manage]
      | .leadManageJudicialAdministration => [.lead,.manage]
      | .leadManageSupervision => [.lead,.manage]
      | .manageForeignAffairs => [.manage]
      | .concludeTreatiesWithForeignStates => [.conclude]
      | .concludeAgreementsWithForeignStates => [.conclude]
      | .leadManageDefenseConstruction => [.lead,.manage]
      | .leadManageEthnicAffairs => [.lead,.manage]
      | .safeguardMinorityEquality => [.guarantee]
      | .safeguardRegionalAutonomy => [.guarantee]
      | .protectOverseasChineseLegitimateInterests => [.protect]
      | .protectReturneeLawfulInterests => [.protect]
      | .protectRelativesLawfulInterests => [.protect])


/-! ### 历史重建与规则边界回归 -/
example : functionModels.all (fun pair =>
    pair.2.supported == [.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018]) = true := by decide

-- 1988、1993、1999年的第89条未修改；2018年明列范围变化不倒投旧版。
example : item ⟨.amended1993, by decide⟩ stateCouncilOrgId .leadManageSupervision = some 8 := by decide
example : item ⟨.amended1999, by decide⟩ stateCouncilOrgId .leadAndManageEcologicalCivilization = none := by decide
example : item ⟨.amended1988, by decide⟩ stateCouncilOrgId (.submitBill npcscOrgId) = some 2 := by decide
example : functionModel1.expectedAt? .enacted1978 = none := by decide

/-- 第89条统领句的共同机关与职权类别由各编号项实际抽取分别核实；
统领句核验不能替代任何一项的具体权限或条件对照。 -/
@[legal_model] def councilAuthorityIntroduction : LegalModel (List OrgId) :=
  ⟨{ source := constitutionFamily.source .amended2018 89 "1" "国务院行使下列职权："
     methods := [.literal]
     conclusion := "以下明列各项的共同主体为国务院，法律行为类别为职权。"
     scopeNote := "只确认共同主体与职权类别，不能扩大各项的事项或法定前提。" },[stateCouncilOrgId]⟩

@[legal_model] def councilAuthorityIntroductionMapping : LegalModel.EnumerationMapping councilAuthorityIntroduction :=
  { entries := [("国务院行使下列职权：",[stateCouncilOrgId])] }

@[norm_projection] def councilAuthorityIntroductionProjection : LegalModel.EnumerationProjection councilAuthorityIntroduction :=
  { relation := .authority, actor := "国务院"
    prerequisites := [], introductionSuffix := some "行使下列职权：",
    decode := councilAuthorityIntroductionMapping.decode, auditModelOmissions := true }

/-! ## 现行第89条第一至十二项的独立结构化对照
每个投影取精确项号和版本。不把十二项合并成一条抽取；明列职能、行为范围和
具体权力的法定依据仍由原有模型约束。 -/

@[norm_projection] def functionProjection1 : LegalModel.EnumerationProjection functionBinding1 :=
  { relation := .authority, actor := "国务院"
    prerequisites := [], decode := fun text => do
      let rest ← text.dropPrefix? "根据宪法和法律，"
      LegalModel.decodeCoveredClauses "，" functionMapping1.decode rest.toString, auditModelOmissions := true }

@[norm_projection] def functionProjection2 : LegalModel.EnumerationProjection functionBinding2 :=
  { relation := .authority, actor := "国务院"
    prerequisites := [], decode := functionMapping2.decode, auditModelOmissions := true }

@[legal_model] def functionFullMapping3 : LegalModel.EnumerationMapping functionBinding3 :=
  { entries := [("规定各部和各委员会的任务和职责",[.assignMinistryAndCommissionDuties]), ("统一领导各部和各委员会的工作",[.leadMinistriesAndCommissions]), ("并且领导不属于各部和各委员会的全国性的行政工作",[.leadNationalAdministrationOutsideDepartments])] }

@[norm_projection] def functionProjection3 : LegalModel.EnumerationProjection functionBinding3 :=
  { relation := .authority, actor := "国务院"
    prerequisites := [], decode := LegalModel.decodeCoveredClauses "，" functionFullMapping3.decode, auditModelOmissions := true }

@[norm_projection] def functionProjection4 : LegalModel.EnumerationProjection functionBinding4 :=
  { relation := .authority, actor := "国务院"
    prerequisites := [], decode := LegalModel.decodeCoveredClauses "，" functionMapping4.decode, auditModelOmissions := true }

@[norm_projection] def functionProjection5 : LegalModel.EnumerationProjection functionBinding5 :=
  { relation := .authority, actor := "国务院"
    prerequisites := [], decode := functionMapping5.decode, auditModelOmissions := true }

@[legal_model] def functionFullMapping6 : LegalModel.EnumerationMapping functionBinding6 :=
  { entries := [("领导和管理经济工作和城乡建设、生态文明建设",[.leadAndManageEconomy,.leadAndManageUrbanRuralConstruction,.leadAndManageEcologicalCivilization])] }

@[norm_projection] def functionProjection6 : LegalModel.EnumerationProjection functionBinding6 :=
  { relation := .authority, actor := "国务院"
    prerequisites := [], decode := functionFullMapping6.decode, auditModelOmissions := true }

@[legal_model] def functionFullMapping7 : LegalModel.EnumerationMapping functionBinding7 :=
  { entries := [("领导和管理教育、科学、文化、卫生、体育和计划生育工作",[.leadManageEducation,.leadManageScience,.leadManageCulture,.leadManageHealth,.leadManageSports,.leadManageFamilyPlanning])] }

@[norm_projection] def functionProjection7 : LegalModel.EnumerationProjection functionBinding7 :=
  { relation := .authority, actor := "国务院"
    prerequisites := [], decode := functionFullMapping7.decode, auditModelOmissions := true }

@[legal_model] def functionFullMapping8 : LegalModel.EnumerationMapping functionBinding8 :=
  { entries := [("领导和管理民政、公安、司法行政等工作",[.leadManageCivilAffairs,.leadManagePublicSecurity,.leadManageJudicialAdministration])] }

@[norm_projection] def functionProjection8 : LegalModel.EnumerationProjection functionBinding8 :=
  { relation := .authority, actor := "国务院"
    prerequisites := [], decode := functionFullMapping8.decode, auditModelOmissions := true }

@[norm_projection] def functionProjection9 : LegalModel.EnumerationProjection functionBinding9 :=
  { relation := .authority, actor := "国务院"
    prerequisites := [], decode := LegalModel.decodeCoveredClauses "，" functionMapping9.decode, auditModelOmissions := true }

@[norm_projection] def functionProjection10 : LegalModel.EnumerationProjection functionBinding10 :=
  { relation := .authority, actor := "国务院"
    prerequisites := [], decode := functionMapping10.decode, auditModelOmissions := true }

@[legal_model] def functionFullMapping11 : LegalModel.EnumerationMapping functionBinding11 :=
  { entries := [("领导和管理民族事务",[.leadManageEthnicAffairs]), ("保障少数民族的平等权利和民族自治地方的自治权利",[.safeguardMinorityEquality,.safeguardRegionalAutonomy])] }

@[norm_projection] def functionProjection11 : LegalModel.EnumerationProjection functionBinding11 :=
  { relation := .authority, actor := "国务院"
    prerequisites := [], decode := LegalModel.decodeCoveredClauses "，" functionFullMapping11.decode, auditModelOmissions := true }

@[legal_model] def functionFullMapping12 : LegalModel.EnumerationMapping functionBinding12 :=
  { entries := [("保护华侨的正当的权利和利益",[.protectOverseasChineseLegitimateInterests]), ("保护归侨和侨眷的合法的权利和利益",[.protectReturneeLawfulInterests,.protectRelativesLawfulInterests])] }

@[norm_projection] def functionProjection12 : LegalModel.EnumerationProjection functionBinding12 :=
  { relation := .authority, actor := "国务院"
    prerequisites := [], decode := LegalModel.decodeCoveredClauses "，" functionFullMapping12.decode, auditModelOmissions := true }

/-- 第1项的根据包含宪法和法律；这里只表示明确的法源类型，
不认定适用的具体条文、事实或措施已经合法。 -/
@[legal_model, legal_non_action] inductive FirstItemBasisKind where
  | constitution | statute deriving DecidableEq

@[legal_model] def firstItemBasisKinds : LegalModel (List FirstItemBasisKind) :=
  ⟨firstItemBasisBinding.reading,[.constitution,.statute]⟩

@[legal_model] def firstItemBasisKindsMapping : LegalModel.EnumerationMapping firstItemBasisKinds :=
  { entries := [("根据宪法和法律",[.constitution,.statute])] }

@[norm_projection] def firstItemBasisKindsProjection : LegalModel.EnumerationProjection firstItemBasisKinds :=
  { relation := .authority, actor := "国务院"
    prerequisites := [], decode := fun text => do
      let basis ← text.dropSuffix? "，规定行政措施，制定行政法规，发布决定和命令"
      firstItemBasisKindsMapping.decode basis.toString, auditModelOmissions := true }

end CnLaw.Semantics.Constitution.CouncilFunctions
