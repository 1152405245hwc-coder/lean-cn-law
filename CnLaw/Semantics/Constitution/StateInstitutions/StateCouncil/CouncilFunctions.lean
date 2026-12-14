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
    .at .enacted1982 ⟨89,0⟩ "1" text describe functions,
    .at .amended1988 ⟨89,0⟩ "1" text describe functions,
    .at .amended1993 ⟨89,0⟩ "1" text describe functions,
    .at .amended1999 ⟨89,0⟩ "1" text describe functions,
    .at .amended2004 ⟨89,0⟩ "1" text describe functions,
    .at .amended2018 ⟨89,0⟩ "1" text describe functions
  ] (projectionNames := ["", "", "", "", "", "functionBinding1"])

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
    .at .enacted1982 ⟨89,0⟩ "1" text describe functions,
    .at .amended1988 ⟨89,0⟩ "1" text describe functions,
    .at .amended1993 ⟨89,0⟩ "1" text describe functions,
    .at .amended1999 ⟨89,0⟩ "1" text describe functions,
    .at .amended2004 ⟨89,0⟩ "1" text describe functions,
    .at .amended2018 ⟨89,0⟩ "1" text describe functions
  ] (projectionNames := ["", "", "", "", "", "functionBinding2"])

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
    .at .enacted1982 ⟨89,0⟩ "1" text describe functions,
    .at .amended1988 ⟨89,0⟩ "1" text describe functions,
    .at .amended1993 ⟨89,0⟩ "1" text describe functions,
    .at .amended1999 ⟨89,0⟩ "1" text describe functions,
    .at .amended2004 ⟨89,0⟩ "1" text describe functions,
    .at .amended2018 ⟨89,0⟩ "1" text describe functions
  ] (projectionNames := ["", "", "", "", "", "functionBinding3"])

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
    .at .enacted1982 ⟨89,0⟩ "1" text describe functions,
    .at .amended1988 ⟨89,0⟩ "1" text describe functions,
    .at .amended1993 ⟨89,0⟩ "1" text describe functions,
    .at .amended1999 ⟨89,0⟩ "1" text describe functions,
    .at .amended2004 ⟨89,0⟩ "1" text describe functions,
    .at .amended2018 ⟨89,0⟩ "1" text describe functions
  ] (projectionNames := ["", "", "", "", "", "functionBinding4"])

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
    .at .enacted1982 ⟨89,0⟩ "1" text describe functions,
    .at .amended1988 ⟨89,0⟩ "1" text describe functions,
    .at .amended1993 ⟨89,0⟩ "1" text describe functions,
    .at .amended1999 ⟨89,0⟩ "1" text describe functions,
    .at .amended2004 ⟨89,0⟩ "1" text describe functions,
    .at .amended2018 ⟨89,0⟩ "1" text describe functions
  ] (projectionNames := ["", "", "", "", "", "functionBinding5"])

/-- 第89条第6项：逐版核对原文，组内共享明列职权表示。 -/
@[legal_versioned_model]
def functionModel6 :=
  let oldText := "（六）领导和管理经济工作和城乡建设；"
  let oldFunctions : List Function := [.leadAndManageEconomy,.leadAndManageUrbanRuralConstruction]
  CnLaw.LegalModel.Versioned.fromEditions constitutionFamily (fun (xs : List Function) => xs) [
    .at .enacted1982 ⟨89,0⟩ "1" oldText
      (fun source =>
        { source := source, methods := [.literal]
          conclusion := "1982版第6项明列职能。"
          scopeNote := "历史文本见证，具体适用与结构化Norm另核。" }) oldFunctions,
    .at .amended1988 ⟨89,0⟩ "1" oldText
      (fun source =>
        { source := source, methods := [.literal]
          conclusion := "1988版第6项明列职能。"
          scopeNote := "依原文与修正案重建文本；本项未变，具体适用与结构化Norm另核。" }) oldFunctions,
    .at .amended1993 ⟨89,0⟩ "1" oldText
      (fun source =>
        { source := source, methods := [.literal]
          conclusion := "1993版第6项明列职能。"
          scopeNote := "依原文与修正案重建文本；本项未变，具体适用与结构化Norm另核。" }) oldFunctions,
    .at .amended1999 ⟨89,0⟩ "1" oldText
      (fun source =>
        { source := source, methods := [.literal]
          conclusion := "1999版第6项明列职能。"
          scopeNote := "依原文与修正案重建文本；本项未变，具体适用与结构化Norm另核。" }) oldFunctions,
    .at .amended2004 ⟨89,0⟩ "1" oldText
      (fun source =>
        { source := source, methods := [.literal]
          conclusion := "2004版第6项明列职能。"
          scopeNote := "历史文本见证，具体适用与结构化Norm另核。" }) oldFunctions,
    .at .amended2018 ⟨89,0⟩ "1" "（六）领导和管理经济工作和城乡建设、生态文明建设；"
      (fun source =>
        { source := source, methods := [.literal,.historical]
          conclusion := "2018版明确增加生态文明建设，与经济和城乡建设同列。"
          scopeNote := "Function 的生态文明构造子在1982、2004版不属此项。" }) [.leadAndManageEconomy,.leadAndManageUrbanRuralConstruction,.leadAndManageEcologicalCivilization]
  ] (projectionNames := ["historicalFunctions1982Item6", "", "", "", "historicalFunctions2004Item6", "functionBinding6"])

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
    .at .enacted1982 ⟨89,0⟩ "1" text describe functions,
    .at .amended1988 ⟨89,0⟩ "1" text describe functions,
    .at .amended1993 ⟨89,0⟩ "1" text describe functions,
    .at .amended1999 ⟨89,0⟩ "1" text describe functions,
    .at .amended2004 ⟨89,0⟩ "1" text describe functions,
    .at .amended2018 ⟨89,0⟩ "1" text describe functions
  ] (projectionNames := ["", "", "", "", "", "functionBinding7"])

/-- 第89条第8项：逐版核对原文，组内共享明列职权表示。 -/
@[legal_versioned_model]
def functionModel8 :=
  let oldText := "（八）领导和管理民政、公安、司法行政和监察等工作；"
  let oldFunctions : List Function := [.leadManageCivilAffairs,.leadManagePublicSecurity,.leadManageJudicialAdministration,.leadManageSupervision]
  CnLaw.LegalModel.Versioned.fromEditions constitutionFamily (fun (xs : List Function) => xs) [
    .at .enacted1982 ⟨89,0⟩ "1" oldText
      (fun source =>
        { source := source, methods := [.literal]
          conclusion := "1982版第8项明列职能。"
          scopeNote := "历史文本见证，具体适用与结构化Norm另核。" }) oldFunctions,
    .at .amended1988 ⟨89,0⟩ "1" oldText
      (fun source =>
        { source := source, methods := [.literal]
          conclusion := "1988版第8项明列职能。"
          scopeNote := "依原文与修正案重建文本；本项未变，具体适用与结构化Norm另核。" }) oldFunctions,
    .at .amended1993 ⟨89,0⟩ "1" oldText
      (fun source =>
        { source := source, methods := [.literal]
          conclusion := "1993版第8项明列职能。"
          scopeNote := "依原文与修正案重建文本；本项未变，具体适用与结构化Norm另核。" }) oldFunctions,
    .at .amended1999 ⟨89,0⟩ "1" oldText
      (fun source =>
        { source := source, methods := [.literal]
          conclusion := "1999版第8项明列职能。"
          scopeNote := "依原文与修正案重建文本；本项未变，具体适用与结构化Norm另核。" }) oldFunctions,
    .at .amended2004 ⟨89,0⟩ "1" oldText
      (fun source =>
        { source := source, methods := [.literal]
          conclusion := "2004版第8项明列职能。"
          scopeNote := "历史文本见证，具体适用与结构化Norm另核。" }) oldFunctions,
    .at .amended2018 ⟨89,0⟩ "1" "（八）领导和管理民政、公安、司法行政等工作；"
      (fun source =>
        { source := source, methods := [.literal,.historical]
          conclusion := "2018版明列民政、公安、司法行政等工作，不再明列监察。"
          scopeNote := "构造子全集跨版保留监察；未明列事项须另有适用依据，不以等字自行授权。" }) [.leadManageCivilAffairs,.leadManagePublicSecurity,.leadManageJudicialAdministration]
  ] (projectionNames := ["historicalFunctions1982Item8", "", "", "", "historicalFunctions2004Item8", "functionBinding8"])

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
    .at .enacted1982 ⟨89,0⟩ "1" text describe functions,
    .at .amended1988 ⟨89,0⟩ "1" text describe functions,
    .at .amended1993 ⟨89,0⟩ "1" text describe functions,
    .at .amended1999 ⟨89,0⟩ "1" text describe functions,
    .at .amended2004 ⟨89,0⟩ "1" text describe functions,
    .at .amended2018 ⟨89,0⟩ "1" text describe functions
  ] (projectionNames := ["", "", "", "", "", "functionBinding9"])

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
    .at .enacted1982 ⟨89,0⟩ "1" text describe functions,
    .at .amended1988 ⟨89,0⟩ "1" text describe functions,
    .at .amended1993 ⟨89,0⟩ "1" text describe functions,
    .at .amended1999 ⟨89,0⟩ "1" text describe functions,
    .at .amended2004 ⟨89,0⟩ "1" text describe functions,
    .at .amended2018 ⟨89,0⟩ "1" text describe functions
  ] (projectionNames := ["", "", "", "", "", "functionBinding10"])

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
    .at .enacted1982 ⟨89,0⟩ "1" text describe functions,
    .at .amended1988 ⟨89,0⟩ "1" text describe functions,
    .at .amended1993 ⟨89,0⟩ "1" text describe functions,
    .at .amended1999 ⟨89,0⟩ "1" text describe functions,
    .at .amended2004 ⟨89,0⟩ "1" text describe functions,
    .at .amended2018 ⟨89,0⟩ "1" text describe functions
  ] (projectionNames := ["", "", "", "", "", "functionBinding11"])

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
    .at .enacted1982 ⟨89,0⟩ "1" text describe functions,
    .at .amended1988 ⟨89,0⟩ "1" text describe functions,
    .at .amended1993 ⟨89,0⟩ "1" text describe functions,
    .at .amended1999 ⟨89,0⟩ "1" text describe functions,
    .at .amended2004 ⟨89,0⟩ "1" text describe functions,
    .at .amended2018 ⟨89,0⟩ "1" text describe functions
  ] (projectionNames := ["", "", "", "", "", "functionBinding12"])


/-- 实际已绑定的逐项模型集合；不是第二份版别或职权名单。 -/
@[legal_auxiliary "汇集已绑定的十二项实际版本化规则"]
def functionModels : List (Nat × CnLaw.LegalModel.Versioned CnLaw.Semantics.Constitution.Edition (List Function)) :=
  [(1,functionModel1), (2,functionModel2), (3,functionModel3), (4,functionModel4), (5,functionModel5), (6,functionModel6), (7,functionModel7), (8,functionModel8), (9,functionModel9), (10,functionModel10), (11,functionModel11), (12,functionModel12)]

@[legal_auxiliary "版别范围由十二项实际模型派生"]
abbrev Edition := CnLaw.Semantics.Constitution.ScopedEdition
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


@[legal_model] def functionMapping1 : CnLaw.LegalModel.EnumerationMapping functionBinding1 :=
  { entries := [("规定行政措施",[.prescribeMeasures]), ("制定行政法规",[.makeAdministrativeRegulations]), ("发布决定和命令",[.issueDecisions,.issueOrders])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def historicalFunctions1988Item1Mapping : CnLaw.LegalModel.EnumerationMapping functionModel1.case1 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping1 rfl

@[legal_model] def historicalFunctions1993Item1Mapping : CnLaw.LegalModel.EnumerationMapping functionModel1.case2 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping1 rfl

@[legal_model] def historicalFunctions1999Item1Mapping : CnLaw.LegalModel.EnumerationMapping functionModel1.case3 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping1 rfl


@[legal_model] def historicalFunctions1982Item1Mapping : CnLaw.LegalModel.EnumerationMapping functionModel1.case0 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping1 rfl

@[legal_model] def historicalFunctions2004Item1Mapping : CnLaw.LegalModel.EnumerationMapping functionModel1.case4 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping1 rfl


/-- 第89条第1项规定“根据宪法和法律”。具体行为的依据由调用方提供，机关职权归属不能单独证明个案合法。
只有第一项的动作才参与相应依据事实核验；不由行政措施或行政法规名称推断其已取得宪法法律依据。 -/
@[legal_model] def firstItemBasis (actor : OrgId) (action : Function) (basis : FactStatus) :=
  (FactStatus.ofBool (item .amended2018 actor action == some 1)).and basis

@[legal_model] def firstItemBasisBinding : LegalModel (OrgId → Function → FactStatus → FactStatus) :=
  ⟨{ source := functionBinding1.reading.source, methods := [.literal,.systematic]
     conclusion := "明列第一项职权并不替代根据宪法和法律的事实核验。"
     scopeNote := "第89条第一项；配套立法法仅对制定行政法规明确依据，不覆盖所有其他动作。"
     supporting := [⟨⟨⟨.registered "cn_02_035","2023-03-13",⟨72,0⟩,"1"⟩,
       "国务院根据宪法和法律，制定行政法规。"⟩,.companionNorm,"2023年立法法第72条第一款。"⟩]
     externalFacts := ["具体行为的适用法源及依据是否成立。"] }, firstItemBasis⟩

example : firstItemBasis stateCouncilOrgId .makeAdministrativeRegulations .undetermined = .undetermined := by decide

/-! ## 第89条第2项：提出议案 -/


@[legal_model] def functionMapping2 : CnLaw.LegalModel.EnumerationMapping functionBinding2 :=
  { entries := [("向全国人民代表大会或者全国人民代表大会常务委员会提出议案",[.submitBill npcOrgId,.submitBill npcscOrgId])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def historicalFunctions1988Item2Mapping : CnLaw.LegalModel.EnumerationMapping functionModel2.case1 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping2 rfl

@[legal_model] def historicalFunctions1993Item2Mapping : CnLaw.LegalModel.EnumerationMapping functionModel2.case2 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping2 rfl

@[legal_model] def historicalFunctions1999Item2Mapping : CnLaw.LegalModel.EnumerationMapping functionModel2.case3 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping2 rfl


@[legal_model] def historicalFunctions1982Item2Mapping : CnLaw.LegalModel.EnumerationMapping functionModel2.case0 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping2 rfl

@[legal_model] def historicalFunctions2004Item2Mapping : CnLaw.LegalModel.EnumerationMapping functionModel2.case4 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping2 rfl


example : item .amended2018 stateCouncilOrgId (.submitBill stateCouncilOrgId) = none := by decide

/-! ## 第89条第3项：部门职责与全国性行政工作 -/


@[legal_model] def functionMapping3 : CnLaw.LegalModel.EnumerationMapping functionBinding3 :=
  { entries := [("规定各部和各委员会的任务和职责",[.assignMinistryAndCommissionDuties]), ("统一领导各部和各委员会的工作",[.leadMinistriesAndCommissions]),
      ("领导不属于各部和各委员会的全国性的行政工作",[.leadNationalAdministrationOutsideDepartments])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def historicalFunctions1988Item3Mapping : CnLaw.LegalModel.EnumerationMapping functionModel3.case1 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping3 rfl

@[legal_model] def historicalFunctions1993Item3Mapping : CnLaw.LegalModel.EnumerationMapping functionModel3.case2 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping3 rfl

@[legal_model] def historicalFunctions1999Item3Mapping : CnLaw.LegalModel.EnumerationMapping functionModel3.case3 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping3 rfl


@[legal_model] def historicalFunctions1982Item3Mapping : CnLaw.LegalModel.EnumerationMapping functionModel3.case0 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping3 rfl

@[legal_model] def historicalFunctions2004Item3Mapping : CnLaw.LegalModel.EnumerationMapping functionModel3.case4 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping3 rfl


/-! ## 第89条第4项：地方行政机关及职权划分 -/


@[legal_model] def functionMapping4 : CnLaw.LegalModel.EnumerationMapping functionBinding4 :=
  { entries := [("统一领导全国地方各级国家行政机关的工作",[.leadLocalAdministrativeOrgans]), ("规定中央和省、自治区、直辖市的国家行政机关的职权的具体划分",[.divideCentralAndProvincialAdministrativePowers])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def historicalFunctions1988Item4Mapping : CnLaw.LegalModel.EnumerationMapping functionModel4.case1 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping4 rfl

@[legal_model] def historicalFunctions1993Item4Mapping : CnLaw.LegalModel.EnumerationMapping functionModel4.case2 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping4 rfl

@[legal_model] def historicalFunctions1999Item4Mapping : CnLaw.LegalModel.EnumerationMapping functionModel4.case3 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping4 rfl


@[legal_model] def historicalFunctions1982Item4Mapping : CnLaw.LegalModel.EnumerationMapping functionModel4.case0 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping4 rfl

@[legal_model] def historicalFunctions2004Item4Mapping : CnLaw.LegalModel.EnumerationMapping functionModel4.case4 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping4 rfl


/-! ## 第89条第5项：计划与预算 -/


@[legal_model] def functionMapping5 : CnLaw.LegalModel.EnumerationMapping functionBinding5 :=
  { entries := [("编制和执行国民经济和社会发展计划和国家预算",[.prepareDevelopmentPlan,.implementDevelopmentPlan,.prepareBudget,.executeBudget])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def historicalFunctions1988Item5Mapping : CnLaw.LegalModel.EnumerationMapping functionModel5.case1 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping5 rfl

@[legal_model] def historicalFunctions1993Item5Mapping : CnLaw.LegalModel.EnumerationMapping functionModel5.case2 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping5 rfl

@[legal_model] def historicalFunctions1999Item5Mapping : CnLaw.LegalModel.EnumerationMapping functionModel5.case3 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping5 rfl


@[legal_model] def historicalFunctions1982Item5Mapping : CnLaw.LegalModel.EnumerationMapping functionModel5.case0 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping5 rfl

@[legal_model] def historicalFunctions2004Item5Mapping : CnLaw.LegalModel.EnumerationMapping functionModel5.case4 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping5 rfl


/-! ## 第89条第6项：经济、城乡及生态文明 -/


@[legal_model] def functionMapping6 : CnLaw.LegalModel.EnumerationMapping functionBinding6 :=
  { entries := [("经济工作",[.leadAndManageEconomy]), ("城乡建设",[.leadAndManageUrbanRuralConstruction]), ("生态文明建设",[.leadAndManageEcologicalCivilization])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }


example : item .amended2004 stateCouncilOrgId .leadAndManageEcologicalCivilization = none := by decide
example : item .amended2018 stateCouncilOrgId .leadAndManageEcologicalCivilization = some 6 := by decide

/-! ## 第89条第7项：教育等六方面 -/


@[legal_model] def functionMapping7 : CnLaw.LegalModel.EnumerationMapping functionBinding7 :=
  { entries := [("教育",[.leadManageEducation]), ("科学",[.leadManageScience]), ("文化",[.leadManageCulture]), ("卫生",[.leadManageHealth]), ("体育",[.leadManageSports]), ("计划生育",[.leadManageFamilyPlanning])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def historicalFunctions1988Item7Mapping : CnLaw.LegalModel.EnumerationMapping functionModel7.case1 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping7 rfl

@[legal_model] def historicalFunctions1993Item7Mapping : CnLaw.LegalModel.EnumerationMapping functionModel7.case2 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping7 rfl

@[legal_model] def historicalFunctions1999Item7Mapping : CnLaw.LegalModel.EnumerationMapping functionModel7.case3 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping7 rfl


@[legal_model] def historicalFunctions1982Item7Mapping : CnLaw.LegalModel.EnumerationMapping functionModel7.case0 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping7 rfl

@[legal_model] def historicalFunctions2004Item7Mapping : CnLaw.LegalModel.EnumerationMapping functionModel7.case4 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping7 rfl


/-! ## 第89条第8项：民政、公安与司法行政等 -/


@[legal_model] def functionMapping8 : CnLaw.LegalModel.EnumerationMapping functionBinding8 :=
  { entries := [("民政",[.leadManageCivilAffairs]), ("公安",[.leadManagePublicSecurity]), ("司法行政",[.leadManageJudicialAdministration])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }


/-- 第89条第8项明列的工作可直接核对。其他事项须有适用于该版本及事项的依据。 -/
@[legal_model] def eighthItemScope (edition : Edition) (action : Function)
    (applicableBasis : Edition → Function → FactStatus) : FactStatus :=
  if item edition stateCouncilOrgId action == some 8 then .established
  else applicableBasis edition action

@[legal_model] def eighthItemScopeBinding : LegalModel (Function → (Edition → Function → FactStatus) → FactStatus) :=
  ⟨{ source := functionBinding8.reading.source, methods := [.literal,.historical]
     conclusion := "明列的三类工作可以核对；其他工作包括未再明列的监察，须另有适用依据。"
     scopeNote := "2018版第八项，不能由等字作无范围的自授权。"
     externalFacts := ["是否另有适用于该版本与具体事项的依据。"] }, eighthItemScope .amended2018⟩


/-- 两个历史版本保留同一计算与各自第六、八项法源。 -/
@[legal_model] def historicFunctions1982 : LegalModel
    ((OrgId → Function → Option Nat) × (Function → (Edition → Function → FactStatus) → FactStatus)) :=
  ⟨{ source := historicalFunctions1982Item6.reading.source, methods := [.literal,.historical]
     conclusion := "1982版第六项未列生态文明，第八项明列监察；其他事项不能无证扩张。"
     scopeNote := "两处变动分别核对；其他十项也有各版正文的独立绑定和映射，历史 Norm 尚待接入。"
     supporting := [⟨historicalFunctions1982Item8.reading.source,.relatedProvision,"本版第八项。"⟩] },
   (item .enacted1982, eighthItemScope .enacted1982)⟩


@[legal_model] def historicFunctions2004 : LegalModel
    ((OrgId → Function → Option Nat) × (Function → (Edition → Function → FactStatus) → FactStatus)) :=
  ⟨{ source := historicalFunctions2004Item6.reading.source, methods := [.literal,.historical]
     conclusion := "2004版第六项未列生态文明，第八项明列监察；其他事项不能无证扩张。"
     scopeNote := "两处变动分别核对，虽原文同1982版仍保留本版法源；其它十项也有各版绑定。"
     supporting := [⟨historicalFunctions2004Item8.reading.source,.relatedProvision,"本版第八项。"⟩] },
   (item .amended2004, eighthItemScope .amended2004)⟩

example : item .amended2004 stateCouncilOrgId .leadManageSupervision = some 8 := by decide
example : item .amended2018 stateCouncilOrgId .leadManageSupervision = none := by decide
example : eighthItemScope .amended2018 .leadManageSupervision (fun _ _ => .undetermined) = .undetermined := by decide


@[legal_model] def historicalFunctions1982Item6Mapping : CnLaw.LegalModel.EnumerationMapping historicalFunctions1982Item6 :=
  { entries := [("经济工作",[.leadAndManageEconomy]), ("城乡建设",[.leadAndManageUrbanRuralConstruction])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def historicalFunctions1988Item6Mapping : CnLaw.LegalModel.EnumerationMapping functionModel6.case1 :=
  CnLaw.LegalModel.EnumerationMapping.rebind historicalFunctions1982Item6Mapping rfl

@[legal_model] def historicalFunctions1993Item6Mapping : CnLaw.LegalModel.EnumerationMapping functionModel6.case2 :=
  CnLaw.LegalModel.EnumerationMapping.rebind historicalFunctions1982Item6Mapping rfl

@[legal_model] def historicalFunctions1999Item6Mapping : CnLaw.LegalModel.EnumerationMapping functionModel6.case3 :=
  CnLaw.LegalModel.EnumerationMapping.rebind historicalFunctions1982Item6Mapping rfl



@[legal_model] def historicalFunctions1982Item8Mapping : CnLaw.LegalModel.EnumerationMapping historicalFunctions1982Item8 :=
  { entries := [("民政",[.leadManageCivilAffairs]), ("公安",[.leadManagePublicSecurity]), ("司法行政",[.leadManageJudicialAdministration]), ("监察",[.leadManageSupervision])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def historicalFunctions1988Item8Mapping : CnLaw.LegalModel.EnumerationMapping functionModel8.case1 :=
  CnLaw.LegalModel.EnumerationMapping.rebind historicalFunctions1982Item8Mapping rfl

@[legal_model] def historicalFunctions1993Item8Mapping : CnLaw.LegalModel.EnumerationMapping functionModel8.case2 :=
  CnLaw.LegalModel.EnumerationMapping.rebind historicalFunctions1982Item8Mapping rfl

@[legal_model] def historicalFunctions1999Item8Mapping : CnLaw.LegalModel.EnumerationMapping functionModel8.case3 :=
  CnLaw.LegalModel.EnumerationMapping.rebind historicalFunctions1982Item8Mapping rfl



@[legal_model] def historicalFunctions2004Item6Mapping : CnLaw.LegalModel.EnumerationMapping historicalFunctions2004Item6 :=
  { entries := [("经济工作",[.leadAndManageEconomy]), ("城乡建设",[.leadAndManageUrbanRuralConstruction])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }


@[legal_model] def historicalFunctions2004Item8Mapping : CnLaw.LegalModel.EnumerationMapping historicalFunctions2004Item8 :=
  { entries := [("民政",[.leadManageCivilAffairs]), ("公安",[.leadManagePublicSecurity]), ("司法行政",[.leadManageJudicialAdministration]), ("监察",[.leadManageSupervision])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-! ## 第89条第9项：对外事务及条约协定 -/


@[legal_model] def functionMapping9 : CnLaw.LegalModel.EnumerationMapping functionBinding9 :=
  { entries := [("管理对外事务",[.manageForeignAffairs]), ("同外国缔结条约和协定",[.concludeTreatiesWithForeignStates,.concludeAgreementsWithForeignStates])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def historicalFunctions1988Item9Mapping : CnLaw.LegalModel.EnumerationMapping functionModel9.case1 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping9 rfl

@[legal_model] def historicalFunctions1993Item9Mapping : CnLaw.LegalModel.EnumerationMapping functionModel9.case2 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping9 rfl

@[legal_model] def historicalFunctions1999Item9Mapping : CnLaw.LegalModel.EnumerationMapping functionModel9.case3 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping9 rfl


@[legal_model] def historicalFunctions1982Item9Mapping : CnLaw.LegalModel.EnumerationMapping functionModel9.case0 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping9 rfl

@[legal_model] def historicalFunctions2004Item9Mapping : CnLaw.LegalModel.EnumerationMapping functionModel9.case4 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping9 rfl


/-! ## 第89条第10项：国防建设 -/


@[legal_model] def functionMapping10 : CnLaw.LegalModel.EnumerationMapping functionBinding10 :=
  { entries := [("领导和管理国防建设事业",[.leadManageDefenseConstruction])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def historicalFunctions1988Item10Mapping : CnLaw.LegalModel.EnumerationMapping functionModel10.case1 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping10 rfl

@[legal_model] def historicalFunctions1993Item10Mapping : CnLaw.LegalModel.EnumerationMapping functionModel10.case2 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping10 rfl

@[legal_model] def historicalFunctions1999Item10Mapping : CnLaw.LegalModel.EnumerationMapping functionModel10.case3 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping10 rfl


@[legal_model] def historicalFunctions1982Item10Mapping : CnLaw.LegalModel.EnumerationMapping functionModel10.case0 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping10 rfl

@[legal_model] def historicalFunctions2004Item10Mapping : CnLaw.LegalModel.EnumerationMapping functionModel10.case4 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping10 rfl


/-! ## 第89条第11项：民族事务及两类保障 -/


@[legal_model] def functionMapping11 : CnLaw.LegalModel.EnumerationMapping functionBinding11 :=
  { entries := [("领导和管理民族事务",[.leadManageEthnicAffairs]), ("保障少数民族的平等权利",[.safeguardMinorityEquality]), ("民族自治地方的自治权利",[.safeguardRegionalAutonomy])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def historicalFunctions1988Item11Mapping : CnLaw.LegalModel.EnumerationMapping functionModel11.case1 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping11 rfl

@[legal_model] def historicalFunctions1993Item11Mapping : CnLaw.LegalModel.EnumerationMapping functionModel11.case2 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping11 rfl

@[legal_model] def historicalFunctions1999Item11Mapping : CnLaw.LegalModel.EnumerationMapping functionModel11.case3 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping11 rfl


@[legal_model] def historicalFunctions1982Item11Mapping : CnLaw.LegalModel.EnumerationMapping functionModel11.case0 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping11 rfl

@[legal_model] def historicalFunctions2004Item11Mapping : CnLaw.LegalModel.EnumerationMapping functionModel11.case4 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping11 rfl


/-! ## 第89条第12项：华侨、归侨和侨眷权益 -/


@[legal_model] def functionMapping12 : CnLaw.LegalModel.EnumerationMapping functionBinding12 :=
  { entries := [("华侨的正当的权利和利益",[.protectOverseasChineseLegitimateInterests]), ("归侨和侨眷的合法的权利和利益",[.protectReturneeLawfulInterests,.protectRelativesLawfulInterests])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def historicalFunctions1988Item12Mapping : CnLaw.LegalModel.EnumerationMapping functionModel12.case1 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping12 rfl

@[legal_model] def historicalFunctions1993Item12Mapping : CnLaw.LegalModel.EnumerationMapping functionModel12.case2 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping12 rfl

@[legal_model] def historicalFunctions1999Item12Mapping : CnLaw.LegalModel.EnumerationMapping functionModel12.case3 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping12 rfl


@[legal_model] def historicalFunctions1982Item12Mapping : CnLaw.LegalModel.EnumerationMapping functionModel12.case0 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping12 rfl

@[legal_model] def historicalFunctions2004Item12Mapping : CnLaw.LegalModel.EnumerationMapping functionModel12.case4 :=
  CnLaw.LegalModel.EnumerationMapping.rebind functionMapping12 rfl


/-- 已有审核入口复用明确的各项绑定，避免另建第二份法源清单。 -/
@[legal_auxiliary "按零基索引读取已经独立绑定的职权清单，供审核入口使用，不新增权限判断"]
def councilFunctionBinding (i : Nat) : Option (CnLaw.LegalModel (List Function)) :=
  [functionBinding1, functionBinding2, functionBinding3, functionBinding4, functionBinding5, functionBinding6, functionBinding7, functionBinding8, functionBinding9, functionBinding10, functionBinding11, functionBinding12][i]?

/-! ## 共享动作概念的本条解释适配
只提供该法律语境下的动作词义成分，不改变主体、对象、程序及外部事实条件。 -/

@[legal_model] def councilActionConcepts : CnLaw.LegalModel (Function → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk { functionBinding1.reading with supporting := [⟨functionBinding2.reading.source,.relatedProvision,"本版明列职能。"⟩, ⟨functionBinding3.reading.source,.relatedProvision,"本版明列职能。"⟩, ⟨functionBinding4.reading.source,.relatedProvision,"本版明列职能。"⟩, ⟨functionBinding5.reading.source,.relatedProvision,"本版明列职能。"⟩, ⟨functionBinding6.reading.source,.relatedProvision,"本版明列职能。"⟩, ⟨functionBinding7.reading.source,.relatedProvision,"本版明列职能。"⟩, ⟨functionBinding8.reading.source,.relatedProvision,"本版明列职能。"⟩, ⟨functionBinding9.reading.source,.relatedProvision,"本版明列职能。"⟩, ⟨functionBinding10.reading.source,.relatedProvision,"本版明列职能。"⟩, ⟨functionBinding11.reading.source,.relatedProvision,"本版明列职能。"⟩, ⟨functionBinding12.reading.source,.relatedProvision,"本版明列职能。"⟩, ⟨historicalFunctions2004Item8.reading.source,.historicalText,"2004版监察工作。"⟩,
      ⟨historicalFunctions1982Item6.reading.source,.historicalText,"1982版经济、城乡建设职能的动作。"⟩,
      ⟨historicalFunctions1982Item8.reading.source,.historicalText,"1982版民政、公安、司法行政和监察职能的动作。"⟩,
      ⟨historicalFunctions2004Item6.reading.source,.historicalText,"2004版经济、城乡建设职能的动作。"⟩] }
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

end CnLaw.Semantics.Constitution.CouncilFunctions
