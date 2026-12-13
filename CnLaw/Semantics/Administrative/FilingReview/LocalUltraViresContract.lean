import CnLaw.Kernel.Fault
import CnLaw.Semantics.Constitutional.Legislation.LocalLegislation
import CnLaw.Semantics.Constitutional.Legislation.Supervision
import CnLaw.Semantics.Constitutional.Legislation.RecordReview
import CnLaw.Semantics.Administrative.VehicleRegistration.WheelchairRegistration

/-!
# 地方规范性文件与地方法规越权备案审查契约（Local Ultra-Vires Filing-Review Contract）

基于现行有效上位法原文建立纯内核可复用备案审查契约，与仓内既有的
`CnLaw.Semantics.Legislation.LocalLegislation`、`Supervision`、`RecordReview` 及
`CnLaw.Semantics.WheelchairRegistration` 协同衔接（零重复建模）：

1. **《中华人民共和国立法法》**（2023 年 3 月 13 日修正，2023 年 3 月 15 日施行，见 `corpus/legislation_law.md`）：
   - 第 80–82 条：省级与设区的市地方性法规立法权限、不抵触原则、第 11 条绝对法律保留及国家立法生效后抵触条款失效；
   - 第 88 条：地方性法规公布程序（设区的市、自治州地方性法规及自治条例/单行条例须报经批准后公布）；
   - 第 93 条第 6 款：地方政府规章没有法律、行政法规、地方性法规依据，不得设定减损公民、法人和其他组织权利或者增加其义务的规范；
   - 第 99 条：法律效力高于行政法规、地方性法规、规章；行政法规效力高于地方性法规、规章；
   - 第 107–108 条：改变或撤销事由及全国人大常委会、国务院、本级人大常委会等机关监督权限；
   - 第 109–110 条：公布后 30 日内备案及国家机关审查要求 / 公民社会组织书面审查建议分流。
2. **《中华人民共和国行政处罚法》**（2021 年 1 月 22 日修订，2021 年 7 月 15 日施行，见 `corpus/administrative_penalty_law/第009条.md`、`第012条.md`–`第014条.md`）：
   - 第 9 条、第 12 条：地方性法规不得设定限制人身自由、吊销营业执照的行政处罚；上位法已有规定时须在行为、种类和幅度范围内具体化；补充设定处罚须履行听证/论证、书面说明与备案说明程序；
   - 第 13 条（国务院部门规章）与第 14 条（地方政府规章）：上位法未规定时仅可设定警告、通报批评或限额内罚款（地方政府规章罚款限额由省级人大常委会规定）。
3. **《中华人民共和国行政许可法》**（2019 年 4 月 23 日修正施行，见 `CnLawNational/S/Administrative/S043.lean`）：
   - 第 15、17 条：设区的市级政府规章、国务院部门规章及其他规范性文件一律不得创设行政许可；省级政府规章仅可在尚无上位法律、行政法规和地方性法规时设定最长 1 年（12 个月）临时性许可；地方性法规和省级政府规章一律不得设定国家统一确定的资格资质许可、企业设立登记及其前置许可，不得限制外地个人/企业本地经营服务或外地商品进入本地市场。
4. **全国法定最低底线与户籍准入门槛核验（衔接议题 `#245`）**：
   - 核验地方规定是否压低上位法强制性最低保障底线（如《女职工劳动保护特别规定》第 7 条 98 天国家产假底线）；
   - 接入 `CnLaw.Semantics.WheelchairRegistration` 核验北京公开办事指南的“本市户籍”筛选条件与杭州 2026 年修订后“住所地 + 居住凭证”路径，将“合法地方政策差异（`constructiveLeave`）”“事实/依据待核（`interpretiveGap`）”与“疑似越权冲突触发备案审查（`legislativeDefect`）”严格三分。

本模块仅就已核实并输入的规范要素作出逻辑体检与审查路径映射，不替代全国人大常委会法工委或司法机关对具体文件的实体裁断。
-/

namespace CnLaw.Semantics.Administrative.FilingReview.LocalUltraViresContract

open CnLaw
open CnLaw.Semantics.Legislation
open CnLaw.Semantics.Legislation.LocalLegislation
open CnLaw.Semantics.Legislation.Supervision
open CnLaw.Semantics.Legislation.RecordReview
open CnLaw.Semantics.WheelchairRegistration

/-! ## 一、规范载体与行政处罚/许可原语（按上位法限定作用域） -/

/-- 受备案审查或合法性体检的规范类型（严格区分地方性法规、省级规章、设区的市规章与部门规章）。 -/
inductive ReviewedInstrument where
  | provincialLocalRegulation
  | cityLocalRegulation
  | provincialGovRule
  | cityGovRule
  | departmentalRule
  | localNormativeOrGuide
  deriving DecidableEq, Repr, Inhabited

/-- 映射到《立法法》第 99、107、108 条的规范位阶载体（规范性文件/指南单列 `none`）。 -/
def toLegislationKind : ReviewedInstrument → Option Legislation.Kind
  | .provincialLocalRegulation | .cityLocalRegulation => some .localRegulation
  | .provincialGovRule | .cityGovRule => some .localGovernmentRule
  | .departmentalRule => some .departmentalRule
  | .localNormativeOrGuide => none

/-- 映射到《立法法》第 110 条备案审查客体。 -/
def toRecordReviewInstrument : ReviewedInstrument → RecordReview.Instrument
  | .provincialLocalRegulation | .cityLocalRegulation => .localRegulation
  | .provincialGovRule => .provincialGovRule
  | .cityGovRule => .otherLocalGovRule
  | .departmentalRule => .departmentalRule
  | .localNormativeOrGuide => .otherNormativeDocument

/-- 《行政处罚法》第 9 条行政处罚种类（将吊销营业执照与普通许可证件单列，以精确刻画第 12 条第 1 款）。 -/
inductive PenaltyKind where
  | warningOrCriticism
  | fine
  | confiscation
  | suspendLicenseOrDowngrade
  | revokeOtherPermit
  | revokeBusinessLicense
  | businessOrPracticeRestriction
  | restrictPersonalFreedom
  | otherByLawOrAdminReg
  deriving DecidableEq, Repr, Inhabited

/-- 上位法处罚设定情形（金额单位统一为整数“分”）。 -/
structure UpperPenaltyFrame where
  upperAlreadyPrescribes : Bool
  allowedKinds : List PenaltyKind
  upperFineMinFen : Nat
  upperFineMaxFen : Nat
  /-- 规章在无上位法时设定罚款的法定限额（第 13 条由国务院规定；第 14 条由省级人大常委会规定）。 -/
  ruleFineCapFen : Option Nat
  deriving DecidableEq, Repr, Inhabited

/-- 地方规范或规章拟设定的行政处罚条款。 -/
structure LocalPenaltyClause where
  kind : PenaltyKind
  behaviorWithinUpper : Bool
  localFineMinFen : Nat
  localFineMaxFen : Nat
  /-- 第 12 条第 3 款：地方性法规补充设定处罚时，已履行听证/论证会、向制定机关书面说明及备案说明。 -/
  supplementalProcedureOk : Bool
  deriving DecidableEq, Repr, Inhabited

/-- 《行政许可法》第 15 条地方行政许可审查输入。 -/
structure LocalLicensingClause where
  createsNewLicense : Bool
  upperLawOrAdminExists : Bool
  /-- 第 15 条第 1 款：省级政府规章设定临时性许可还须尚无地方性法规。 -/
  upperLocalRegExists : Bool := false
  /-- 省级规章设定临时性许可已实施月数（第 15 条第 1 款：满一年须提请制定地方性法规）。 -/
  temporaryMonthsElapsed : Nat
  /-- 是否属于应当由国家统一确定的资格、资质许可（第 15 条第 2 款）。 -/
  nationalUnifiedQualification : Bool
  /-- 是否属于企业或者其他组织设立登记及其前置性行政许可（第 15 条第 2 款）。 -/
  enterpriseEstablishmentOrPreApproval : Bool
  /-- 是否限制其他地区的个人或企业到本地从事生产经营和提供服务（第 15 条第 2 款）。 -/
  restrictsNonLocalOperators : Bool
  /-- 是否限制其他地区的商品进入本地市场（第 15 条第 2 款）。 -/
  restrictsNonLocalGoods : Bool
  deriving DecidableEq, Repr, Inhabited

/-- 上位法强制最低保障底线核验（如全国 98 天基础产假、最低工资法定保障等）。 -/
structure StatutoryFloorClause where
  nationalFloorValue : Nat
  localSpecifiedValue : Nat
  deriving DecidableEq, Repr, Inhabited

/-- 权利义务减损与户籍准入门槛核验（《立法法》第 93 条第 6 款及 2025 年法工委备案审查报告户籍限制审查维度）。 -/
structure RightsAndHukouClause where
  reducesRightsOrAddsObligations : Bool
  hasUpperStatutoryBasis : Bool
  /-- 仅以本地户籍排除同住所、同实体条件合格常住居民的准入门槛。 -/
  addsHukouOnlyBarrier : Bool
  /-- 上位法律或行政法规是否明文授权该项户籍门槛。 -/
  hukouExplicitlyAuthorizedByUpperLaw : Bool
  deriving DecidableEq, Repr, Inhabited

/-- 地方规范性条款综合备案审查输入。 -/
structure LocalReviewInput where
  instrument : ReviewedInstrument
  /-- 条文及版本事实是否已核实完整（Fail-Closed：未核实绝不静默判为合规）。 -/
  factsVerified : Bool
  /-- 地方性法规立法权限要素（`LocalLegislation.LocalFacts`）；非地方性法规可为 `none`。 -/
  localLegislationFacts : Option LocalFacts := none
  /-- 设区的市地方性法规是否已经省级人大常委会批准（《立法法》第 81、88 条）。 -/
  cityRegulationApproved : Bool := true
  /-- 是否存在先制地方性法规在上位国家法生效后与之抵触的情形（第 82 条第 2 款）。 -/
  firstMoverDisplacedByNational : Bool := false
  /-- 行政处罚设定核验（如涉及）。 -/
  penaltyCheck : Option (UpperPenaltyFrame × LocalPenaltyClause) := none
  /-- 行政许可设定核验（如涉及）。 -/
  licensingCheck : Option LocalLicensingClause := none
  /-- 全国法定最低底线核验（如涉及）。 -/
  floorCheck : Option StatutoryFloorClause := none
  /-- 减损权利/增加义务与户籍准入门槛核验（如涉及）。 -/
  rightsAndHukouCheck : Option RightsAndHukouClause := none

/-! ## 二、越权冲突类型与逐项检查函数 -/

/-- 备案审查检出的具体越权或程序瑕疵类型。 -/
inductive UltraViresDefect where
  | exceedsLocalCompetence          -- 《立法法》第 80–82 条：超越地方立法权限或侵及第 11 条保留事项
  | unapprovedCityRegulation        -- 《立法法》第 81、88 条：设区的市地方性法规未经省级人大常委会批准
  | displacedByUpperNationalLaw     -- 《立法法》第 82 条第 2 款、第 99 条：上位国家法生效后抵触条款失效
  | prohibitedLocalPenaltyKind      -- 《行政处罚法》第 12 条第 1 款：地方性法规设定限制人身自由或吊销营业执照
  | exceedsUpperPenaltyBounds       -- 《行政处罚法》第 12–14 条：超出上位法处罚行为、种类或罚款幅度
  | missingSupplementalPenaltyProc  -- 《行政处罚法》第 12 条第 3 款：补充设定处罚未履行听证论证及说明程序
  | prohibitedRulePenaltyKind       -- 《行政处罚法》第 13–14 条：规章在无上位法时创设警告/通报批评/罚款以外处罚
  | exceedsRuleFineCap              -- 《行政处罚法》第 13–14 条：规章罚款超出国务院或省级人大常委会限额
  | unauthorizedLicenseCreator      -- 《行政许可法》第 15、17 条：无创设权载体（市级规章/部门规章/规范性文件）创设行政许可
  | temporaryLicenseExceedsOneYear  -- 《行政许可法》第 15 条第 1 款：省级规章临时性许可实施满一年未提请立法
  | prohibitedLocalLicenseScope     -- 《行政许可法》第 15 条第 2 款：国家统一资格资质/企业设立前置/地方保护许可
  | loweredNationalFloor            -- 《立法法》第 99、107 条：下位法压低上位法强制最低权益底线
  | unbackedRightsRestriction       -- 《立法法》第 91、93 条：规章或规范性文件无上位法依据减损权利或增加义务
  | hukouAccessBarrier              -- 无上位法授权仅以本地户籍排除同住所、同实体条件常住居民
  deriving DecidableEq, Repr, Inhabited

/-- 地方性法规在《行政处罚法》第 12 条第 1 款下是否允许该处罚种类。 -/
def localRegPenaltyKindAllowed : PenaltyKind → Bool
  | .restrictPersonalFreedom | .revokeBusinessLicense => false
  | _ => true

/-- 部门规章/地方政府规章在无上位法时（第 13 条第 2 款、第 14 条第 2 款）允许创设的处罚种类。 -/
def ruleNewPenaltyKindAllowed : PenaltyKind → Bool
  | .warningOrCriticism | .fine => true
  | _ => false

/-- 检查行政处罚设定是否越权（《行政处罚法》第 12、13、14 条）。 -/
def checkPenaltyClause (inst : ReviewedInstrument) (upper : UpperPenaltyFrame)
    (clause : LocalPenaltyClause) : List UltraViresDefect :=
  let fineBoundsInvalid :=
    clause.kind == .fine &&
    (clause.localFineMaxFen < clause.localFineMinFen ||
     clause.localFineMinFen < upper.upperFineMinFen ||
     upper.upperFineMaxFen < clause.localFineMaxFen)
  match inst with
  | .provincialLocalRegulation | .cityLocalRegulation =>
      let d1 := if !localRegPenaltyKindAllowed clause.kind then [.prohibitedLocalPenaltyKind] else []
      if upper.upperAlreadyPrescribes then
        let outOfUpper :=
          !clause.behaviorWithinUpper ||
          !upper.allowedKinds.contains clause.kind ||
          fineBoundsInvalid
        d1 ++ (if outOfUpper then [.exceedsUpperPenaltyBounds] else [])
      else
        let d2 := if !clause.supplementalProcedureOk then [.missingSupplementalPenaltyProc] else []
        d1 ++ d2
  | .provincialGovRule | .cityGovRule | .departmentalRule =>
      if upper.upperAlreadyPrescribes then
        let outOfUpper :=
          !clause.behaviorWithinUpper ||
          !upper.allowedKinds.contains clause.kind ||
          fineBoundsInvalid
        if outOfUpper then [.exceedsUpperPenaltyBounds] else []
      else
        let d1 := if !ruleNewPenaltyKindAllowed clause.kind then [.prohibitedRulePenaltyKind] else []
        let d2 :=
          if clause.kind == .fine then
            match upper.ruleFineCapFen with
            | none => [.exceedsRuleFineCap]
            | some cap =>
                if clause.localFineMaxFen < clause.localFineMinFen || cap < clause.localFineMaxFen then
                  [.exceedsRuleFineCap]
                else []
          else []
        d1 ++ d2
  | .localNormativeOrGuide =>
      [.unbackedRightsRestriction]

/-- 检查行政许可设定是否越权（《行政许可法》第 15 条）。 -/
def checkLicensingClause (inst : ReviewedInstrument) (c : LocalLicensingClause) :
    List UltraViresDefect :=
  let prohibitedScope :=
    c.nationalUnifiedQualification ||
    c.enterpriseEstablishmentOrPreApproval ||
    c.restrictsNonLocalOperators ||
    c.restrictsNonLocalGoods
  let dScope := if prohibitedScope then [.prohibitedLocalLicenseScope] else []
  if !c.createsNewLicense then
    dScope
  else
    match inst with
    | .provincialLocalRegulation | .cityLocalRegulation =>
        let dUpper := if c.upperLawOrAdminExists then [.exceedsLocalCompetence] else []
        dUpper ++ dScope
    | .provincialGovRule =>
        let dUpper :=
          if c.upperLawOrAdminExists || c.upperLocalRegExists then [.exceedsLocalCompetence] else []
        let dTemp := if 12 < c.temporaryMonthsElapsed then [.temporaryLicenseExceedsOneYear] else []
        dUpper ++ dTemp ++ dScope
    | .cityGovRule | .departmentalRule | .localNormativeOrGuide =>
        [.unauthorizedLicenseCreator] ++ dScope

/-- 检查是否压低全国法定最低底线（《立法法》第 99 条、第 107 条第 2 项）。 -/
def checkFloorClause (c : StatutoryFloorClause) : List UltraViresDefect :=
  if c.localSpecifiedValue < c.nationalFloorValue then [.loweredNationalFloor] else []

/-- 检查是否无上位法依据减损权利/增加义务，或增设不合理本地户籍准入门槛。 -/
def checkRightsAndHukouClause (inst : ReviewedInstrument) (c : RightsAndHukouClause) :
    List UltraViresDefect :=
  let isRuleOrGuide := match inst with
    | .provincialGovRule | .cityGovRule | .departmentalRule | .localNormativeOrGuide => true
    | .provincialLocalRegulation | .cityLocalRegulation => false
  let d1 :=
    if isRuleOrGuide && c.reducesRightsOrAddsObligations && !c.hasUpperStatutoryBasis then
      [.unbackedRightsRestriction]
    else []
  let d2 :=
    if c.addsHukouOnlyBarrier && !c.hukouExplicitlyAuthorizedByUpperLaw then
      [.hukouAccessBarrier]
    else []
  d1 ++ d2

/-- 汇总检查全部越权及程序瑕疵清单。 -/
def collectDefects (input : LocalReviewInput) : List UltraViresDefect :=
  let dComp :=
    match input.instrument, input.localLegislationFacts with
    | .provincialLocalRegulation, some f =>
        if ordinaryLocalCompetence .province f then [] else [.exceedsLocalCompetence]
    | .cityLocalRegulation, some f =>
        if ordinaryLocalCompetence .city f then [] else [.exceedsLocalCompetence]
    | _, _ => []
  let dApprove :=
    match input.instrument with
    | .cityLocalRegulation =>
        match LocalLegislation.announcement .cityOrPrefecture input.cityRegulationApproved with
        | none => [.unapprovedCityRegulation]
        | some _ => []
    | _ => []
  let dDisplace :=
    if input.firstMoverDisplacedByNational then [.displacedByUpperNationalLaw] else []
  let dPen :=
    match input.penaltyCheck with
    | none => []
    | some (u, c) => checkPenaltyClause input.instrument u c
  let dLic :=
    match input.licensingCheck with
    | none => []
    | some c => checkLicensingClause input.instrument c
  let dFloor :=
    match input.floorCheck with
    | none => []
    | some c => checkFloorClause c
  let dRights :=
    match input.rightsAndHukouCheck with
    | none => []
    | some c => checkRightsAndHukouClause input.instrument c
  dComp ++ dApprove ++ dDisplace ++ dPen ++ dLic ++ dFloor ++ dRights

/-! ## 三、备案审查结论、三类定性与监督机关映射 -/

/-- 备案审查综合结论状态。 -/
inductive FilingReviewStatus where
  | pendingVerification
  | lawfulLocalDiversity
  | ultraViresConflict (defects : List UltraViresDefect)
  deriving DecidableEq, Repr

/-- 对应《立法法》第 108 条的法定监督主体与纠正权限指引。 -/
structure SupervisoryRoute where
  supervisor : Supervision.Supervisor
  target : Supervision.Target
  remedy : Supervision.Remedy
  deriving DecidableEq, Repr

/-- 按规范载体返回《立法法》第 108 条典型监督纠错路径（规范性文件交由备案审查机关转交制定机关/上级政府处理，故为 `none`）。 -/
def statutorySupervisoryRoute : ReviewedInstrument → Option SupervisoryRoute
  | .provincialLocalRegulation | .cityLocalRegulation =>
      some ⟨.npcStanding, .localRegulation, .annulText⟩
  | .provincialGovRule =>
      some ⟨.stateCouncil, .localGovRule, .annulText⟩
  | .cityGovRule =>
      some ⟨.provincialOrRegionalGovernment, .ruleOfNextLowerGovernment, .annulText⟩
  | .departmentalRule =>
      some ⟨.stateCouncil, .departmentalRule, .annulText⟩
  | .localNormativeOrGuide => none

/-- 完整评估结果：将结论状态、法学三类定性（`LegalTaxonomy`）与监督路径显性分离。 -/
structure FilingReviewAssessment where
  status : FilingReviewStatus
  taxonomy : LegalTaxonomy
  supervisoryRoute : Option SupervisoryRoute
  deriving DecidableEq, Repr

/-- 备案审查主契约函数（Fail-Closed：事实未核实时归入 `pendingVerification` 与 `interpretiveGap`）。 -/
def evaluateFilingReview (input : LocalReviewInput) : FilingReviewAssessment :=
  if !input.factsVerified then
    ⟨.pendingVerification, .interpretiveGap, none⟩
  else
    let defects := collectDefects input
    if defects.isEmpty then
      ⟨.lawfulLocalDiversity, .constructiveLeave, none⟩
    else
      ⟨.ultraViresConflict defects, .legislativeDefect, statutorySupervisoryRoute input.instrument⟩

/-! ## 四、核心全称性质与边界定理 -/

/-- 《行政处罚法》第 12 条第 1 款：地方性法规无论省级或市级，一律不得设定限制人身自由或吊销营业执照。 -/
theorem local_reg_never_permits_freedom_or_business_license
    (upper : UpperPenaltyFrame) (clause : LocalPenaltyClause) :
    UltraViresDefect.prohibitedLocalPenaltyKind ∈
      checkPenaltyClause .provincialLocalRegulation upper { clause with kind := .restrictPersonalFreedom } ∧
    UltraViresDefect.prohibitedLocalPenaltyKind ∈
      checkPenaltyClause .provincialLocalRegulation upper { clause with kind := .revokeBusinessLicense } ∧
    UltraViresDefect.prohibitedLocalPenaltyKind ∈
      checkPenaltyClause .cityLocalRegulation upper { clause with kind := .restrictPersonalFreedom } ∧
    UltraViresDefect.prohibitedLocalPenaltyKind ∈
      checkPenaltyClause .cityLocalRegulation upper { clause with kind := .revokeBusinessLicense } := by
  cases h : upper.upperAlreadyPrescribes <;>
    simp [checkPenaltyClause, localRegPenaltyKindAllowed, h]

/-- 《行政处罚法》第 12 条第 2 款：上位法已有处罚规定时，地方性法规提高罚款上限、压低罚款下限、
倒置区间、增设未列处罚种类或越出违法行为范围，均触发越权。 -/
theorem local_reg_exceeding_upper_penalty_bounds_flagged
    (upper : UpperPenaltyFrame) (clause : LocalPenaltyClause)
    (hUpper : upper.upperAlreadyPrescribes = true)
    (hBad : clause.behaviorWithinUpper = false ∨
            upper.allowedKinds.contains clause.kind = false ∨
            (clause.kind = .fine ∧
              (clause.localFineMaxFen < clause.localFineMinFen ∨
               clause.localFineMinFen < upper.upperFineMinFen ∨
               upper.upperFineMaxFen < clause.localFineMaxFen))) :
    UltraViresDefect.exceedsUpperPenaltyBounds ∈
      checkPenaltyClause .provincialLocalRegulation upper clause := by
  rcases hBad with hBeh | hKindList | ⟨hFine, hRange⟩
  · simp [checkPenaltyClause, hUpper, hBeh]
  · simp [checkPenaltyClause, hUpper]
    exact Or.inl (Or.inr (by simpa using hKindList))
  · rcases hRange with h | h | h <;>
      simp [checkPenaltyClause, localRegPenaltyKindAllowed, hUpper, hFine, h]

/-- 《行政处罚法》第 12 条第 3 款：地方性法规补充设定处罚未履行听证论证与说明程序，必被检出。 -/
theorem local_reg_supplemental_penalty_requires_procedure
    (upper : UpperPenaltyFrame) (clause : LocalPenaltyClause)
    (hNoUpper : upper.upperAlreadyPrescribes = false)
    (hNoProc : clause.supplementalProcedureOk = false) :
    UltraViresDefect.missingSupplementalPenaltyProc ∈
      checkPenaltyClause .provincialLocalRegulation upper clause ∧
    UltraViresDefect.missingSupplementalPenaltyProc ∈
      checkPenaltyClause .cityLocalRegulation upper clause := by
  simp [checkPenaltyClause, hNoUpper, hNoProc]

/-- 《行政处罚法》第 13–14 条：上位法未作规定时，规章只能设定警告、通报批评或限额内罚款，
不得设定没收、吊销许可证件、限制开展生产经营或限制人身自由。 -/
theorem rules_without_upper_law_reject_heavy_penalties
    (upper : UpperPenaltyFrame) (clause : LocalPenaltyClause)
    (hNoUpper : upper.upperAlreadyPrescribes = false)
    (hk : clause.kind = .confiscation ∨ clause.kind = .revokeOtherPermit ∨
          clause.kind = .revokeBusinessLicense ∨ clause.kind = .businessOrPracticeRestriction ∨
          clause.kind = .restrictPersonalFreedom) :
    UltraViresDefect.prohibitedRulePenaltyKind ∈ checkPenaltyClause .departmentalRule upper clause ∧
    UltraViresDefect.prohibitedRulePenaltyKind ∈ checkPenaltyClause .provincialGovRule upper clause ∧
    UltraViresDefect.prohibitedRulePenaltyKind ∈ checkPenaltyClause .cityGovRule upper clause := by
  rcases hk with h | h | h | h | h <;>
    simp [checkPenaltyClause, ruleNewPenaltyKindAllowed, hNoUpper, h]

/-- 《行政处罚法》第 14 条第 2 款：地方政府规章罚款上限超过省级人大常委会限额，必触发限额越权。 -/
theorem local_gov_rule_fine_over_cap_flagged
    (upper : UpperPenaltyFrame) (clause : LocalPenaltyClause) (cap : Nat)
    (hNoUpper : upper.upperAlreadyPrescribes = false)
    (hCap : upper.ruleFineCapFen = some cap)
    (hKind : clause.kind = .fine)
    (hOver : cap < clause.localFineMaxFen) :
    UltraViresDefect.exceedsRuleFineCap ∈ checkPenaltyClause .provincialGovRule upper clause ∧
    UltraViresDefect.exceedsRuleFineCap ∈ checkPenaltyClause .cityGovRule upper clause := by
  simp [checkPenaltyClause, ruleNewPenaltyKindAllowed, hNoUpper, hCap, hKind, hOver]

/-- 《行政许可法》第 15 条第 2 款：四类禁设许可情形（国家统一资格资质、企业设立前置、
限制外地个人企业经营、限制外地商品进入）对一切地方载体均触发越权。 -/
theorem licensing_art15_prohibited_scope_always_flagged
    (inst : ReviewedInstrument) (c : LocalLicensingClause)
    (hBad : c.nationalUnifiedQualification = true ∨
            c.enterpriseEstablishmentOrPreApproval = true ∨
            c.restrictsNonLocalOperators = true ∨
            c.restrictsNonLocalGoods = true) :
    UltraViresDefect.prohibitedLocalLicenseScope ∈ checkLicensingClause inst c := by
  have hp : (c.nationalUnifiedQualification || c.enterpriseEstablishmentOrPreApproval ||
      c.restrictsNonLocalOperators || c.restrictsNonLocalGoods) = true := by
    rcases hBad with h | h | h | h <;> simp [h]
  cases hNew : c.createsNewLicense
  · simp [checkLicensingClause, hp, hNew]
  · cases inst <;> simp [checkLicensingClause, hp, hNew]

/-- 《行政许可法》第 15 条第 1 款、第 17 条：省级政府规章临时性许可须在尚无上位法律、行政法规及地方性法规时设立，
满一年（12 个月）为精确边界；设区的市规章与部门规章均无权创设行政许可。 -/
theorem licensing_temporary_one_year_and_city_rule_boundary :
    let base : LocalLicensingClause :=
      { createsNewLicense := true
        upperLawOrAdminExists := false
        upperLocalRegExists := false
        temporaryMonthsElapsed := 12
        nationalUnifiedQualification := false
        enterpriseEstablishmentOrPreApproval := false
        restrictsNonLocalOperators := false
        restrictsNonLocalGoods := false }
    checkLicensingClause .provincialGovRule base = [] ∧
    checkLicensingClause .provincialGovRule { base with temporaryMonthsElapsed := 13 } =
      [.temporaryLicenseExceedsOneYear] ∧
    checkLicensingClause .provincialGovRule { base with upperLocalRegExists := true } =
      [.exceedsLocalCompetence] ∧
    checkLicensingClause .cityGovRule { base with temporaryMonthsElapsed := 1 } =
      [.unauthorizedLicenseCreator] ∧
    checkLicensingClause .departmentalRule { base with temporaryMonthsElapsed := 1 } =
      [.unauthorizedLicenseCreator] := by
  decide

/-- 《立法法》第 99、107 条：地方标准低于全国法定最低底线的充要条件。 -/
theorem floor_regression_iff (c : StatutoryFloorClause) :
    UltraViresDefect.loweredNationalFloor ∈ checkFloorClause c ↔
      c.localSpecifiedValue < c.nationalFloorValue := by
  unfold checkFloorClause
  split <;> simp_all

/-- 《立法法》第 93 条第 6 款：地方政府规章无上位法依据减损公民权利或增加义务必被拦截。 -/
theorem local_gov_rule_unbacked_burden_flagged (c : RightsAndHukouClause)
    (hRed : c.reducesRightsOrAddsObligations = true)
    (hNoBasis : c.hasUpperStatutoryBasis = false) :
    UltraViresDefect.unbackedRightsRestriction ∈ checkRightsAndHukouClause .provincialGovRule c ∧
    UltraViresDefect.unbackedRightsRestriction ∈ checkRightsAndHukouClause .cityGovRule c := by
  simp [checkRightsAndHukouClause, hRed, hNoBasis]

/-- 《立法法》第 11、80–82 条衔接：无论省级或设区的市地方性法规，只要侵入第 11 条绝对法律保留事项，
即被 `LocalLegislation.ordinaryLocalCompetence` 与备案审查契约双重拦截。 -/
theorem art11_reserved_matter_always_triggers_ultra_vires
    (f : LocalFacts) (hRes : f.art11Reserved = true) :
    let pIn : LocalReviewInput :=
      { instrument := .provincialLocalRegulation
        factsVerified := true
        localLegislationFacts := some f }
    let cIn : LocalReviewInput :=
      { instrument := .cityLocalRegulation
        factsVerified := true
        localLegislationFacts := some f }
    UltraViresDefect.exceedsLocalCompetence ∈ collectDefects pIn ∧
    UltraViresDefect.exceedsLocalCompetence ∈ collectDefects cIn ∧
    (evaluateFilingReview pIn).taxonomy = .legislativeDefect ∧
    (evaluateFilingReview cIn).taxonomy = .legislativeDefect := by
  have hp : ordinaryLocalCompetence .province f = false := by
    simp [ordinaryLocalCompetence, hRes]
  have hc : ordinaryLocalCompetence .city f = false := by
    simp [ordinaryLocalCompetence, hRes]
  simp [collectDefects, evaluateFilingReview, hp, hc]

/-- 《立法法》第 82 条第 2 款衔接：先制地方性法规在上位国家法生效前仍不构成生效抵触，
自上位法生效当日（`day = nationalEffectiveDay`）起即失效并触发备案审查缺陷。 -/
theorem first_mover_displacement_boundary_bridge (effectiveDay : Nat) :
    let beforeDisplaced := localProvisionDisplaced true true (effectiveDay + 1) effectiveDay
    let onDayDisplaced := localProvisionDisplaced true true (effectiveDay + 1) (effectiveDay + 1)
    let inputBefore : LocalReviewInput :=
      { instrument := .provincialLocalRegulation
        factsVerified := true
        firstMoverDisplacedByNational := beforeDisplaced }
    let inputOnDay : LocalReviewInput :=
      { instrument := .provincialLocalRegulation
        factsVerified := true
        firstMoverDisplacedByNational := onDayDisplaced }
    beforeDisplaced = false ∧
    onDayDisplaced = true ∧
    evaluateFilingReview inputBefore = ⟨.lawfulLocalDiversity, .constructiveLeave, none⟩ ∧
    evaluateFilingReview inputOnDay =
      ⟨.ultraViresConflict [.displacedByUpperNationalLaw], .legislativeDefect,
        some ⟨.npcStanding, .localRegulation, .annulText⟩⟩ := by
  have h1 : localProvisionDisplaced true true (effectiveDay + 1) effectiveDay = false :=
    (LocalLegislation.displacement_boundary effectiveDay).1
  have h2 : localProvisionDisplaced true true (effectiveDay + 1) (effectiveDay + 1) = true :=
    (LocalLegislation.displacement_boundary effectiveDay).2.1
  simp [h1, h2, evaluateFilingReview, collectDefects, statutorySupervisoryRoute]

/-- 《立法法》第 88 条衔接：设区的市地方性法规未经批准即公布时，`LocalLegislation.announcement` 为 `none`
且备案审查契约同步检出 `unapprovedCityRegulation`。 -/
theorem unapproved_city_regulation_flagged (input : LocalReviewInput)
    (hCity : input.instrument = .cityLocalRegulation)
    (hUnapproved : input.cityRegulationApproved = false) :
    LocalLegislation.announcement .cityOrPrefecture input.cityRegulationApproved = none ∧
    UltraViresDefect.unapprovedCityRegulation ∈ collectDefects input := by
  constructor
  · simp [LocalLegislation.announcement, hUnapproved]
  · simp [collectDefects, hCity, hUnapproved, LocalLegislation.announcement]

/-- 备案审查结论与三类定性（`LegalTaxonomy`）的严格三分与 Fail-Closed 不变式
（契约架构守恒性质，不作为新增全国漏洞入库）：
事实未核实绝不放行，检出任意瑕疵归入越权瑕疵分类，零瑕疵且已核实归入合法地方政策差异分类。 -/
theorem assessment_taxonomy_partition (input : LocalReviewInput) :
    (input.factsVerified = false →
      evaluateFilingReview input = ⟨.pendingVerification, .interpretiveGap, none⟩) ∧
    (input.factsVerified = true → collectDefects input = [] →
      evaluateFilingReview input = ⟨.lawfulLocalDiversity, .constructiveLeave, none⟩) ∧
    (input.factsVerified = true → collectDefects input ≠ [] →
      evaluateFilingReview input =
        ⟨.ultraViresConflict (collectDefects input), .legislativeDefect,
          statutorySupervisoryRoute input.instrument⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    simp [evaluateFilingReview, h]
  · intro hv hd
    simp [evaluateFilingReview, hv, hd]
  · intro hv hd
    have hne : (collectDefects input).isEmpty = false := by
      cases h : collectDefects input with
      | nil => exact False.elim (hd h)
      | cons _ _ => rfl
    simp [evaluateFilingReview, hv, hne]

/-- 衔接《立法法》第 99–100 条位阶关系与第 108 条监督权限：
法律、行政法规位阶高于地方性法规与规章；对不适当的地方政府规章，国务院与本级人大常委会分别享有
法定改变/撤销或撤销权。 -/
theorem hierarchy_art99_and_rule_supervision_bridge :
    Legislation.higher .law .localRegulation false false = true ∧
    Legislation.higher .administrativeRegulation .localRegulation false false = true ∧
    Legislation.higher .law .localGovernmentRule false false = true ∧
    Legislation.higher .localRegulation .localGovernmentRule true false = true ∧
    Supervision.authorized .stateCouncil .localGovRule .inappropriate .annulText false = true ∧
    Supervision.authorized .localStanding .ruleOfOwnGovernment .inappropriate .annulText false = true := by
  decide

/-- 衔接《立法法》第 108 条第 2 项与第 110 条第 2 款：
对与宪法、法律、行政法规相抵触的地方性法规，全国人大常委会有权“撤销”而无权直接“改变”文本，
且公民书面提出的审查建议依法进入常委会工作机构审查通道。 -/
theorem npcsc_local_reg_supervision_and_citizen_suggestion_bridge (committeeNeeded : Bool) :
    statutorySupervisoryRoute .provincialLocalRegulation =
      some ⟨.npcStanding, .localRegulation, .annulText⟩ ∧
    Supervision.authorized .npcStanding .localRegulation .conflictsConstitutionOrLaw .annulText false = true ∧
    Supervision.authorized .npcStanding .localRegulation .conflictsConstitutionOrLaw .changeText false = false ∧
    RecordReview.intake .citizen (toRecordReviewInstrument .provincialLocalRegulation) true true false committeeNeeded =
      (if committeeNeeded then .suggestionAlsoToCommittee else .suggestionWorkingBody) := by
  cases committeeNeeded <;> decide

/-! ## 五、议题 `#245` 实证基准：北京与杭州残疾人机动轮椅车登记户籍门槛对照 -/

/-- 将 `WheelchairRegistration.screen` 接入本契约：
校验两名具有相同本地住所、有效居住凭证且通过全部残疾/安全/车辆要件的申请人，仅因户籍不同是否被区别排除。 -/
def wheelchairRuleHasHukouExclusion (rule : WheelchairRegistration.LocalRequirement) : Bool :=
  let localResident : WheelchairRegistration.Applicant :=
    ⟨some true, some true, some true, some true⟩
  let nonLocalHukouResident : WheelchairRegistration.Applicant :=
    { localResident with localHukou := some false }
  WheelchairRegistration.screen rule localResident == some true &&
  WheelchairRegistration.screen rule nonLocalHukouResident == some false

/-- 根据议题 `#245` 已核实的公开文本构造备案审查输入：
- 北京 2026 年 12 月 2 日版交管局公开办事指南（及所列专项登记规定）在《北京市非机动车管理条例》第 14、15、20 条之外叠加“本市户籍”条件，且无上位法律/行政法规授权；
- 杭州经 2025 年 10 月全国人大常委会法工委致函研究修改、2026 年 3 月浙江省人大常委会批准修法及 2026 年 6 月杭州市政府令第 355 号第 8–10 条删除户籍门槛，改为住所地 + 居住凭证路径。
注：本模型仅检视公开规范/指南文本条件，不推定北京实际窗口未公开的个案拒办决定。 -/
def wheelchairFilingReviewInput (inst : ReviewedInstrument)
    (rule : WheelchairRegistration.LocalRequirement)
    (hasUpperBasis : Bool) : LocalReviewInput :=
  let excludesByHukou := wheelchairRuleHasHukouExclusion rule
  { instrument := inst
    factsVerified := true
    rightsAndHukouCheck := some
      { reducesRightsOrAddsObligations := excludesByHukou
        hasUpperStatutoryBasis := hasUpperBasis
        addsHukouOnlyBarrier := excludesByHukou
        hukouExplicitlyAuthorizedByUpperLaw := false } }

/-- 议题 `#245` 实证基准对照定理（对接既有议题 `#245` 复核记录，不作为新增全国漏洞入库）：
1. 同一组已核实本地常住申请人下，北京公开指南的 `hukouRequired` 路径对非京籍申请人返回 `some false`，
   触发 `unbackedRightsRestriction` 与 `hukouAccessBarrier` 双项备案审查警示；
2. 杭州 2026 年修订后的 `residenceDocumentAlternative` 路径对本地/非本地户籍同类申请人均返回 `some true`，
   消除户籍排除障碍并通过备案审查契约；
3. 若该户籍门槛系直接由地方性法规（而非办事指南）设定，则同步命中全国人大常委会第 108 条第 2 项撤销监督路径。 -/
theorem beijing_vs_hangzhou_wheelchair_filing_review_benchmark :
    let bjGuide := wheelchairFilingReviewInput .localNormativeOrGuide .hukouRequired false
    let bjHypotheticalReg := wheelchairFilingReviewInput .provincialLocalRegulation .hukouRequired false
    let hzAmendedRule := wheelchairFilingReviewInput .cityGovRule .residenceDocumentAlternative true
    wheelchairRuleHasHukouExclusion .hukouRequired = true ∧
    wheelchairRuleHasHukouExclusion .residenceDocumentAlternative = false ∧
    evaluateFilingReview bjGuide =
      ⟨.ultraViresConflict [.unbackedRightsRestriction, .hukouAccessBarrier],
        .legislativeDefect, none⟩ ∧
    evaluateFilingReview bjHypotheticalReg =
      ⟨.ultraViresConflict [.hukouAccessBarrier],
        .legislativeDefect, some ⟨.npcStanding, .localRegulation, .annulText⟩⟩ ∧
    evaluateFilingReview hzAmendedRule =
      ⟨.lawfulLocalDiversity, .constructiveLeave, none⟩ := by
  decide

end CnLaw.Semantics.Administrative.FilingReview.LocalUltraViresContract
