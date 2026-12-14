import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 建设工程施工合同解除后的移交与退场前证据保全

法释〔2026〕12号第十五条及第二十三条。

JG15-S1：解除后发包人请求承包人移交施工现场、施工资料等。
JG15-S2：退场前当事人申请证据保全，转入民事诉讼法第八十四条审查。

本模块区分：
* 特别规则适用范围与实体请求的判断；
* 事实反证与事实尚未查明；
* 退场日期与同日实际先后；
* 应依法处理证据保全申请与当然准许申请。

不计算工程价款、保证金、优先受偿权或具体费用。
-/

namespace CnLaw.Semantics.ConstructionHandover

open CnLaw
open CnLaw.LawSource
open CnLaw.LegalModel
open CnLaw.Organization
open CnLaw.TimePeriod
open CnLaw.Semantics.Shared.ActionVocabulary

/-! ## 一、版本化法源 -/

@[legal_source]
def art15p1Source : SourceText :=
  ⟨⟨.pending "construction_contract_interp2"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（二）",
    "2026-03-17", .ordinary 15, "1"⟩,
    "建设工程施工合同解除后，发包人请求承包人移交施工现场、施工资料等的，人民法院依法予以支持。"⟩

@[legal_source]
def art15p2Source : SourceText :=
  ⟨⟨.pending "construction_contract_interp2"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（二）",
    "2026-03-17", .ordinary 15, "2"⟩,
    "承包人退场前，当事人申请证据保全的，人民法院应当依照民事诉讼法第八十四条的规定处理。"⟩

@[legal_source]
def art23p1Source : SourceText :=
  ⟨⟨.pending "construction_contract_interp2"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（二）",
    "2026-03-17", .ordinary 23, "1"⟩,
    "本解释自2026年6月30日起施行。"⟩

@[legal_source]
def art23p2Source : SourceText :=
  ⟨⟨.pending "construction_contract_interp2"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（二）",
    "2026-03-17", .ordinary 23, "2"⟩,
    "本解释施行后，人民法院新受理的一审建设工程施工合同纠纷案件，适用本解释。"⟩

@[legal_source]
def art23p3Source : SourceText :=
  ⟨⟨.pending "construction_contract_interp2"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（二）",
    "2026-03-17", .ordinary 23, "3"⟩,
    "本解释施行后，最高人民法院以前发布的司法解释与本解释不一致的，以本解释为准。"⟩

@[legal_source]
def civilCode566p1Source : SourceText :=
  ⟨⟨.registered "cn_03_001",
    "2020-05-28", .ordinary 566, "1"⟩,
    "合同解除后，尚未履行的，终止履行；已经履行的，根据履行情况和合同性质，当事人可以请求恢复原状或者采取其他补救措施，并有权请求赔偿损失。"⟩

@[legal_source]
def civilCode567Source : SourceText :=
  ⟨⟨.registered "cn_03_001",
    "2020-05-28", .ordinary 567, "1"⟩,
    "合同的权利义务关系终止，不影响合同中结算和清理条款的效力。"⟩

/--
民事诉讼法2023年9月1日修正，2024年1月1日施行。
版别键沿用基线 StatutoryTimePeriodBridge 中 cn_09_003
的2024-01-01口径，不表示修正通过日。
-/
@[legal_source]
def civilProcedure84p1Source : SourceText :=
  ⟨⟨.registered "cn_09_003",
    "2024-01-01", .ordinary 84, "1"⟩,
    "在证据可能灭失或者以后难以取得的情况下，当事人可以在诉讼过程中向人民法院申请保全证据，人民法院也可以主动采取保全措施。"⟩

@[legal_source]
def civilProcedure84p2Source : SourceText :=
  ⟨⟨.registered "cn_09_003",
    "2024-01-01", .ordinary 84, "2"⟩,
    "因情况紧急，在证据可能灭失或者以后难以取得的情况下，利害关系人可以在提起诉讼或者申请仲裁前向证据所在地、被申请人住所地或者对案件有管辖权的人民法院申请保全证据。"⟩

@[legal_source]
def civilProcedure84p3Source : SourceText :=
  ⟨⟨.registered "cn_09_003",
    "2024-01-01", .ordinary 84, "3"⟩,
    "证据保全的其他程序，参照适用本法第九章保全的有关规定。"⟩

/-! ## 二、第二十三条：解释的时间及案件范围 -/

/--
newFirstInstance 指有关案件的受理属于新受理一审，
而非判断时案件当前是否仍处于一审。
-/
@[legal_model]
structure CaseFacts where
  constructionContractDispute : FactStatus
  newFirstInstance : FactStatus
  acceptanceDay : Option Ymd
  deriving DecidableEq, Repr

@[legal_model]
def effectiveDay : Ymd := ⟨2026, 6, 30⟩

/--
使用共享公历验证。

未知日期不推定已施行；异常日期不参与日期比较。
negated 仅表示第二十三条规定的适用范围未满足。
-/
@[legal_model]
def evaluateScope (c : CaseFacts) : TimeOutcome FactStatus :=
  match c.acceptanceDay with
  | none => .unknown .unverifiedFact
  | some d =>
    if !d.valid then
      .unknown .invalidDate
    else
      .determined
        (FactStatus.all
          [c.constructionContractDispute,
           c.newFirstInstance,
           FactStatus.ofBool (decide (effectiveDay.toDay ≤ d.toDay))])

@[legal_model]
def scopeBinding : LegalModel (CaseFacts → TimeOutcome FactStatus) :=
  ⟨{
    source := art23p2Source
    methods := [.literal, .systematic]
    conclusion := "施行日起新受理的一审建设工程施工合同纠纷适用本解释。"
    scopeNote := "仅判断第二十三条所定案件范围，不推断旧规则下实体请求的结果。"
    supporting := [
      ⟨art23p1Source, .relatedProvision, "确定施行日。"⟩,
      ⟨art23p3Source, .relatedProvision, "适用范围内以前司法解释不一致时以本解释为准。"⟩]
    assumptions := ["以案件受理日而非合同订立日、解除日或裁判日判断。"]
    externalFacts := ["案件性质、是否属于新受理一审、实际受理日期。"]
  }, evaluateScope⟩

/-! ## 三、明列对象与请求动作 -/

/-- 第十五条第一款明列的移交对象，不封闭等字所保留的范围。 -/
@[legal_model, legal_non_action]
inductive HandoverObject where
  | constructionSite
  | constructionRecords
  deriving DecidableEq, Repr

@[legal_model]
def objectScope : LegalModel (List HandoverObject) :=
  ⟨{
    source := art15p1Source
    methods := [.literal]
    conclusion := "施工现场与施工资料是明列移交对象。"
    scopeNote := "等字保留其他依法应移交对象；本表不穷尽全部对象。"
    externalFacts := ["本次请求所涉对象的性质及其与案涉工程的关系。"]
  }, [.constructionSite, .constructionRecords]⟩

@[legal_model]
def objectMapping : EnumerationMapping objectScope where
  entries := [
    ("施工现场", [.constructionSite]),
    ("施工资料", [.constructionRecords])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/--
两款分别规定的实际请求动作。
该分类不推定请求已经提出，也不推定法院已经准许。
-/
@[legal_model, legal_action]
inductive ClaimAction where
  | requestHandover
  | applyEvidencePreservation
  deriving DecidableEq, Repr

@[legal_model]
def actionScope : LegalModel (List ClaimAction) :=
  ⟨{
    source := art15p1Source
    methods := [.literal, .systematic]
    conclusion := "区分发包人的移交请求与当事人的证据保全申请。"
    scopeNote := "请求动作不同，主体、前提与法律效果分别判断。"
    supporting := [
      ⟨art15p2Source, .relatedProvision, "识别第二款证据保全申请动作。"⟩]
    externalFacts := ["本次实际提出的请求或申请内容。"]
  }, [.requestHandover, .applyEvidencePreservation]⟩

@[legal_model]
def actionMapping : EnumerationMapping actionScope where
  entries := [
    ("请求承包人移交", [.requestHandover]),
    ("申请证据保全", [.applyEvidencePreservation])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model]
def sharedClaimActions : ClaimAction → List Action
  | .requestHandover => [.request, .convey]
  | .applyEvidencePreservation => [.request, .protect]

@[legal_model]
def actionAdapter : LegalModel (ClaimAction → List Action) :=
  ⟨{
    source := art15p1Source
    methods := [.literal, .systematic]
    conclusion := "移交请求适配请求与移交概念，证据保全申请适配请求与保护概念。"
    scopeNote := "仅共享抽象动作成分，不由成分推断授权、申请结果或动作执行顺序。"
    supporting := [
      ⟨art15p2Source, .relatedProvision, "保留证据保全申请的独立程序含义。"⟩]
  }, sharedClaimActions⟩

/-- 识别实际请求类别；none 表示尚未识别，并非已证明不存在请求。 -/
@[legal_model]
def actionStatus (actual : Option ClaimAction) (required : ClaimAction) :
    FactStatus :=
  match actual with
  | none => .undetermined
  | some a =>
    FactStatus.ofBool
      (actionScope.expected.contains a && a == required)

/--
每次判断一个被请求移交的具体对象。

listedObject 为 none 时，由 residualQualification 保存其他对象的
依法移交资格判断。只有在明列及其他依法移交可能均被排除时，
才能传入 negated；尚未查明时应使用 undetermined。
-/
@[legal_model]
def objectStatus (listedObject : Option HandoverObject)
    (residualQualification : FactStatus) : FactStatus :=
  match listedObject with
  | some obj => FactStatus.ofBool (objectScope.expected.contains obj)
  | none => residualQualification

/-! ## 四、JG15-S1：合同解除后的移交请求 -/

@[legal_model]
structure HandoverFacts where
  contractTerminated : FactStatus
  claimantIsEmployer : FactStatus
  respondentIsContractor : FactStatus
  requestMade : FactStatus
  claimedAction : Option ClaimAction
  listedObject : Option HandoverObject
  residualQualification : FactStatus
  deriving DecidableEq, Repr

/--
established 表示第一款所定支持规则的模型条件成立。
negated 表示该款支持规则未成立，不表示请求在其他法律依据下一定败诉。

contractTerminated 接收依法认定的解除状态，不能用停工、
履行僵局或仅提出解除请求代替。
-/
@[legal_model]
def evaluateHandover (c : CaseFacts) (f : HandoverFacts) :
    TimeOutcome FactStatus :=
  match scopeBinding.expected c with
  | .unknown r => .unknown r
  | .determined .established =>
    .determined
      (FactStatus.all
        [f.contractTerminated,
         f.claimantIsEmployer,
         f.respondentIsContractor,
         f.requestMade,
         actionStatus f.claimedAction .requestHandover,
         objectStatus f.listedObject f.residualQualification])
  | .determined s => .determined s

@[legal_model]
def handoverBinding :
    LegalModel (CaseFacts → HandoverFacts → TimeOutcome FactStatus) :=
  ⟨{
    source := art15p1Source
    methods := [.literal, .systematic, .purposive]
    conclusion := "合同解除后，发包人向承包人提出依法移交现场、资料或其他符合条件对象的请求，应依法支持。"
    scopeNote := "不推定解除原因、解除时点、其他对象的资格或全部清理义务已查明。"
    supporting := [
      ⟨civilCode566p1Source, .relatedProvision, "合同解除后的恢复原状及其他补救措施。"⟩,
      ⟨civilCode567Source, .relatedProvision, "解除不当然消灭结算及清理条款。"⟩,
      ⟨art23p1Source, .relatedProvision, "解释施行日。"⟩,
      ⟨art23p2Source, .relatedProvision, "新受理一审案件范围。"⟩,
      ⟨art23p3Source, .relatedProvision, "以前司法解释不一致时的处理。"⟩]
    assumptions := [
      "对每一个被请求移交的对象分别判断，不要求现场与资料必须同时请求。",
      "不以工程价款结清作为本款额外前提。"]
    externalFacts := [
      "合同是否已经依法解除。",
      "请求主体、相对方、请求是否提出及其实际内容。",
      "其他对象是否属于依法应移交的范围。"]
  }, evaluateHandover⟩

/-! ## 五、民事诉讼法第八十四条的风险条件 -/

@[legal_model]
structure EvidenceRiskFacts where
  mayBeLost : FactStatus
  difficultToObtainLater : FactStatus
  deriving DecidableEq, Repr

/-- 第八十四条的两种风险采用析取，而非要求两者同时存在。 -/
@[legal_model]
def evaluateEvidenceRisk (f : EvidenceRiskFacts) : FactStatus :=
  f.mayBeLost.or f.difficultToObtainLater

@[legal_model]
def riskBinding : LegalModel (EvidenceRiskFacts → FactStatus) :=
  ⟨{
    source := civilProcedure84p1Source
    methods := [.literal, .systematic]
    conclusion := "证据可能灭失或者以后难以取得，均可满足本条的证据风险条件。"
    scopeNote := "仅判断共同风险条件，不代替保全必要性、申请程序、管辖及法院依法审查。"
    supporting := [
      ⟨civilProcedure84p2Source, .relatedProvision, "诉前保全另有紧急情况、主体及管辖要求。"⟩,
      ⟨civilProcedure84p3Source, .relatedProvision, "其他程序参照第九章有关规定。"⟩]
    externalFacts := ["证据是否可能灭失、以后是否难以取得。"]
  }, evaluateEvidenceRisk⟩

/-! ## 六、JG15-S2：承包人退场前申请证据保全 -/

/--
exitDay 的三种输入语义：
* none：退场情况未查明；
* some none：已查明申请时承包人尚未退场，具体退场日尚不存在
  或无需以已发生退场事件的日期证明；
* some (some d)：已查明相关退场日期。

sameDayApplicationBeforeExit 仅用于申请日与退场日相同的情形：
established 表示申请严格早于退场；
negated 表示申请与退场同时或者晚于退场；
undetermined 表示同日先后尚未查明。
-/
@[legal_model]
structure PreservationFacts where
  applicantIsParty : FactStatus
  applicationMade : FactStatus
  claimedAction : Option ClaimAction
  applicationDay : Option Ymd
  exitDay : Option (Option Ymd)
  sameDayApplicationBeforeExit : FactStatus
  risk : EvidenceRiskFacts
  deriving DecidableEq, Repr

/--
仅判断申请时点是否严格早于退场。
无效日期不允许通过同日证据或日期比较获得肯定结论。
-/
@[legal_model]
def beforeExit (f : PreservationFacts) : TimeOutcome FactStatus :=
  match f.applicationDay, f.exitDay with
  | some a, some (some e) =>
    if !a.valid || !e.valid then
      .unknown .invalidDate
    else if a.toDay < e.toDay then
      .determined .established
    else if e.toDay < a.toDay then
      .determined .negated
    else
      .determined f.sameDayApplicationBeforeExit
  | some a, some none =>
    if a.valid then
      .determined .established
    else
      .unknown .invalidDate
  | some a, none =>
    if a.valid then
      .determined .undetermined
    else
      .unknown .invalidDate
  | none, some (some e) =>
    if e.valid then
      .determined .undetermined
    else
      .unknown .invalidDate
  | none, some none =>
    .determined .established
  | none, none =>
    .determined .undetermined

/--
返回值为：

第一项：是否触发第十五条第二款所规定的第八十四条审查路径。
第二项：触发后，第八十四条证据风险条件的判断。

some established 只表示风险条件成立，不是准许保全。
none 表示本款未确定触发审查路径，并非否定其他程序依据。

第二款不额外要求合同已经解除，也不限定申请人仅为发包人。
-/
@[legal_model]
def evaluatePreservation (c : CaseFacts) (f : PreservationFacts) :
    TimeOutcome (FactStatus × Option FactStatus) :=
  match scopeBinding.expected c with
  | .unknown r => .unknown r
  | .determined .established =>
    match beforeExit f with
    | .unknown r => .unknown r
    | .determined timing =>
      let route :=
        FactStatus.all
          [f.applicantIsParty,
           f.applicationMade,
           actionStatus f.claimedAction .applyEvidencePreservation,
           timing]
      .determined
        (route,
         if route == .established then
           some (riskBinding.expected f.risk)
         else none)
  | .determined s => .determined (s, none)

@[legal_model]
def preservationBinding :
    LegalModel
      (CaseFacts → PreservationFacts →
        TimeOutcome (FactStatus × Option FactStatus)) :=
  ⟨{
    source := art15p2Source
    methods := [.literal, .systematic, .purposive]
    conclusion := "退场前当事人申请证据保全的，应转入民事诉讼法第八十四条审查，不当然准许。"
    scopeNote := "保留风险条件、诉前或诉中程序及法院进一步依法审查，不把退场后申请概括为禁止。"
    supporting := [
      ⟨civilProcedure84p1Source, .relatedProvision, "证据风险及诉中保全。"⟩,
      ⟨civilProcedure84p2Source, .relatedProvision, "诉前保全的额外条件。"⟩,
      ⟨civilProcedure84p3Source, .relatedProvision, "其他保全程序。"⟩,
      ⟨art23p1Source, .relatedProvision, "解释施行日。"⟩,
      ⟨art23p2Source, .relatedProvision, "新受理一审案件范围。"⟩,
      ⟨art23p3Source, .relatedProvision, "以前司法解释不一致时的处理。"⟩]
    assumptions := [
      "退场前采用严格先后关系，同一自然日不自动确定先后。",
      "已证明申请时尚未退场的，可依据直接时序事实判断。",
      "本款不附加第一款所规定的合同解除条件。"]
    externalFacts := [
      "申请人身份、实际申请内容及申请是否提出。",
      "申请日期、退场事实与日期及同日实际先后。",
      "证据可能灭失或者以后难以取得的具体情况。"]
  }, evaluatePreservation⟩

/-! ## 七、全称证明 -/

/-- 明列两种对象均可被单独识别，不受等字残余判断影响。 -/
theorem listed_object_always_recognized
    (obj : HandoverObject) (residual : FactStatus) :
    objectStatus (some obj) residual = .established := by
  cases obj <;> rfl

theorem residual_object_retains_evidence (s : FactStatus) :
    objectStatus none s = s := by
  rfl

/-- 已识别的本条两种请求动作均与其共享动作适配相连。 -/
theorem shared_action_nonempty (a : ClaimAction) :
    actionAdapter.expected a ≠ [] := by
  cases a <;> decide

theorem handover_action_not_preservation :
    actionStatus (some .requestHandover) .applyEvidencePreservation =
      .negated := by
  rfl

theorem preservation_action_not_handover :
    actionStatus (some .applyEvidencePreservation) .requestHandover =
      .negated := by
  rfl

/-- 无论其他案件事实如何，未知受理日期不能进入确定适用判断。 -/
theorem scope_missing_day (subject instanceStatus : FactStatus) :
    scopeBinding.expected ⟨subject, instanceStatus, none⟩ =
      .unknown .unverifiedFact := by
  rfl

/-- 无效公历日期不能被误作有效施行日期。 -/
theorem scope_invalid_day
    (subject instanceStatus : FactStatus) (d : Ymd)
    (h : d.valid = false) :
    scopeBinding.expected ⟨subject, instanceStatus, some d⟩ =
      .unknown .invalidDate := by
  change evaluateScope ⟨subject, instanceStatus, some d⟩ = _
  simp [evaluateScope, h]

/-- 对所有合法公历日期，施行边界与共享日期键比较一致。 -/
theorem scope_valid_day
    (d : Ymd) (h : d.valid = true) :
    scopeBinding.expected
        ⟨.established, .established, some d⟩ =
      .determined
        (FactStatus.ofBool
          (decide (effectiveDay.toDay ≤ d.toDay))) := by
  change evaluateScope
    ⟨.established, .established, some d⟩ = _
  simp only [evaluateScope, h, Bool.not_true, if_false]
  by_cases hd : effectiveDay.toDay ≤ d.toDay
  · simp [hd, FactStatus.ofBool, FactStatus.all, FactStatus.and]
  · simp [hd, FactStatus.ofBool, FactStatus.all, FactStatus.and]

/--
在其他条件均满足时，对任意明列对象，
解除成立、反证与未知分别传递到第一款判断。
-/
theorem handover_termination_boundary
    (c : CaseFacts)
    (hs : scopeBinding.expected c = .determined .established)
    (obj : HandoverObject)
    (terminated residual : FactStatus) :
    handoverBinding.expected c
        ⟨terminated, .established, .established, .established,
         some .requestHandover, some obj, residual⟩ =
      .determined terminated := by
  change evaluateHandover c
    ⟨terminated, .established, .established, .established,
     some .requestHandover, some obj, residual⟩ = _
  unfold evaluateHandover
  rw [hs] <;> cases obj <;> cases terminated <;> rfl

/-- 其他条件成立时，开放列举对象仍须独立认定。 -/
theorem handover_residual_boundary
    (c : CaseFacts)
    (hs : scopeBinding.expected c = .determined .established)
    (residual : FactStatus) :
    handoverBinding.expected c
        ⟨.established, .established, .established, .established,
         some .requestHandover, none, residual⟩ =
      .determined residual := by
  change evaluateHandover c
    ⟨.established, .established, .established, .established,
     some .requestHandover, none, residual⟩ = _
  unfold evaluateHandover
  rw [hs] <;> cases residual <;> rfl

theorem handover_scope_negated
    (c : CaseFacts) (f : HandoverFacts)
    (hs : scopeBinding.expected c = .determined .negated) :
    handoverBinding.expected c f = .determined .negated := by
  change evaluateHandover c f = _
  unfold evaluateHandover
  rw [hs]

theorem handover_scope_unknown
    (c : CaseFacts) (f : HandoverFacts) (r : TimeUnknownReason)
    (hs : scopeBinding.expected c = .unknown r) :
    handoverBinding.expected c f = .unknown r := by
  change evaluateHandover c f = _
  unfold evaluateHandover
  rw [hs]

/-- 两种风险分别足以成立，不要求同时满足。 -/
theorem risk_loss_sufficient (other : FactStatus) :
    riskBinding.expected ⟨.established, other⟩ =
      .established := by
  cases other <;> rfl

theorem risk_difficulty_sufficient (other : FactStatus) :
    riskBinding.expected ⟨other, .established⟩ =
      .established := by
  cases other <;> rfl

/-- 合法日期严格先于退场日时，同日证据不影响判断。 -/
theorem before_exit_earlier
    (f : PreservationFacts) (a e : Ymd)
    (ha : a.valid = true) (he : e.valid = true)
    (hlt : a.toDay < e.toDay) :
    beforeExit
        { f with applicationDay := some a,
                 exitDay := some (some e) } =
      .determined .established := by
  simp [beforeExit, ha, he, hlt]

/-- 合法日期严格晚于退场日时，不能满足退场前条件。 -/
theorem before_exit_later
    (f : PreservationFacts) (a e : Ymd)
    (ha : a.valid = true) (he : e.valid = true)
    (hlt : e.toDay < a.toDay) :
    beforeExit
        { f with applicationDay := some a,
                 exitDay := some (some e) } =
      .determined .negated := by
  have hn : ¬ a.toDay < e.toDay :=
    Nat.not_lt_of_ge (Nat.le_of_lt hlt)
  simp [beforeExit, ha, he, hn, hlt]

/-- 对任意合法日期，同日判断严格保留实际先后的证据状态。 -/
theorem same_day_retains_order
    (f : PreservationFacts) (d : Ymd)
    (hd : d.valid = true) (s : FactStatus) :
    beforeExit
        { f with applicationDay := some d,
                 exitDay := some (some d),
                 sameDayApplicationBeforeExit := s } =
      .determined s := by
  simp [beforeExit, hd]

/-- 已有直接证据证明申请时尚未退场，不要求虚构未来退场日。 -/
theorem before_exit_without_future_date
    (f : PreservationFacts) :
    beforeExit
        { f with applicationDay := none, exitDay := some none } =
      .determined .established := by
  rfl

theorem unknown_exit_not_assumed_pending
    (f : PreservationFacts) :
    beforeExit
        { f with applicationDay := none, exitDay := none } =
      .determined .undetermined := by
  rfl

/--
一旦当事人身份、实际申请及退场前条件成立，
对任意风险事实均进入第八十四条审查。

风险判断是审查内容，而非是否依法处理申请的额外前提。
-/
theorem preservation_review_independent_of_risk
    (c : CaseFacts) (f : PreservationFacts)
    (hs : scopeBinding.expected c = .determined .established)
    (hp : f.applicantIsParty = .established)
    (hm : f.applicationMade = .established)
    (ha : f.claimedAction = some .applyEvidencePreservation)
    (ht : beforeExit f = .determined .established) :
    preservationBinding.expected c f =
      .determined (.established, some (riskBinding.expected f.risk)) := by
  change evaluatePreservation c f = _
  unfold evaluatePreservation
  rw [hs, ht, hp, hm, ha] <;> rfl

/--
当事人及申请条件成立时，退场前条件被反证或未查明，
不能被输出为已经触发特别审查路径。
-/
theorem preservation_timing_boundary
    (c : CaseFacts) (f : PreservationFacts)
    (hs : scopeBinding.expected c = .determined .established)
    (hp : f.applicantIsParty = .established)
    (hm : f.applicationMade = .established)
    (ha : f.claimedAction = some .applyEvidencePreservation)
    (s : FactStatus)
    (ht : beforeExit f = .determined s) :
    preservationBinding.expected c f =
      .determined
        (s, if s == .established then
              some (riskBinding.expected f.risk)
            else none) := by
  change evaluatePreservation c f = _
  unfold evaluatePreservation
  rw [hs, ht, hp, hm, ha] <;> cases s <;> rfl

theorem preservation_scope_negated
    (c : CaseFacts) (f : PreservationFacts)
    (hs : scopeBinding.expected c = .determined .negated) :
    preservationBinding.expected c f =
      .determined (.negated, none) := by
  change evaluatePreservation c f = _
  unfold evaluatePreservation
  rw [hs]

theorem preservation_scope_unknown
    (c : CaseFacts) (f : PreservationFacts) (r : TimeUnknownReason)
    (hs : scopeBinding.expected c = .unknown r) :
    preservationBinding.expected c f = .unknown r := by
  change evaluatePreservation c f = _
  unfold evaluatePreservation
  rw [hs]

/-! ## 八、具体见证及反例 -/

@[legal_auxiliary "第二十三条施行边界的正例测试输入，不是法定事实推定"]
def admittedOnEffectiveDay : CaseFacts :=
  ⟨.established, .established, some ⟨2026, 6, 30⟩⟩

@[legal_auxiliary "第一款移交规则的具体测试输入"]
def handoverWitness : HandoverFacts :=
  ⟨.established, .established, .established, .established,
   some .requestHandover, some .constructionSite, .undetermined⟩

@[legal_auxiliary "第二款证据保全规则的具体测试输入"]
def preservationWitness : PreservationFacts :=
  ⟨.established, .established, some .applyEvidencePreservation,
   some ⟨2026, 7, 1⟩, some (some ⟨2026, 7, 2⟩),
   .undetermined, ⟨.established, .negated⟩⟩

/-- 施行日前一日、施行当日及后一日。 -/
theorem scope_date_cliff :
    scopeBinding.expected
      ⟨.established, .established, some ⟨2026, 6, 29⟩⟩ =
        .determined .negated ∧
    scopeBinding.expected admittedOnEffectiveDay =
        .determined .established ∧
    scopeBinding.expected
      ⟨.established, .established, some ⟨2026, 7, 1⟩⟩ =
        .determined .established := by
  decide +kernel

example :
    scopeBinding.expected
      ⟨.established, .established, some ⟨2026, 6, 31⟩⟩ =
        .unknown .invalidDate := by
  rfl

example :
    scopeBinding.expected
      ⟨.established, .established, some ⟨2026, 2, 29⟩⟩ =
        .unknown .invalidDate := by
  rfl

example :
    scopeBinding.expected
      ⟨.established, .negated, some ⟨2026, 7, 1⟩⟩ =
        .determined .negated := by
  rfl

example :
    scopeBinding.expected
      ⟨.established, .undetermined, some ⟨2026, 7, 1⟩⟩ =
        .determined .undetermined := by
  decide +kernel

example :
    scopeBinding.expected
      ⟨.negated, .established, some ⟨2026, 7, 1⟩⟩ =
        .determined .negated := by
  rfl

/-- JG15-S1：仅改变解除状态，产生三个不同结果。 -/
theorem handover_concrete_termination_variants :
    handoverBinding.expected admittedOnEffectiveDay handoverWitness =
        .determined .established ∧
    handoverBinding.expected admittedOnEffectiveDay
      { handoverWitness with contractTerminated := .negated } =
        .determined .negated ∧
    handoverBinding.expected admittedOnEffectiveDay
      { handoverWitness with contractTerminated := .undetermined } =
        .determined .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

example :
    handoverBinding.expected admittedOnEffectiveDay
      { handoverWitness with listedObject := some .constructionRecords } =
        .determined .established := by
  rfl

example :
    handoverBinding.expected admittedOnEffectiveDay
      { handoverWitness with listedObject := none,
                             residualQualification := .established } =
        .determined .established := by
  rfl

example :
    handoverBinding.expected admittedOnEffectiveDay
      { handoverWitness with listedObject := none,
                             residualQualification := .negated } =
        .determined .negated := by
  rfl

example :
    handoverBinding.expected admittedOnEffectiveDay
      { handoverWitness with listedObject := none } =
        .determined .undetermined := by
  rfl

example :
    handoverBinding.expected admittedOnEffectiveDay
      { handoverWitness with claimantIsEmployer := .negated } =
        .determined .negated := by
  rfl

example :
    handoverBinding.expected admittedOnEffectiveDay
      { handoverWitness with respondentIsContractor := .undetermined } =
        .determined .undetermined := by
  rfl

example :
    handoverBinding.expected admittedOnEffectiveDay
      { handoverWitness with requestMade := .negated } =
        .determined .negated := by
  rfl

example :
    handoverBinding.expected admittedOnEffectiveDay
      { handoverWitness with requestMade := .undetermined } =
        .determined .undetermined := by
  rfl

example :
    handoverBinding.expected admittedOnEffectiveDay
      { handoverWitness with claimedAction := none } =
        .determined .undetermined := by
  rfl

example :
    handoverBinding.expected admittedOnEffectiveDay
      { handoverWitness with claimedAction := some .applyEvidencePreservation } =
        .determined .negated := by
  rfl

/-- JG15-S2：三种风险状态均保留已经触发审查的结论。 -/
theorem preservation_concrete_risk_variants :
    preservationBinding.expected
      admittedOnEffectiveDay preservationWitness =
        .determined (.established, some .established) ∧
    preservationBinding.expected admittedOnEffectiveDay
      { preservationWitness with risk := ⟨.negated, .negated⟩ } =
        .determined (.established, some .negated) ∧
    preservationBinding.expected admittedOnEffectiveDay
      { preservationWitness with risk := ⟨.undetermined, .negated⟩ } =
        .determined (.established, some .undetermined) := by
  exact ⟨rfl, rfl, rfl⟩

example :
    preservationBinding.expected admittedOnEffectiveDay
      { preservationWitness with risk := ⟨.negated, .established⟩ } =
        .determined (.established, some .established) := by
  rfl

/-- 同一天的三种证据状态不能合并。 -/
theorem preservation_concrete_same_day_variants :
    preservationBinding.expected admittedOnEffectiveDay
      { preservationWitness with
        exitDay := some (some ⟨2026, 7, 1⟩),
        sameDayApplicationBeforeExit := .established } =
          .determined (.established, some .established) ∧
    preservationBinding.expected admittedOnEffectiveDay
      { preservationWitness with
        exitDay := some (some ⟨2026, 7, 1⟩),
        sameDayApplicationBeforeExit := .negated } =
          .determined (.negated, none) ∧
    preservationBinding.expected admittedOnEffectiveDay
      { preservationWitness with
        exitDay := some (some ⟨2026, 7, 1⟩),
        sameDayApplicationBeforeExit := .undetermined } =
          .determined (.undetermined, none) := by
  exact ⟨rfl, rfl, rfl⟩

example :
    preservationBinding.expected admittedOnEffectiveDay
      { preservationWitness with applicationDay := some ⟨2026, 7, 3⟩ } =
        .determined (.negated, none) := by
  rfl

example :
    preservationBinding.expected admittedOnEffectiveDay
      { preservationWitness with exitDay := none } =
        .determined (.undetermined, none) := by
  rfl

example :
    preservationBinding.expected admittedOnEffectiveDay
      { preservationWitness with exitDay := some none } =
        .determined (.established, some .established) := by
  rfl

example :
    preservationBinding.expected admittedOnEffectiveDay
      { preservationWitness with applicationDay := none } =
        .determined (.undetermined, none) := by
  rfl

example :
    preservationBinding.expected admittedOnEffectiveDay
      { preservationWitness with applicationDay := some ⟨2026, 7, 32⟩ } =
        .unknown .invalidDate := by
  rfl

example :
    preservationBinding.expected admittedOnEffectiveDay
      { preservationWitness with exitDay := some (some ⟨2026, 2, 30⟩) } =
        .unknown .invalidDate := by
  rfl

example :
    preservationBinding.expected admittedOnEffectiveDay
      { preservationWitness with applicantIsParty := .negated } =
        .determined (.negated, none) := by
  rfl

example :
    preservationBinding.expected admittedOnEffectiveDay
      { preservationWitness with applicationMade := .undetermined } =
        .determined (.undetermined, none) := by
  rfl

example :
    preservationBinding.expected admittedOnEffectiveDay
      { preservationWitness with applicationMade := .negated } =
        .determined (.negated, none) := by
  rfl

example :
    preservationBinding.expected admittedOnEffectiveDay
      { preservationWitness with claimedAction := some .requestHandover } =
        .determined (.negated, none) := by
  rfl

/-! ## 九、跨款及施行范围反例 -/

/--
第一款解除条件不成立，不能遮蔽独立满足第二款条件的保全申请。
-/
theorem termination_not_required_for_preservation :
    handoverBinding.expected admittedOnEffectiveDay
      { handoverWitness with contractTerminated := .negated } =
        .determined .negated ∧
    preservationBinding.expected admittedOnEffectiveDay preservationWitness =
        .determined (.established, some .established) := by
  exact ⟨rfl, rfl⟩

/--
第二款保全风险不成立，不推翻独立满足第一款条件的移交请求。
-/
theorem no_evidence_risk_not_bar_to_handover :
    preservationBinding.expected admittedOnEffectiveDay
      { preservationWitness with risk := ⟨.negated, .negated⟩ } =
        .determined (.established, some .negated) ∧
    handoverBinding.expected admittedOnEffectiveDay handoverWitness =
        .determined .established := by
  exact ⟨rfl, rfl⟩

theorem both_rules_respect_effective_day :
    handoverBinding.expected
      ⟨.established, .established, some ⟨2026, 6, 29⟩⟩
      handoverWitness = .determined .negated ∧
    preservationBinding.expected
      ⟨.established, .established, some ⟨2026, 6, 29⟩⟩
      preservationWitness = .determined (.negated, none) ∧
    handoverBinding.expected admittedOnEffectiveDay
      handoverWitness = .determined .established ∧
    preservationBinding.expected admittedOnEffectiveDay
      preservationWitness =
        .determined (.established, some .established) := by
  rcases scope_date_cliff with ⟨hBefore, hOn, _⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact handover_scope_negated _ _ hBefore
  · exact preservation_scope_negated _ _ hBefore
  · exact handover_termination_boundary
      admittedOnEffectiveDay hOn .constructionSite
      .established .undetermined
  · exact preservation_review_independent_of_risk
      admittedOnEffectiveDay preservationWitness hOn
      rfl rfl rfl rfl

theorem both_rules_preserve_missing_acceptance_day :
    handoverBinding.expected
      ⟨.established, .established, none⟩ handoverWitness =
        .unknown .unverifiedFact ∧
    preservationBinding.expected
      ⟨.established, .established, none⟩ preservationWitness =
        .unknown .unverifiedFact := by
  exact ⟨rfl, rfl⟩

theorem both_rules_reject_invalid_acceptance_day :
    handoverBinding.expected
      ⟨.established, .established, some ⟨2026, 6, 31⟩⟩
      handoverWitness = .unknown .invalidDate ∧
    preservationBinding.expected
      ⟨.established, .established, some ⟨2026, 6, 31⟩⟩
      preservationWitness = .unknown .invalidDate := by
  exact ⟨rfl, rfl⟩

/-! ## 十、明列映射的内核见证 -/

example :
    objectScope.expected = [.constructionSite, .constructionRecords] := by
  rfl

example :
    objectMapping.entries =
      [("施工现场", [.constructionSite]),
       ("施工资料", [.constructionRecords])] := by
  rfl

example :
    actionScope.expected =
      [.requestHandover, .applyEvidencePreservation] := by
  rfl

example :
    actionMapping.entries =
      [("请求承包人移交", [.requestHandover]),
       ("申请证据保全", [.applyEvidencePreservation])] := by
  rfl

example :
    actionAdapter.expected .requestHandover =
      [.request, .convey] := by
  rfl

example :
    actionAdapter.expected .applyEvidencePreservation =
      [.request, .protect] := by
  rfl

example :
    art15p1Source.quotation =
      "建设工程施工合同解除后，发包人请求承包人移交施工现场、施工资料等的，人民法院依法予以支持。" := by
  rfl

example :
    art15p2Source.quotation =
      "承包人退场前，当事人申请证据保全的，人民法院应当依照民事诉讼法第八十四条的规定处理。" := by
  rfl

end CnLaw.Semantics.ConstructionHandover
