import CnLaw.Kernel.TimePeriod
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 建设工程价款债权受让人的优先受偿审查

最高人民法院关于审理建设工程施工合同纠纷案件
适用法律问题的解释（二），法释〔2026〕12号，
2026-03-17通过，2026-06-29公布，2026-06-30施行。

主法源：第19条、第23条。
配套依据：民法典第807条、建工解释一第35、38、39条。

S1：分别保留四项明列因素及其他因素的证据状态，
    输出综合裁判审查信息，不自动决定优先受偿权。
S2：分别改变债权转让合同效力与合理转让款支付状态，
    核验审查信息变化及未知、否定之间的区别。

第23条适用边界以人民法院新受理一审案件的日期为准，
不是合同订立日、债权转让日、起诉日或裁判日。

官方来源：
https://www.court.gov.cn/zixun/xiangqing/504221.html
https://www.court.gov.cn/zixun/xiangqing/282111.html
https://www.court.gov.cn/zixun/xiangqing/233181.html

不重做第17条的工程与价款确认，不重做顺位分配、
行使期限、债权转让合同效力或其他法律关系认定。
-/

namespace CnLaw.Semantics.PriorityAssignee

open CnLaw
open CnLaw.Organization
open CnLaw.Semantics.Shared.ActionVocabulary

/-! ## 一、版本化法源 -/

@[legal_source]
def art19 : LawSource.SourceText where
  provision :=
    ⟨.pending "construction_contract_interp2"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（二）",
      "2026-03-17", .ordinary 19, "1"⟩
  quotation :=
    "建设工程价款债权的受让人就建设工程折价或者拍卖的价款主张优先受偿的，人民法院应当综合建设工程是否竣工验收合格、工程价款是否结算、债权转让合同是否有效、受让人是否已经支付了合理转让款等因素作出裁判。"

@[legal_source]
def art23p1 : LawSource.SourceText where
  provision :=
    ⟨.pending "construction_contract_interp2"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（二）",
      "2026-03-17", .ordinary 23, "1"⟩
  quotation :=
    "本解释自2026年6月30日起施行。"

@[legal_source]
def art23p2 : LawSource.SourceText where
  provision :=
    ⟨.pending "construction_contract_interp2"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（二）",
      "2026-03-17", .ordinary 23, "2"⟩
  quotation :=
    "本解释施行后，人民法院新受理的一审建设工程施工合同纠纷案件，适用本解释。"

@[legal_source]
def art23p3 : LawSource.SourceText where
  provision :=
    ⟨.pending "construction_contract_interp2"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（二）",
      "2026-03-17", .ordinary 23, "3"⟩
  quotation :=
    "本解释施行后，最高人民法院以前发布的司法解释与本解释不一致的，以本解释为准。"

@[legal_source]
def civilArt807 : LawSource.SourceText where
  provision :=
    ⟨.registered "cn_03_001",
      "2020-05-28", .ordinary 807, "1"⟩
  quotation :=
    "发包人未按照约定支付价款的，承包人可以催告发包人在合理期限内支付价款。发包人逾期不支付的，除根据建设工程的性质不宜折价、拍卖外，承包人可以与发包人协议将该工程折价，也可以请求人民法院将该工程依法拍卖。建设工程的价款就该工程折价或者拍卖的价款优先受偿。"

@[legal_source]
def interp1Art35 : LawSource.SourceText where
  provision :=
    ⟨.pending "construction_contract_interp1"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（一）",
      "2020-12-25", .ordinary 35, "1"⟩
  quotation :=
    "与发包人订立建设工程施工合同的承包人，依据民法典第八百零七条的规定请求其承建工程的价款就工程折价或者拍卖的价款优先受偿的，人民法院应予支持。"

@[legal_source]
def interp1Art38 : LawSource.SourceText where
  provision :=
    ⟨.pending "construction_contract_interp1"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（一）",
      "2020-12-25", .ordinary 38, "1"⟩
  quotation :=
    "建设工程质量合格，承包人请求其承建工程的价款就工程折价或者拍卖的价款优先受偿的，人民法院应予支持。"

@[legal_source]
def interp1Art39 : LawSource.SourceText where
  provision :=
    ⟨.pending "construction_contract_interp1"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（一）",
      "2020-12-25", .ordinary 39, "1"⟩
  quotation :=
    "未竣工的建设工程质量合格，承包人请求其承建工程的价款就其承建工程部分折价或者拍卖的价款优先受偿的，人民法院应予支持。"

/-! ## 二、第19条明列审查因素及受偿对象 -/

/-- 四项明列审查因素，不是封闭的裁判构成要件集合。 -/
@[legal_model, legal_non_action]
inductive Factor where
  | completionAcceptance
  | priceSettlement
  | assignmentValidity
  | reasonableTransferPayment
  deriving DecidableEq, Repr

@[legal_model]
def factorModel : LegalModel (List Factor) :=
  ⟨{
    source := art19
    methods := [.literal, .systematic]
    conclusion :=
      "分别审查竣工验收合格、工程价款结算、债权转让合同效力和合理转让款支付四项明列因素。"
    scopeNote :=
      "等因素属于开放列举；名单完整不意味着裁判因素穷尽，也不构成四项必要或充分条件。"
    assumptions := [
      "名单顺序用于对应审查信息，不表示因素权重、证明责任或裁判优先级。"
    ]
    externalFacts := [
      "竣工验收、结算、债权转让合同效力以及合理转让款支付情况须由外部证据和有权认定提供。"
    ]
  }, [
    .completionAcceptance,
    .priceSettlement,
    .assignmentValidity,
    .reasonableTransferPayment
  ]⟩

@[legal_model]
def factorMapping :
    LegalModel.EnumerationMapping factorModel where
  entries := [
    ("建设工程是否竣工验收合格",
      [.completionAcceptance]),
    ("工程价款是否结算",
      [.priceSettlement]),
    ("债权转让合同是否有效",
      [.assignmentValidity]),
    ("受让人是否已经支付了合理转让款",
      [.reasonableTransferPayment])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := List.Perm.refl _

/-- 这里表示主张指向的价款对象，而非申请折价或拍卖的行为。 -/
@[legal_model, legal_non_action]
inductive Proceeds where
  | discount
  | auction
  deriving DecidableEq, Repr

@[legal_model]
def proceedsModel : LegalModel (List Proceeds) :=
  ⟨{
    source := art19
    methods := [.literal, .systematic]
    conclusion :=
      "受让人主张所指向的明列对象为建设工程折价的价款或者拍卖的价款。"
    supporting := [
      ⟨civilArt807, .companionNorm,
        "工程折价、拍卖价款优先受偿的基础规范。"⟩
    ]
    scopeNote :=
      "仅识别第19条受偿对象；不赋予受让人独立处分工程或请求拍卖的当然权限。"
  }, [.discount, .auction]⟩

@[legal_model]
def proceedsMapping :
    LegalModel.EnumerationMapping proceedsModel where
  entries := [
    ("折价", [.discount]),
    ("拍卖", [.auction])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := List.Perm.refl _

/-! ## 三、共享法律动作适配 -/

/--
直接复用共享 Action，不另设重复动作类型。

request：受让人主张优先受偿。
decide：人民法院综合因素作出裁判。

两个动作的主体不同，不表示两项均由同一主体实施，
也不表示主张成立或裁判已作出。
-/
@[legal_model]
def actionModel : LegalModel (List Action) :=
  ⟨{
    source := art19
    methods := [.literal]
    conclusion :=
      "受让人主张优先受偿，人民法院应当综合因素作出裁判。"
    scopeNote :=
      "request 对应受让人的请求行为，decide 对应法院的裁判行为；名单不赋予受让人裁判权，也不预设裁判结果。"
    assumptions := [
      "使用共享抽象动作概念，具体主体、对象和条件以本条解释为准。"
    ]
  }, [.request, .decide]⟩

@[legal_model]
def actionMapping :
    LegalModel.EnumerationMapping actionModel where
  entries := [
    ("主张优先受偿", [.request]),
    ("作出裁判", [.decide])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := List.Perm.refl _

/-! ## 四、证据输入及实际审查模型 -/

/--
使用共享 FactStatus：

established：对应命题已获肯定认定；
negated：对应命题已获否定认定；
undetermined：材料不足、存在争议或尚未认定。

acceptanceDate 先验证公历日期，
仅比较先后，不进行日历期限运算。
none 表示日期未核实。
-/
@[legal_model]
structure Input where
  acceptanceDate : Option CnLaw.TimePeriod.Ymd

  newFirstInstance : FactStatus
  constructionContractDispute : FactStatus

  -- 是否以建设工程价款债权受让人身份提出主张。
  -- 不是对债权转让合同有效性的预先认定。
  assertedAssignee : FactStatus

  claimsPriority : FactStatus

  discountProceeds : FactStatus
  auctionProceeds : FactStatus

  completionAcceptance : FactStatus
  priceSettlement : FactStatus
  assignmentValidity : FactStatus
  reasonableTransferPayment : FactStatus

  -- 开放因素由调用方提供，保留其名称和证据状态。
  -- 空表不证明不存在其他因素。
  otherFactors : List (String × FactStatus)

  deriving DecidableEq, Repr

/-- 明列因素与实际输入字段的一一对应。 -/
@[legal_model]
def factorEvidence (i : Input) : Factor → FactStatus
  | .completionAcceptance => i.completionAcceptance
  | .priceSettlement => i.priceSettlement
  | .assignmentValidity => i.assignmentValidity
  | .reasonableTransferPayment =>
      i.reasonableTransferPayment

/-- 分别保留两类价款对象的主张状态。 -/
@[legal_model]
def proceedsEvidence (i : Input) : Proceeds → FactStatus
  | .discount => i.discountProceeds
  | .auction => i.auctionProceeds

/-! ### 第23条：时际适用 -/

/--
仅判断第23条规定的案件类别和受理日期边界。
negated 不代表当事人的实体请求应被驳回。
-/
@[legal_model]
def temporalApplicability (i : Input) : FactStatus :=
  let dateStatus :=
    match i.acceptanceDate with
    | none => FactStatus.undetermined
    | some d => if d.valid then FactStatus.ofBool (decide (20260630 ≤ d.toDay)) else .undetermined
  FactStatus.all [
    i.newFirstInstance,
    i.constructionContractDispute,
    dateStatus
  ]

@[legal_model]
def temporalModel : LegalModel (Input → FactStatus) :=
  ⟨{
    source := art23p2
    methods := [.literal, .systematic]
    conclusion :=
      "本解释适用于2026年6月30日起人民法院新受理的一审建设工程施工合同纠纷案件。"
    supporting := [
      ⟨art23p1, .relatedProvision,
        "确定解释的施行起点，包含施行当日。"⟩,
      ⟨art23p3, .relatedProvision,
        "在本解释适用范围内，与以前司法解释不一致的，以本解释为准。"⟩
    ]
    scopeNote :=
      "仅判断第23条适用边界，不推导旧案实体结果，也不单独认定其他规范冲突。"
    assumptions := [
      "受理日期缺失或公历日期无效时，日期条件未确定。"
    ]
    externalFacts := [
      "是否属于新受理一审案件、是否属于建设工程施工合同纠纷、法院实际受理日期。"
    ]
  }, temporalApplicability⟩

/-! ### 第19条：请求类型识别 -/

/--
只识别需要审查的请求类型。

受让人身份主张与债权转让合同实际有效性分离，
因此不能以合同效力未知为由提前排除第19条审查。
-/
@[legal_model]
def claimApplicability (i : Input) : FactStatus :=
  FactStatus.all [
    i.assertedAssignee,
    i.claimsPriority,
    (proceedsEvidence i .discount).or
      (proceedsEvidence i .auction)
  ]

/--
审查信息不是实体裁判结果。

comprehensiveReviewRequired 仅表示本条综合裁判规则
是否在已输入的案件与请求范围内适用。

applicableActions 是适用本条时涉及的法定动作类别，
不表示相应行为已经实施。
-/
@[legal_model]
structure Review where
  comprehensiveReviewRequired : FactStatus
  listedFactors : List (Factor × FactStatus)
  claimedProceeds : List (Proceeds × FactStatus)
  otherFactors : List (String × FactStatus)
  applicableActions : List Action
  deriving DecidableEq, Repr

/--
实际模型使用明列名单生成审查信息。
不对四项因素求合取、计分、阈值或多数表决。

即使适用边界未确定，证据内容仍然保留，
不将缺证误记为否定，也不作实体裁判。
-/
@[legal_model]
def review (i : Input) : Review :=
  let scope :=
    (temporalModel.expected i).and (claimApplicability i)
  {
    comprehensiveReviewRequired := scope
    listedFactors :=
      factorModel.expected.map
        (fun f => (f, factorEvidence i f))
    claimedProceeds :=
      proceedsModel.expected.map
        (fun p => (p, proceedsEvidence i p))
    otherFactors := i.otherFactors
    applicableActions :=
      if scope = .established then actionModel.expected
      else []
  }

@[legal_model]
def reviewModel : LegalModel (Input → Review) :=
  ⟨{
    source := art19
    methods := [.literal, .systematic]
    conclusion :=
      "在第23条适用范围内，对受让人就建设工程折价或拍卖价款提出的优先受偿主张，分别呈现四项明列因素及其他因素，保留人民法院综合裁判。"
    supporting := [
      ⟨art23p1, .relatedProvision,
        "解释自2026年6月30日起施行。"⟩,
      ⟨art23p2, .relatedProvision,
        "限定新受理一审建设工程施工合同纠纷案件。"⟩,
      ⟨art23p3, .relatedProvision,
        "以前发布的司法解释与本解释不一致的，以本解释为准。"⟩,
      ⟨civilArt807, .companionNorm,
        "建设工程价款优先受偿权的基础规范。"⟩,
      ⟨interp1Art35, .relatedProvision,
        "原施工合同承包人的优先受偿规则；不将其主体判断直接作为受让人的排除条件。"⟩,
      ⟨interp1Art38, .relatedProvision,
        "承包人工程质量合格时的优先受偿规则。"⟩,
      ⟨interp1Art39, .relatedProvision,
        "未竣工但质量合格的工程存在独立规则，不把第19条的竣工验收因素机械设为必要条件。"⟩
    ]
    scopeNote :=
      "输出为综合裁判审查信息，不确认债权转让合同效力，不确定合理转让款数额，不作支持或驳回裁判，不重做第17条和清偿顺位。"
    assumptions := [
      "四项明列因素独立记录，不设法律未规定的统一权重、合取或充分必要条件。",
      "其他因素使用开放证据列表，空列表不意味着因素已穷尽。",
      "适用状态与实体权利成立状态分离。"
    ]
    externalFacts := [
      "法院受理信息、纠纷类型及请求内容。",
      "建设工程竣工验收合格情况和工程价款结算情况。",
      "债权转让合同效力的外部法律认定。",
      "受让人是否已经支付合理转让款的外部事实及法律认定。",
      "其他依法相关因素及人民法院最终综合裁判。"
    ]
  }, review⟩

/-! ## 五、全称规格与边界证明 -/

/-- S1：四项明列因素完整、独立地进入实际模型结果。 -/
theorem listed_factors_preserved (i : Input) :
    (reviewModel.expected i).listedFactors = [
      (.completionAcceptance, i.completionAcceptance),
      (.priceSettlement, i.priceSettlement),
      (.assignmentValidity, i.assignmentValidity),
      (.reasonableTransferPayment, i.reasonableTransferPayment)
    ] := by
  rfl

/-- 两类受偿对象均保留，不把折价和拍卖强制设为互斥。 -/
theorem claimed_proceeds_preserved (i : Input) :
    (reviewModel.expected i).claimedProceeds = [
      (.discount, i.discountProceeds),
      (.auction, i.auctionProceeds)
    ] := by
  rfl

/-- 开放因素不被删除、归并或替换。 -/
theorem other_factors_preserved (i : Input) :
    (reviewModel.expected i).otherFactors =
      i.otherFactors := by
  rfl

/-- 第23条时际边界实际参与第19条审查适用判断。 -/
theorem review_scope_exact (i : Input) :
    (reviewModel.expected i).comprehensiveReviewRequired =
      (temporalModel.expected i).and
        (claimApplicability i) := by
  rfl

/-- 施行日前受理的案件不进入本解释的时际适用范围。 -/
theorem acceptance_before_effective
    (i : Input) (d : CnLaw.TimePeriod.Ymd) (hv : d.valid = true)
    (h : d.toDay < 20260630) :
    temporalModel.expected
      { i with acceptanceDate := some d } = .negated := by
  have hn : ¬ 20260630 ≤ d.toDay := Nat.not_le.mpr h
  cases h₁ : i.newFirstInstance <;>
    cases h₂ : i.constructionContractDispute <;>
    simp [temporalModel, temporalApplicability,
      hv, hn, h₁, h₂, FactStatus.ofBool,
      FactStatus.all, FactStatus.and]

/-- 已核实的施行当日及以后受理日期满足日期边界。 -/
theorem acceptance_on_or_after_effective
    (i : Input) (d : CnLaw.TimePeriod.Ymd) (hv : d.valid = true)
    (hd : 20260630 ≤ d.toDay)
    (hf : i.newFirstInstance = .established)
    (hc : i.constructionContractDispute = .established) :
    temporalModel.expected
      { i with acceptanceDate := some d } = .established := by
  simp [temporalModel, temporalApplicability,
    hv, hd, hf, hc, FactStatus.ofBool,
    FactStatus.all, FactStatus.and]

/-- 日期未知而其余时际适用事实成立时，保留未知。 -/
theorem acceptance_unknown_preserved
    (i : Input)
    (hf : i.newFirstInstance = .established)
    (hc : i.constructionContractDispute = .established) :
    temporalModel.expected
      { i with acceptanceDate := none } = .undetermined := by
  simp [temporalModel, temporalApplicability,
    hf, hc, FactStatus.all, FactStatus.and]

theorem invalid_acceptance_date (i : Input) (d : CnLaw.TimePeriod.Ymd)
    (hv : d.valid = false) (hf : i.newFirstInstance = .established)
    (hc : i.constructionContractDispute = .established) :
    temporalModel.expected { i with acceptanceDate := some d } = .undetermined := by
  simp [temporalModel, temporalApplicability, hv, hf, hc, FactStatus.all, FactStatus.and]

/-- 不是新受理一审案件时，不适用本条过渡规则。 -/
theorem not_new_first_instance
    (i : Input) :
    temporalModel.expected
      { i with newFirstInstance := .negated } = .negated := by
  rfl

/--
四项审查因素及开放因素不作为启动综合裁判审查的门槛。

这仅是审查适用状态的独立性，不声称任何因素
对最终实体裁判没有法律意义。
-/
theorem review_scope_independent_of_factors
    (i : Input)
    (a s v p : FactStatus)
    (other : List (String × FactStatus)) :
    (reviewModel.expected {
      i with
      completionAcceptance := a
      priceSettlement := s
      assignmentValidity := v
      reasonableTransferPayment := p
      otherFactors := other
    }).comprehensiveReviewRequired =
      (reviewModel.expected i).comprehensiveReviewRequired := by
  rfl

/-- S2：改变合同效力输入必然改变对应审查信息。 -/
theorem assignment_validity_changes_review
    (i : Input) (a b : FactStatus)
    (h : a ≠ b) :
    reviewModel.expected { i with assignmentValidity := a } ≠
      reviewModel.expected { i with assignmentValidity := b } := by
  intro heq
  have hr :=
    congrArg
      (fun r : Review =>
        (r.listedFactors[2]?).map Prod.snd)
      heq
  change some a = some b at hr
  exact h (Option.some.inj hr)

/-- S2：改变合理转让款支付输入必然改变对应审查信息。 -/
theorem reasonable_payment_changes_review
    (i : Input) (a b : FactStatus)
    (h : a ≠ b) :
    reviewModel.expected
        { i with reasonableTransferPayment := a } ≠
      reviewModel.expected
        { i with reasonableTransferPayment := b } := by
  intro heq
  have hr :=
    congrArg
      (fun r : Review =>
        (r.listedFactors[3]?).map Prod.snd)
      heq
  change some a = some b at hr
  exact h (Option.some.inj hr)

/-- 合同效力未知与否定是不同的审查信息。 -/
theorem unknown_validity_not_negated (i : Input) :
    reviewModel.expected
        { i with assignmentValidity := .undetermined } ≠
      reviewModel.expected
        { i with assignmentValidity := .negated } := by
  exact assignment_validity_changes_review
    i .undetermined .negated (by decide)

/-- 合理转让款支付未知与否定是不同的审查信息。 -/
theorem unknown_payment_not_negated (i : Input) :
    reviewModel.expected
        { i with reasonableTransferPayment := .undetermined } ≠
      reviewModel.expected
        { i with reasonableTransferPayment := .negated } := by
  exact reasonable_payment_changes_review
    i .undetermined .negated (by decide)

/-- 综合裁判规则适用时，实际结果关联共享动作名单。 -/
theorem applicable_review_actions
    (i : Input)
    (h : (reviewModel.expected i).comprehensiveReviewRequired =
      .established) :
    (reviewModel.expected i).applicableActions =
      actionModel.expected := by
  change (temporalModel.expected i).and
    (claimApplicability i) = .established at h
  simp [reviewModel, review, h]

/-! ## 六、非空合成对照与反例 -/

/--
S1：同时提出折价价款与拍卖价款的优先受偿主张，
四项因素证据可以不同，其他因素继续保留。
-/
example :
    let i : Input :=
      ⟨some ⟨2026, 6, 30⟩,
        .established, .established,
        .established, .established,
        .established, .established,
        .established, .undetermined,
        .negated, .established,
        [("其他依法相关因素", .undetermined)]⟩
    (reviewModel.expected i).comprehensiveReviewRequired =
      .established ∧
    (reviewModel.expected i).listedFactors = [
      (.completionAcceptance, .established),
      (.priceSettlement, .undetermined),
      (.assignmentValidity, .negated),
      (.reasonableTransferPayment, .established)
    ] ∧
    (reviewModel.expected i).otherFactors =
      [("其他依法相关因素", .undetermined)] := by
  decide

/--
S1：折价和拍卖价款分别构成明列请求对象；
两者均已否定时不进入本条请求范围。
仅有未知对象时不提前认定不适用。
-/
example :
    let i : Input :=
      ⟨some ⟨2026, 6, 30⟩,
        .established, .established,
        .established, .established,
        .established, .negated,
        .established, .established,
        .established, .established, []⟩
    (reviewModel.expected i).comprehensiveReviewRequired =
      .established ∧
    (reviewModel.expected {
      i with
      discountProceeds := .negated
      auctionProceeds := .established
    }).comprehensiveReviewRequired = .established ∧
    (reviewModel.expected {
      i with
      discountProceeds := .negated
      auctionProceeds := .negated
    }).comprehensiveReviewRequired = .negated ∧
    (reviewModel.expected {
      i with
      discountProceeds := .undetermined
      auctionProceeds := .negated
    }).comprehensiveReviewRequired = .undetermined := by
  decide

/--
第23条边界：施行前、施行当日、施行后、日期缺失、
非新受理一审及案件性质不符。
-/
example :
    let i : Input :=
      ⟨some ⟨2026, 6, 30⟩,
        .established, .established,
        .established, .established,
        .established, .negated,
        .established, .established,
        .established, .established, []⟩
    (reviewModel.expected {
      i with acceptanceDate := some ⟨2026, 6, 29⟩
    }).comprehensiveReviewRequired = .negated ∧
    (reviewModel.expected i).comprehensiveReviewRequired =
      .established ∧
    (reviewModel.expected {
      i with acceptanceDate := some ⟨2026, 7, 1⟩
    }).comprehensiveReviewRequired = .established ∧
    (reviewModel.expected {
      i with acceptanceDate := none
    }).comprehensiveReviewRequired = .undetermined ∧
    (reviewModel.expected {
      i with newFirstInstance := .negated
    }).comprehensiveReviewRequired = .negated ∧
    (reviewModel.expected {
      i with constructionContractDispute := .negated
    }).comprehensiveReviewRequired = .negated := by
  decide

/--
S2：单独改变合同效力和付款状态，
检查全部六种替换对照，而不是只比较最终适用状态。
-/
example :
    let i : Input :=
      ⟨some ⟨2026, 6, 30⟩,
        .established, .established,
        .established, .established,
        .negated, .established,
        .established, .established,
        .established, .established, []⟩
    reviewModel.expected i ≠
      reviewModel.expected {
        i with assignmentValidity := .negated
      } ∧
    reviewModel.expected i ≠
      reviewModel.expected {
        i with assignmentValidity := .undetermined
      } ∧
    reviewModel.expected {
      i with assignmentValidity := .negated
    } ≠
      reviewModel.expected {
        i with assignmentValidity := .undetermined
      } ∧
    reviewModel.expected i ≠
      reviewModel.expected {
        i with reasonableTransferPayment := .negated
      } ∧
    reviewModel.expected i ≠
      reviewModel.expected {
        i with reasonableTransferPayment := .undetermined
      } ∧
    reviewModel.expected {
      i with reasonableTransferPayment := .negated
    } ≠
      reviewModel.expected {
        i with reasonableTransferPayment := .undetermined
      } := by
  decide

/--
反对把四项因素合取作为启动综合裁判的必要条件。

四项均为否定、均为未知或均为肯定时，
只要时际与请求类型符合，均进入综合裁判审查。
这不意味着三种案件的最终实体裁判相同。
-/
example :
    let i : Input :=
      ⟨some ⟨2026, 6, 30⟩,
        .established, .established,
        .established, .established,
        .established, .negated,
        .established, .established,
        .established, .established, []⟩
    (reviewModel.expected i).comprehensiveReviewRequired =
      .established ∧
    (reviewModel.expected {
      i with
      completionAcceptance := .negated
      priceSettlement := .negated
      assignmentValidity := .negated
      reasonableTransferPayment := .negated
    }).comprehensiveReviewRequired = .established ∧
    (reviewModel.expected {
      i with
      completionAcceptance := .undetermined
      priceSettlement := .undetermined
      assignmentValidity := .undetermined
      reasonableTransferPayment := .undetermined
    }).comprehensiveReviewRequired = .established ∧
    (reviewModel.expected {
      i with assertedAssignee := .undetermined
    }).comprehensiveReviewRequired = .undetermined := by
  decide

/--
锁定原文明列词项与实际类型化名单。
词项在版本原文中的存在性另由架构核验执行。
-/
example :
    factorMapping.entries = [
      ("建设工程是否竣工验收合格",
        [.completionAcceptance]),
      ("工程价款是否结算",
        [.priceSettlement]),
      ("债权转让合同是否有效",
        [.assignmentValidity]),
      ("受让人是否已经支付了合理转让款",
        [.reasonableTransferPayment])
    ] := by
  rfl

example :
    proceedsMapping.entries = [
      ("折价", [.discount]),
      ("拍卖", [.auction])
    ] ∧
    actionMapping.entries = [
      ("主张优先受偿", [.request]),
      ("作出裁判", [.decide])
    ] := by
  exact ⟨rfl, rfl⟩

end CnLaw.Semantics.PriorityAssignee
