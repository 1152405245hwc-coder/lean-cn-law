import Std
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 建设工程价款优先受偿权：行使期限起算日

JG21：法释〔2026〕12号第21条、第23条。

配套依据：
- 《中华人民共和国民法典》第807条。
- 法释〔2020〕25号第41条。

解释二：2026-03-17通过，2026-06-29公布，
2026-06-30施行。

S1：原合同约定给付日期，因客观原因协商变更。
S2：原合同未约定或者约定不明，结算协议明确给付日期。

仅核验第21条规定的起算日主张。
不重新确定一般优先受偿权成立条件、期限长度、
期限届满日、清偿顺位、金额或分配结果。

未满足本条特别规定不等于实体权利不成立。
-/

namespace CnLaw.Semantics.PriorityDueDate

open CnLaw
open CnLaw.LawSource
open CnLaw.Interpretation
open CnLaw.TimePeriod
  (Ymd TimeOutcome TimeUnknownReason)
open CnLaw.Semantics.Shared.ActionVocabulary (Action)

/-! ## 1. 版本化法源 -/

@[legal_source]
def art21p1Source : SourceText where
  provision := {
    law := .pending "construction_contract_interp2"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（二）"
    edition := "2026-03-17"
    article := .ordinary 21
    paragraph := "1"
  }
  quotation :=
    "建设工程施工合同约定了发包人应当给付工程价款日期，当事人因工期顺延等客观原因协商变更给付日期，承包人主张自变更后的应当给付工程价款之日起算建设工程价款优先受偿权行使期限的，人民法院应予支持。"

@[legal_source]
def art21p2Source : SourceText where
  provision := {
    law := .pending "construction_contract_interp2"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（二）"
    edition := "2026-03-17"
    article := .ordinary 21
    paragraph := "2"
  }
  quotation :=
    "建设工程施工合同未约定发包人应当给付工程价款日期或者约定不明，但是当事人在结算协议中明确约定了应当给付工程价款日期，承包人主张自该日起算建设工程价款优先受偿权行使期限的，人民法院应予支持。"

@[legal_source]
def art23p1Source : SourceText where
  provision := {
    law := .pending "construction_contract_interp2"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（二）"
    edition := "2026-03-17"
    article := .ordinary 23
    paragraph := "1"
  }
  quotation := "本解释自2026年6月30日起施行。"

@[legal_source]
def art23p2Source : SourceText where
  provision := {
    law := .pending "construction_contract_interp2"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（二）"
    edition := "2026-03-17"
    article := .ordinary 23
    paragraph := "2"
  }
  quotation :=
    "本解释施行后，人民法院新受理的一审建设工程施工合同纠纷案件，适用本解释。"

@[legal_source]
def art23p3Source : SourceText where
  provision := {
    law := .pending "construction_contract_interp2"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（二）"
    edition := "2026-03-17"
    article := .ordinary 23
    paragraph := "3"
  }
  quotation :=
    "本解释施行后，最高人民法院以前发布的司法解释与本解释不一致的，以本解释为准。"

@[legal_source]
def art807Source : SourceText where
  provision := {
    law := .registered "cn_03_001"
    edition := "2020-05-28"
    article := .ordinary 807
    paragraph := "1"
  }
  quotation :=
    "发包人未按照约定支付价款的，承包人可以催告发包人在合理期限内支付价款。发包人逾期不支付的，除根据建设工程的性质不宜折价、拍卖外，承包人可以与发包人协议将该工程折价，也可以请求人民法院将该工程依法拍卖。建设工程的价款就该工程折价或者拍卖的价款优先受偿。"

@[legal_source]
def interp1Art41Source : SourceText where
  provision := {
    law := .pending "construction_contract_interp1"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（一）"
    edition := "2020-12-25"
    article := .ordinary 41
    paragraph := "1"
  }
  quotation :=
    "承包人应当在合理期限内行使建设工程价款优先受偿权，但最长不得超过十八个月，自发包人应当给付建设工程价款之日起算。"

/-! ## 2. 法律解释与适用范围 -/

def art21Reading : Reading SourceText where
  source := art21p1Source
  methods := [.literal, .systematic]
  conclusion :=
    "原合同约定给付日期且因客观原因协商变更的，支持承包人按照变更后的应付日期起算的主张；原未约定或者约定不明且结算协议明确给付日期的，支持承包人按照该应付日期起算的主张。"
  scopeNote :=
    "仅确定第21条两款特别规定所支持的起算日，不决定整个优先受偿权成立、存续、期限届满或顺位分配。"
  supporting := [
    ⟨art21p2Source, .companionNorm,
      "原合同未约定或者约定不明时的独立结算协议路径。"⟩,
    ⟨art23p1Source, .companionNorm,
      "解释二的施行日期。"⟩,
    ⟨art23p2Source, .companionNorm,
      "新受理一审建设工程施工合同纠纷案件的适用边界。"⟩,
    ⟨art23p3Source, .companionNorm,
      "适用范围内与此前司法解释不一致时的衔接规则。"⟩,
    ⟨art807Source, .relatedProvision,
      "建设工程价款优先受偿权的民法典基础。"⟩,
    ⟨interp1Art41Source, .companionNorm,
      "一般行使期限以应当给付建设工程价款之日起算。"⟩
  ]
  assumptions := [
    "一次判断针对同一争议工程价款及对应的起算日主张。",
    "原合同日期约定的法律状态与证据缺失分别表示。",
    "日期采用共享公历Ymd并核验合法性。",
    "明确否定的必要条件与未查明的必要条件分别处理。",
    "不设定其他默认起算日期。",
    "第1款的变更不预设必须向后推迟。"
  ]
  externalFacts := [
    "承包人主体及其对相应起算日的主张。",
    "原合同是否明确约定给付日期。",
    "客观原因及其与给付日期变更之间的关联。",
    "双方是否协商一致变更给付日期。",
    "结算协议是否明确约定应当给付工程价款日期。",
    "合同约定、变更约定及结算协议的法律效力与具体内容。",
    "存在多期付款或者多个争议工程价款时的对应关系。"
  ]

def temporalReading : Reading SourceText where
  source := art23p2Source
  methods := [.literal, .systematic]
  conclusion :=
    "2026年6月30日起人民法院新受理的一审建设工程施工合同纠纷案件适用解释二。"
  scopeNote :=
    "使用法院实际受理日期而非合同订立、协议签署、起诉或者裁判日期；不对范围之外案件作实体否定。"
  supporting := [
    ⟨art23p1Source, .companionNorm,
      "施行当日属于适用范围。"⟩,
    ⟨art23p3Source, .companionNorm,
      "保留新旧解释的衔接规则。"⟩
  ]
  assumptions := [
    "先核验公历日期合法性，再比较受理日期。"
  ]
  externalFacts := [
    "是否为法院新受理的一审建设工程施工合同纠纷案件。",
    "实际受理日期。"
  ]

/-! ## 3. 原合同给付日期的明列法律状态 -/

/--
三种原合同约定状态。

证据未知由 `Option OriginalTerm` 的 `none` 表示，
不作为法条明列的第四种合同约定状态。
-/
@[legal_model, legal_non_action]
inductive OriginalTerm where
  | specified
  | notAgreed
  | unclear
  deriving DecidableEq, Repr

@[legal_model]
def originalTermModel : LegalModel (List OriginalTerm) where
  reading := art21Reading
  expected := [.specified, .notAgreed, .unclear]

@[legal_model]
def originalTermMapping :
    LegalModel.EnumerationMapping originalTermModel where
  entries := [
    ("约定了发包人应当给付工程价款日期",
      [.specified]),
    ("未约定发包人应当给付工程价款日期",
      [.notAgreed]),
    ("约定不明", [.unclear])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := List.Perm.refl _

/-! ## 4. 法律动作及共享动作适配 -/

/--
第21条两款所明示的协议行为及相应起算日主张。

两种主张的法律对象不同，尽管均映射到共享 request。
共享动作适配不合并两种具体法律判断。
-/
@[legal_model, legal_action]
inductive DueDateAction where
  | negotiateChange
  | specifyInSettlement
  | claimChangedStart
  | claimSettlementStart
  deriving DecidableEq, Repr

@[legal_model]
def actionModel : LegalModel (List DueDateAction) where
  reading := art21Reading
  expected := [
    .negotiateChange,
    .specifyInSettlement,
    .claimChangedStart,
    .claimSettlementStart
  ]

@[legal_model]
def actionMapping :
    LegalModel.EnumerationMapping actionModel where
  entries := [
    ("协商变更给付日期", [.negotiateChange]),
    ("在结算协议中明确约定了应当给付工程价款日期",
      [.specifyInSettlement]),
    ("承包人主张自变更后的应当给付工程价款之日起算建设工程价款优先受偿权行使期限",
      [.claimChangedStart]),
    ("承包人主张自该日起算建设工程价款优先受偿权行使期限",
      [.claimSettlementStart])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := List.Perm.refl _

@[legal_model]
def actionAdapter :
    LegalModel (DueDateAction → List Action) where
  reading := art21Reading
  expected := fun a =>
    match a with
    | .negotiateChange => [.conclude, .change]
    | .specifyInSettlement => [.conclude]
    | .claimChangedStart => [.request]
    | .claimSettlementStart => [.request]

/-! ## 5. 个案事实与证据输入 -/

/--
`Option Bool` 的证据约定：

- `some true`：已经肯定认定。
- `some false`：已经否定认定。
- `none`：尚未查明。

`objectiveCause` 指客观原因及其与日期变更的关联
已经获得相应认定，而不只是存在某项客观事件。

`changedByAgreement` 指双方协商一致作出具有相应
法律效果的给付日期变更，而非单方通知。

`settlementDateAgreed` 指双方在结算协议中明确约定
具有相应法律效果的工程价款给付日期。

两个 claim 字段分别对应承包人就具体候选给付日期
提出的起算日主张，不是一般性优先受偿权主张。

`signedOn` 仅保留结算协议签署日期。
签署日期不替代约定给付日期。
-/
@[legal_model]
structure CaseFacts where
  newConstructionFirstInstance : Option Bool := none
  acceptedOn : Option Ymd := none
  claimantContractor : Option Bool := none

  originalTerm : Option OriginalTerm := none
  originalDue : Option Ymd := none

  objectiveCause : Option Bool := none
  changedByAgreement : Option Bool := none
  changedDue : Option Ymd := none
  claimChangedStart : Option Bool := none

  settlementDateAgreed : Option Bool := none
  signedOn : Option Ymd := none
  settlementDue : Option Ymd := none
  claimSettlementStart : Option Bool := none

  deriving DecidableEq, Repr

/-! ## 6. 通用证据组合 -/

@[legal_auxiliary "通用三值证据合取，不独立规定法律构成要件"]
def evidenceAnd (a b : Option Bool) : Option Bool :=
  if a = some false ∨ b = some false then
    some false
  else if a = some true ∧ b = some true then
    some true
  else
    none

@[legal_auxiliary "通用三值证据合取的逻辑规格"]
theorem evidenceAnd_true_iff (a b : Option Bool) :
    evidenceAnd a b = some true ↔
      a = some true ∧ b = some true := by
  by_cases h : a = some false ∨ b = some false
  · rcases h with ha | hb
    · simp [evidenceAnd, ha]
    · simp [evidenceAnd, hb]
  · by_cases ht : a = some true ∧ b = some true
    · simp [evidenceAnd, h, ht]
    · simp [evidenceAnd, h, ht]

/--
通用三值证据门控。

已查明条件不成立时，不产生所请求的候选结果；
证据未知时保留未知；
全部确认时传递后续日期核验结果。

此函数不定义何种法律条件属于必要条件。
-/
@[legal_auxiliary "通用三值证据与可选核验结果的组合"]
def gated {α : Type}
    (e : Option Bool)
    (result : TimeOutcome (Option α)) :
    TimeOutcome (Option α) :=
  match e with
  | some true => result
  | some false => .determined none
  | none => .unknown .unverifiedFact

/-! ## 7. 第23条时际适用 -/

/--
已明确不是新受理一审建设工程施工合同纠纷案件，
或者有效受理日期早于施行日，退出本解释适用范围。

缺失日期与非法日期保留不同未知原因。
-/
@[legal_model]
def temporalScope (f : CaseFacts) : TimeOutcome Bool :=
  if f.newConstructionFirstInstance = some false then
    .determined false
  else
    match f.acceptedOn with
    | none => .unknown .unverifiedFact
    | some d =>
      if d.valid then
        if 20260630 ≤ d.toDay then
          if f.newConstructionFirstInstance = some true then
            .determined true
          else
            .unknown .unverifiedFact
        else
          .determined false
      else
        .unknown .invalidDate

@[legal_model]
def temporalModel :
    LegalModel (CaseFacts → TimeOutcome Bool) where
  reading := temporalReading
  expected := temporalScope

/-! ## 8. 实际法律动作证据桥接 -/

@[legal_model]
def actionEvidence
    (f : CaseFacts) : DueDateAction → Option Bool
  | .negotiateChange => f.changedByAgreement
  | .specifyInSettlement => f.settlementDateAgreed
  | .claimChangedStart => f.claimChangedStart
  | .claimSettlementStart => f.claimSettlementStart

/--
第21条第1款的主体、原因、协商变更及相应主张。

原合同约定状态由后续实际分支选择。
日期合法性由 checkedChange 独立核验。
-/
@[legal_model]
def changedEvidence (f : CaseFacts) : Option Bool :=
  evidenceAnd f.claimantContractor
    (evidenceAnd f.objectiveCause
      (evidenceAnd
        (actionEvidence f .negotiateChange)
        (actionEvidence f .claimChangedStart)))

/--
第21条第2款不要求第1款的客观原因及变更合意。

仅核验主体、结算协议明确日期及相应主张。
-/
@[legal_model]
def settlementEvidence (f : CaseFacts) : Option Bool :=
  evidenceAnd f.claimantContractor
    (evidenceAnd
      (actionEvidence f .specifyInSettlement)
      (actionEvidence f .claimSettlementStart))

/-! ## 9. 日期选择与有效性核验 -/

/--
第1款候选起算日。

原日期与变更日期均须能在本模型中核验。
无法提供具体日期时保留未知，不作实体否定。

新旧日期相同不能作为日期已经发生变更的正面见证。
不要求新日期必须晚于旧日期。
-/
@[legal_model]
def checkedChange
    (f : CaseFacts) : TimeOutcome (Option Ymd) :=
  match f.originalDue, f.changedDue with
  | some old, some new =>
    if old.valid && new.valid then
      if old = new then
        .determined none
      else
        .determined (some new)
    else
      .unknown .invalidDate
  | _, _ => .unknown .unverifiedFact

/--
第2款候选起算日。

结算协议签署日期不参与候选起算日选择。
签署日期缺失或者录入错误不能自动变成应付日期。
-/
@[legal_model]
def checkedSettlement
    (f : CaseFacts) : TimeOutcome (Option Ymd) :=
  match f.settlementDue with
  | none => .unknown .unverifiedFact
  | some d =>
    if d.valid then
      .determined (some d)
    else
      .unknown .invalidDate

/-! ## 10. 两款统一实际判断 -/

@[legal_model]
def assessWithinScope
    (f : CaseFacts) : TimeOutcome (Option Ymd) :=
  match f.originalTerm with
  | none => .unknown .unverifiedFact
  | some .specified =>
    gated (changedEvidence f) (checkedChange f)
  | some .notAgreed =>
    gated (settlementEvidence f) (checkedSettlement f)
  | some .unclear =>
    gated (settlementEvidence f) (checkedSettlement f)

/--
返回 `(第23条适用判断, 第21条起算日判断)`。

第一项：
- determined true：进入本解释适用范围。
- determined false：不属于该解释适用范围。
- unknown：适用事实不足或日期不合法。

第二项：
- none：未进入本条实体条件核验。
- some (determined (some d))：支持以 d 为起算日。
- some (determined none)：本条特别支持条件未满足。
- some (unknown reason)：尚不能确定本条起算日。

不存在默认使用原合同日期、签署日期、受理日期、
竣工日期或者起诉日期的兜底分支。
-/
@[legal_model]
def assess (f : CaseFacts) :
    TimeOutcome Bool ×
      Option (TimeOutcome (Option Ymd)) :=
  let scope := temporalModel.expected f
  (scope,
    match scope with
    | .determined true => some (assessWithinScope f)
    | _ => none)

/--
第21条两款共享的实际规范模型。

使用一个综合结果保存两个互斥原合同状态下的判断，
不以多个同型绑定重复登记相同规范判断。
-/
@[legal_model]
def startDateModel :
    LegalModel
      (CaseFacts →
        TimeOutcome Bool ×
          Option (TimeOutcome (Option Ymd))) where
  reading := art21Reading
  expected := assess

/-! ## 11. 第23条全称定理 -/

theorem art23_valid_acceptance
    (f : CaseFacts) (d : Ymd)
    (hn : f.newConstructionFirstInstance = some true)
    (hd : f.acceptedOn = some d)
    (hv : d.valid = true) :
    temporalModel.expected f =
      .determined (decide (20260630 ≤ d.toDay)) := by
  by_cases h : 20260630 ≤ d.toDay
  · simp [temporalModel, temporalScope, hn, hd, hv, h]
  · simp [temporalModel, temporalScope, hn, hd, hv, h]

theorem art23_invalid_acceptance
    (f : CaseFacts) (d : Ymd)
    (hn : f.newConstructionFirstInstance = some true)
    (hd : f.acceptedOn = some d)
    (hv : d.valid = false) :
    temporalModel.expected f =
      .unknown .invalidDate := by
  simp [temporalModel, temporalScope, hn, hd, hv]

theorem art23_missing_acceptance
    (f : CaseFacts)
    (hn : f.newConstructionFirstInstance = some true)
    (hd : f.acceptedOn = none) :
    temporalModel.expected f =
      .unknown .unverifiedFact := by
  simp [temporalModel, temporalScope, hn, hd]

theorem art23_not_new_first_instance
    (f : CaseFacts)
    (h : f.newConstructionFirstInstance = some false) :
    temporalModel.expected f = .determined false := by
  simp [temporalModel, temporalScope, h]

theorem outside_scope_no_start
    (f : CaseFacts)
    (h : temporalModel.expected f = .determined false) :
    startDateModel.expected f =
      (.determined false, none) := by
  simp [startDateModel, assess, h]

theorem unknown_scope_no_start
    (f : CaseFacts) (r : TimeUnknownReason)
    (h : temporalModel.expected f = .unknown r) :
    startDateModel.expected f =
      (.unknown r, none) := by
  simp [startDateModel, assess, h]

/-! ## 12. 第21条第1款全称定理 -/

theorem changedEvidence_true_iff (f : CaseFacts) :
    changedEvidence f = some true ↔
      f.claimantContractor = some true ∧
      f.objectiveCause = some true ∧
      f.changedByAgreement = some true ∧
      f.claimChangedStart = some true := by
  simp only [
    changedEvidence,
    actionEvidence,
    evidenceAnd_true_iff
  ]

/-- 第1款任意案件的完整分支规格。 -/
theorem art21p1_branch
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (ht : f.originalTerm = some .specified) :
    startDateModel.expected f =
      (.determined true,
        some (gated
          (changedEvidence f)
          (checkedChange f))) := by
  simp [
    startDateModel, assess,
    assessWithinScope, hs, ht
  ]

/--
任意合法新旧日期、客观原因、合意和相应主张
均已查明时，支持以实际变更后的给付日期起算。
-/
theorem art21p1_support
    (f : CaseFacts) (old new : Ymd)
    (hs : temporalModel.expected f = .determined true)
    (ht : f.originalTerm = some .specified)
    (hc : f.claimantContractor = some true)
    (hr : f.objectiveCause = some true)
    (ha : f.changedByAgreement = some true)
    (hq : f.claimChangedStart = some true)
    (ho : f.originalDue = some old)
    (hn : f.changedDue = some new)
    (hov : old.valid = true)
    (hnv : new.valid = true)
    (hne : old ≠ new) :
    startDateModel.expected f =
      (.determined true,
        some (.determined (some new))) := by
  have he : changedEvidence f = some true :=
    (changedEvidence_true_iff f).mpr
      ⟨hc, hr, ha, hq⟩
  rw [art21p1_branch f hs ht]
  simp [gated, he, checkedChange, ho, hn, hov, hnv, hne]

/-- 单方通知且已查明未达成协商一致。 -/
theorem art21p1_unilateral_change
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (ht : f.originalTerm = some .specified)
    (ha : f.changedByAgreement = some false) :
    startDateModel.expected f =
      (.determined true,
        some (.determined none)) := by
  rw [art21p1_branch f hs ht]
  simp [changedEvidence, actionEvidence,
    evidenceAnd, gated, ha]

/-- 已查明不存在第1款所要求的客观原因。 -/
theorem art21p1_no_objective_cause
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (ht : f.originalTerm = some .specified)
    (hr : f.objectiveCause = some false) :
    startDateModel.expected f =
      (.determined true,
        some (.determined none)) := by
  rw [art21p1_branch f hs ht]
  simp [changedEvidence, actionEvidence,
    evidenceAnd, gated, hr]

/-- 缺乏客观原因证据与原因已被否定不同。 -/
theorem art21p1_unknown_cause
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (ht : f.originalTerm = some .specified)
    (hc : f.claimantContractor = some true)
    (hr : f.objectiveCause = none)
    (ha : f.changedByAgreement = some true)
    (hq : f.claimChangedStart = some true) :
    startDateModel.expected f =
      (.determined true,
        some (.unknown .unverifiedFact)) := by
  rw [art21p1_branch f hs ht]
  simp [changedEvidence, actionEvidence,
    evidenceAnd, gated, hc, hr, ha, hq]

theorem art21p1_unknown_agreement
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (ht : f.originalTerm = some .specified)
    (hc : f.claimantContractor = some true)
    (hr : f.objectiveCause = some true)
    (ha : f.changedByAgreement = none)
    (hq : f.claimChangedStart = some true) :
    startDateModel.expected f =
      (.determined true,
        some (.unknown .unverifiedFact)) := by
  rw [art21p1_branch f hs ht]
  simp [changedEvidence, actionEvidence,
    evidenceAnd, gated, hc, hr, ha, hq]

/-- 没有提出相应主张时，不自动生成支持结论。 -/
theorem art21p1_no_claim
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (ht : f.originalTerm = some .specified)
    (hq : f.claimChangedStart = some false) :
    startDateModel.expected f =
      (.determined true,
        some (.determined none)) := by
  rw [art21p1_branch f hs ht]
  simp [changedEvidence, actionEvidence,
    evidenceAnd, gated, hq]

theorem art21p1_invalid_changed_date
    (f : CaseFacts) (old new : Ymd)
    (hs : temporalModel.expected f = .determined true)
    (ht : f.originalTerm = some .specified)
    (he : changedEvidence f = some true)
    (ho : f.originalDue = some old)
    (hn : f.changedDue = some new)
    (hv : new.valid = false) :
    startDateModel.expected f =
      (.determined true,
        some (.unknown .invalidDate)) := by
  rw [art21p1_branch f hs ht]
  simp [gated, he, checkedChange, ho, hn, hv]

theorem art21p1_same_date_not_changed
    (f : CaseFacts) (d : Ymd)
    (hs : temporalModel.expected f = .determined true)
    (ht : f.originalTerm = some .specified)
    (he : changedEvidence f = some true)
    (ho : f.originalDue = some d)
    (hn : f.changedDue = some d)
    (hv : d.valid = true) :
    startDateModel.expected f =
      (.determined true,
        some (.determined none)) := by
  rw [art21p1_branch f hs ht]
  simp [gated, he, checkedChange, ho, hn, hv]

/-! ## 13. 第21条第2款全称定理 -/

theorem settlementEvidence_true_iff (f : CaseFacts) :
    settlementEvidence f = some true ↔
      f.claimantContractor = some true ∧
      f.settlementDateAgreed = some true ∧
      f.claimSettlementStart = some true := by
  simp only [
    settlementEvidence,
    actionEvidence,
    evidenceAnd_true_iff
  ]

/-- 未约定与约定不明进入同一第2款判断。 -/
theorem art21p2_branch
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (ht :
      f.originalTerm = some .notAgreed ∨
      f.originalTerm = some .unclear) :
    startDateModel.expected f =
      (.determined true,
        some (gated
          (settlementEvidence f)
          (checkedSettlement f))) := by
  rcases ht with ht | ht
  · simp [startDateModel, assess,
      assessWithinScope, hs, ht]
  · simp [startDateModel, assess,
      assessWithinScope, hs, ht]

theorem art21p2_support
    (f : CaseFacts) (d : Ymd)
    (hs : temporalModel.expected f = .determined true)
    (ht :
      f.originalTerm = some .notAgreed ∨
      f.originalTerm = some .unclear)
    (hc : f.claimantContractor = some true)
    (ha : f.settlementDateAgreed = some true)
    (hq : f.claimSettlementStart = some true)
    (hd : f.settlementDue = some d)
    (hv : d.valid = true) :
    startDateModel.expected f =
      (.determined true,
        some (.determined (some d))) := by
  have he : settlementEvidence f = some true :=
    (settlementEvidence_true_iff f).mpr
      ⟨hc, ha, hq⟩
  rw [art21p2_branch f hs ht]
  simp [gated, he, checkedSettlement, hd, hv]

/-- 第2款不从签署日期推定给付日期。 -/
theorem settlement_signature_irrelevant
    (f : CaseFacts) (s : Option Ymd) :
    startDateModel.expected { f with signedOn := s } =
      startDateModel.expected f := by
  rfl

theorem art21p2_no_explicit_date
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (ht :
      f.originalTerm = some .notAgreed ∨
      f.originalTerm = some .unclear)
    (ha : f.settlementDateAgreed = some false) :
    startDateModel.expected f =
      (.determined true,
        some (.determined none)) := by
  rw [art21p2_branch f hs ht]
  simp [settlementEvidence, actionEvidence,
    evidenceAnd, gated, ha]

theorem art21p2_missing_date
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (ht :
      f.originalTerm = some .notAgreed ∨
      f.originalTerm = some .unclear)
    (he : settlementEvidence f = some true)
    (hd : f.settlementDue = none) :
    startDateModel.expected f =
      (.determined true,
        some (.unknown .unverifiedFact)) := by
  rw [art21p2_branch f hs ht]
  simp [gated, he, checkedSettlement, hd]

theorem art21p2_invalid_date
    (f : CaseFacts) (d : Ymd)
    (hs : temporalModel.expected f = .determined true)
    (ht :
      f.originalTerm = some .notAgreed ∨
      f.originalTerm = some .unclear)
    (he : settlementEvidence f = some true)
    (hd : f.settlementDue = some d)
    (hv : d.valid = false) :
    startDateModel.expected f =
      (.determined true,
        some (.unknown .invalidDate)) := by
  rw [art21p2_branch f hs ht]
  simp [gated, he, checkedSettlement, hd, hv]

theorem art21p2_unknown_agreement
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (ht :
      f.originalTerm = some .notAgreed ∨
      f.originalTerm = some .unclear)
    (hc : f.claimantContractor = some true)
    (ha : f.settlementDateAgreed = none)
    (hq : f.claimSettlementStart = some true) :
    startDateModel.expected f =
      (.determined true,
        some (.unknown .unverifiedFact)) := by
  rw [art21p2_branch f hs ht]
  simp [settlementEvidence, actionEvidence,
    evidenceAnd, gated, hc, ha, hq]

theorem art21p2_no_claim
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (ht :
      f.originalTerm = some .notAgreed ∨
      f.originalTerm = some .unclear)
    (hq : f.claimSettlementStart = some false) :
    startDateModel.expected f =
      (.determined true,
        some (.determined none)) := by
  rw [art21p2_branch f hs ht]
  simp [settlementEvidence, actionEvidence,
    evidenceAnd, gated, hq]

/-! ## 14. 两路径共同证据边界 -/

/--
不能把原合同约定情况尚未查明，
推定为已经查明没有约定或者约定不明。
-/
theorem unknown_original_term_no_default
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (ht : f.originalTerm = none) :
    startDateModel.expected f =
      (.determined true,
        some (.unknown .unverifiedFact)) := by
  simp [startDateModel, assess,
    assessWithinScope, hs, ht]

theorem refuted_contractor_no_support
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (hc : f.claimantContractor = some false)
    (ht : f.originalTerm ≠ none) :
    startDateModel.expected f =
      (.determined true,
        some (.determined none)) := by
  cases h : f.originalTerm with
  | none => exact False.elim (ht h)
  | some term =>
    cases term <;>
      simp [startDateModel, assess,
        assessWithinScope, hs, h,
        changedEvidence, settlementEvidence,
        evidenceAnd, gated, hc]

theorem bound_model_is_actual_assessment
    (f : CaseFacts) :
    startDateModel.expected f = assess f :=
  rfl

/-! ## 15. S1 非空合成场景 -/

/--
7月1日原应付，因客观原因协商改为8月1日。
只改变相应证据或者日期，比较实际模型结果。
-/
example :
    let f : CaseFacts := {
      newConstructionFirstInstance := some true
      acceptedOn := some ⟨2026, 6, 30⟩
      claimantContractor := some true
      originalTerm := some .specified
      originalDue := some ⟨2026, 7, 1⟩
      objectiveCause := some true
      changedByAgreement := some true
      changedDue := some ⟨2026, 8, 1⟩
      claimChangedStart := some true
    }
    startDateModel.expected f =
      (.determined true,
        some (.determined (some ⟨2026, 8, 1⟩))) ∧
    startDateModel.expected {
      f with changedByAgreement := some false
    } =
      (.determined true, some (.determined none)) ∧
    startDateModel.expected {
      f with changedByAgreement := none
    } =
      (.determined true,
        some (.unknown .unverifiedFact)) ∧
    startDateModel.expected {
      f with objectiveCause := some false
    } =
      (.determined true, some (.determined none)) ∧
    startDateModel.expected {
      f with objectiveCause := none
    } =
      (.determined true,
        some (.unknown .unverifiedFact)) ∧
    startDateModel.expected {
      f with claimChangedStart := some false
    } =
      (.determined true, some (.determined none)) ∧
    startDateModel.expected {
      f with claimChangedStart := none
    } =
      (.determined true,
        some (.unknown .unverifiedFact)) ∧
    startDateModel.expected {
      f with changedDue := none
    } =
      (.determined true,
        some (.unknown .unverifiedFact)) ∧
    startDateModel.expected {
      f with changedDue := some ⟨2026, 8, 32⟩
    } =
      (.determined true,
        some (.unknown .invalidDate)) ∧
    startDateModel.expected {
      f with changedDue := some ⟨2026, 7, 1⟩
    } =
      (.determined true, some (.determined none)) ∧
    startDateModel.expected {
      f with changedDue := some ⟨2026, 6, 30⟩
    } =
      (.determined true,
        some (.determined (some ⟨2026, 6, 30⟩))) := by
  dsimp only
  repeat' apply And.intro
  all_goals first | rfl | decide

/-! ## 16. S2 非空合成场景 -/

/--
9月1日签署结算协议，约定10月1日给付。

原合同未约定及约定不明均支持该路径；
原合同状态缺证不被推定为未约定。
-/
example :
    let f : CaseFacts := {
      newConstructionFirstInstance := some true
      acceptedOn := some ⟨2026, 10, 2⟩
      claimantContractor := some true
      originalTerm := some .notAgreed
      settlementDateAgreed := some true
      signedOn := some ⟨2026, 9, 1⟩
      settlementDue := some ⟨2026, 10, 1⟩
      claimSettlementStart := some true
    }
    startDateModel.expected f =
      (.determined true,
        some (.determined (some ⟨2026, 10, 1⟩))) ∧
    startDateModel.expected {
      f with originalTerm := some .unclear
    } =
      (.determined true,
        some (.determined (some ⟨2026, 10, 1⟩))) ∧
    startDateModel.expected {
      f with originalTerm := none
    } =
      (.determined true,
        some (.unknown .unverifiedFact)) ∧
    startDateModel.expected {
      f with signedOn := some ⟨2026, 9, 2⟩
    } =
      (.determined true,
        some (.determined (some ⟨2026, 10, 1⟩))) ∧
    startDateModel.expected {
      f with signedOn := none
    } =
      (.determined true,
        some (.determined (some ⟨2026, 10, 1⟩))) ∧
    startDateModel.expected {
      f with settlementDateAgreed := some false
    } =
      (.determined true, some (.determined none)) ∧
    startDateModel.expected {
      f with settlementDateAgreed := none
    } =
      (.determined true,
        some (.unknown .unverifiedFact)) ∧
    startDateModel.expected {
      f with settlementDue := none
    } =
      (.determined true,
        some (.unknown .unverifiedFact)) ∧
    startDateModel.expected {
      f with settlementDue := some ⟨2026, 2, 29⟩
    } =
      (.determined true,
        some (.unknown .invalidDate)) ∧
    startDateModel.expected {
      f with claimSettlementStart := some false
    } =
      (.determined true, some (.determined none)) ∧
    startDateModel.expected {
      f with claimSettlementStart := none
    } =
      (.determined true,
        some (.unknown .unverifiedFact)) ∧
    startDateModel.expected {
      f with objectiveCause := some false
    } =
      (.determined true,
        some (.determined (some ⟨2026, 10, 1⟩))) ∧
    startDateModel.expected {
      f with
      originalTerm := some .specified
      originalDue := some ⟨2026, 7, 1⟩
    } =
      (.determined true,
        some (.unknown .unverifiedFact)) := by
  dsimp only
  repeat' apply And.intro
  all_goals first | rfl | decide

/-! ## 17. 施行边界与缺证反例 -/

example :
    let f : CaseFacts := {
      newConstructionFirstInstance := some true
      acceptedOn := some ⟨2026, 6, 30⟩
      claimantContractor := some true
      originalTerm := some .specified
      originalDue := some ⟨2026, 7, 1⟩
      objectiveCause := some true
      changedByAgreement := some true
      changedDue := some ⟨2026, 8, 1⟩
      claimChangedStart := some true
    }
    startDateModel.expected {
      f with acceptedOn := some ⟨2026, 6, 29⟩
    } =
      (.determined false, none) ∧
    startDateModel.expected f =
      (.determined true,
        some (.determined (some ⟨2026, 8, 1⟩))) ∧
    startDateModel.expected {
      f with acceptedOn := none
    } =
      (.unknown .unverifiedFact, none) ∧
    startDateModel.expected {
      f with acceptedOn := some ⟨2026, 6, 31⟩
    } =
      (.unknown .invalidDate, none) ∧
    startDateModel.expected {
      f with newConstructionFirstInstance := none
    } =
      (.unknown .unverifiedFact, none) ∧
    startDateModel.expected {
      f with newConstructionFirstInstance := some false
    } =
      (.determined false, none) ∧
    startDateModel.expected {
      f with claimantContractor := none
    } =
      (.determined true,
        some (.unknown .unverifiedFact)) ∧
    startDateModel.expected {
      f with claimantContractor := some false
    } =
      (.determined true,
        some (.determined none)) := by
  dsimp only
  repeat' apply And.intro
  all_goals first | rfl | decide

/-! ## 18. 枚举原文与共享动作内核锚 -/

example :
    originalTermModel.expected =
      [.specified, .notAgreed, .unclear] :=
  rfl

example :
    originalTermMapping.entries = [
      ("约定了发包人应当给付工程价款日期",
        [.specified]),
      ("未约定发包人应当给付工程价款日期",
        [.notAgreed]),
      ("约定不明", [.unclear])
    ] :=
  rfl

example :
    actionMapping.entries = [
      ("协商变更给付日期", [.negotiateChange]),
      ("在结算协议中明确约定了应当给付工程价款日期",
        [.specifyInSettlement]),
      ("承包人主张自变更后的应当给付工程价款之日起算建设工程价款优先受偿权行使期限",
        [.claimChangedStart]),
      ("承包人主张自该日起算建设工程价款优先受偿权行使期限",
        [.claimSettlementStart])
    ] :=
  rfl

example :
    actionAdapter.expected .negotiateChange =
      [.conclude, .change] ∧
    actionAdapter.expected .specifyInSettlement =
      [.conclude] ∧
    actionAdapter.expected .claimChangedStart =
      [.request] ∧
    actionAdapter.expected .claimSettlementStart =
      [.request] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end CnLaw.Semantics.PriorityDueDate
