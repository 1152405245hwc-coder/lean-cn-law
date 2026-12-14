import Std
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 建设工程价款优先受偿权：折价协议行权

法释〔2026〕12号第18、23条；
《民法典》第807条；
法释〔2020〕25号第35、38、39条。

解释二版别：2026-03-17；施行：2026-06-30。
民法典版别：2020-05-28；施行：2021-01-01。
解释一版别：2020-12-25；施行：2021-01-01。

S1：折价协议行权主张及四项法定条件。
S2：催告期限、折价时价值、证据未知及时际适用。

仅核验第18条所规定的折价协议行权主张。
不重新判断第17条、债权清偿顺位、分配金额、
一般行权期限、放弃限制或其他行权方式。

合理期限及基本相当均保留外部法律事实认定。
-/

namespace CnLaw.Semantics.PriorityDiscount

open CnLaw
open CnLaw.LawSource
open CnLaw.Interpretation
open CnLaw.TimePeriod (Ymd)
open CnLaw.Semantics.Shared.ActionVocabulary (Action)

/-! ## 1. 版本化法源 -/

@[legal_source]
def art18Source : SourceText where
  provision := {
    law := .pending "construction_contract_interp2"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（二）"
    edition := "2026-03-17"
    article := .ordinary 18
    paragraph := "1"
  }
  quotation :=
    "承包人依据其与发包人订立的折价协议主张已经行使民法典第八百零七条规定的建设工程价款优先受偿权，同时符合下列条件的，人民法院应予支持：\n" ++
    "（一）承包人施工的工程质量合格；\n" ++
    "（二）建设工程可以折价；\n" ++
    "（三）发包人逾期支付工程价款，经承包人催告后在合理期限内仍未支付；\n" ++
    "（四）折价金额与折价时建设工程的实际价值基本相当。"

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
def interp1Art35Source : SourceText where
  provision := {
    law := .pending "construction_contract_interp1"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（一）"
    edition := "2020-12-25"
    article := .ordinary 35
    paragraph := "1"
  }
  quotation :=
    "与发包人订立建设工程施工合同的承包人，依据民法典第八百零七条的规定请求其承建工程的价款就工程折价或者拍卖的价款优先受偿的，人民法院应予支持。"

@[legal_source]
def interp1Art38Source : SourceText where
  provision := {
    law := .pending "construction_contract_interp1"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（一）"
    edition := "2020-12-25"
    article := .ordinary 38
    paragraph := "1"
  }
  quotation :=
    "建设工程质量合格，承包人请求其承建工程的价款就工程折价或者拍卖的价款优先受偿的，人民法院应予支持。"

@[legal_source]
def interp1Art39Source : SourceText where
  provision := {
    law := .pending "construction_contract_interp1"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（一）"
    edition := "2020-12-25"
    article := .ordinary 39
    paragraph := "1"
  }
  quotation :=
    "未竣工的建设工程质量合格，承包人请求其承建工程的价款就其承建工程部分折价或者拍卖的价款优先受偿的，人民法院应予支持。"

/-! ## 2. 法定行权方式及共享动作适配 -/

/-- 第807条明列的两种工程变价行权方式。
催告是前置行为，不作为此处第三种变价行权方式。 -/
@[legal_model, legal_action]
inductive ExerciseRoute where
  | agreementDiscount
  | courtAuctionRequest
  deriving Repr, DecidableEq

def routeReading : Reading SourceText where
  source := art807Source
  methods := [.literal, .systematic]
  conclusion :=
    "区分承包人与发包人协议折价和承包人请求人民法院依法拍卖。"
  scopeNote :=
    "仅列第807条明示的两种变价路径，不以此否定依法可能成立的其他行权方式。"
  supporting := [
    {
      source := art18Source
      role := .authoritativeInterpretation
      scopeNote := "解释二第18条专门规定协议折价行权主张。"
    }
  ]
  externalFacts := [
    "承包人实际主张的行权路径",
    "双方订立协议或者提出拍卖请求的事实"
  ]

@[legal_model]
def routeList : LegalModel (List ExerciseRoute) where
  reading := routeReading
  expected := [.agreementDiscount, .courtAuctionRequest]

@[legal_model]
def routeMapping : LegalModel.EnumerationMapping routeList where
  entries := [
    ("与发包人协议将该工程折价", [.agreementDiscount]),
    ("请求人民法院将该工程依法拍卖", [.courtAuctionRequest])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by
    exact List.Perm.refl _

/-- 共享词汇只承载抽象动作成分；
conclude 不等于任意合同均构成行权，
request 不等于人民法院已经完成拍卖。 -/
@[legal_model]
def routeActionAdapter :
    LegalModel (ExerciseRoute → List Action) where
  reading := routeReading
  expected := fun route =>
    match route with
    | .agreementDiscount => [.conclude]
    | .courtAuctionRequest => [.request]

/-! ## 3. 第18条四项非动作条件 -/

/-- 四项法定构成条件，而非四种法律行为。 -/
@[legal_model, legal_non_action]
inductive DiscountCondition where
  | qualifiedQuality
  | discountableProject
  | overdueAfterDemand
  | substantialValueEquivalence
  deriving Repr, DecidableEq

def art18Reading : Reading SourceText where
  source := art18Source
  methods := [.literal, .systematic]
  conclusion :=
    "对承包人依据其与发包人订立的折价协议提出的已经行权主张，分别核验四项法定条件，全部成立时支持该条所规定的主张。"
  scopeNote :=
    "仅判断第18条折价协议行权条件；不独立确认优先权的其他成立、存续、顺位、分配及其他行权方式。"
  supporting := [
    {
      source := art807Source
      role := .relatedProvision
      scopeNote := "协议折价行权的民法典基础及拍卖路径区别。"
    },
    {
      source := art23p1Source
      role := .companionNorm
      scopeNote := "解释二施行日期。"
    },
    {
      source := art23p2Source
      role := .companionNorm
      scopeNote := "新受理一审案件的适用范围。"
    },
    {
      source := art23p3Source
      role := .companionNorm
      scopeNote := "与此前司法解释不一致时的衔接规则。"
    },
    {
      source := interp1Art35Source
      role := .companionNorm
      scopeNote := "核验与发包人订立施工合同的承包人主体。"
    },
    {
      source := interp1Art38Source
      role := .companionNorm
      scopeNote := "工程质量合格条件。"
    },
    {
      source := interp1Art39Source
      role := .companionNorm
      scopeNote := "质量合格不等于必须已经竣工。"
    }
  ]
  assumptions := [
    "采用三值证据表示：成立、不成立及未查明。",
    "催告、最后可履行时点及折价时点采用同一有序时间坐标。",
    "最后可履行时点为仍允许履行的最后时点，折价时点严格晚于该点才满足本时间判断。",
    "价值证据的基准时点是其所评价的工程价值时点，而非鉴定报告制作日期。"
  ]
  externalFacts := [
    "承包人主体及双方折价协议成立事实",
    "工程质量是否合格",
    "工程性质是否允许折价",
    "工程价款是否逾期未支付及承包人是否依法催告",
    "合理履行期限及届满时未支付的事实",
    "折价时建设工程实际价值与折价金额是否基本相当"
  ]

@[legal_model]
def conditionList : LegalModel (List DiscountCondition) where
  reading := art18Reading
  expected := [
    .qualifiedQuality,
    .discountableProject,
    .overdueAfterDemand,
    .substantialValueEquivalence
  ]

@[legal_model]
def conditionMapping :
    LegalModel.EnumerationMapping conditionList where
  entries := [
    ("承包人施工的工程质量合格", [.qualifiedQuality]),
    ("建设工程可以折价", [.discountableProject]),
    ("发包人逾期支付工程价款，经承包人催告后在合理期限内仍未支付",
      [.overdueAfterDemand]),
    ("折价金额与折价时建设工程的实际价值基本相当",
      [.substantialValueEquivalence])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by
    exact List.Perm.refl _

/-! ## 4. 个案事实与证据状态 -/

/--
`Option Bool` 的含义：

* `some true`：已经查明该事实成立；
* `some false`：已经查明该事实不成立；
* `none`：尚未查明。

时间坐标使用同一精度的非负整数。
本模块不从整数差值推定合理期限。

`valuationAsOf` 是价值认定的基准时点，
允许在折价之后出具针对折价时价值的追溯性鉴定。
-/
@[legal_model]
structure CaseFacts where
  newConstructionFirstInstance : Option Bool
  acceptedOn : Option Ymd
  claimedRoute : Option ExerciseRoute
  claimantContractor : Option Bool
  agreementEstablished : Option Bool
  qualityQualified : Option Bool
  projectDiscountable : Option Bool
  priceOverdueAndUnpaid : Option Bool
  contractorDemandEstablished : Option Bool
  unpaidAtDemandDeadline : Option Bool
  demandAt : Option Nat
  lastPermittedPaymentAt : Option Nat
  discountAt : Option Nat
  valuationAsOf : Option Nat
  substantiallyEquivalent : Option Bool
  deriving Repr, DecidableEq

/-- 通用三值合取，不独立承载法律规则。
已知反面事实优先；否则全部成立才返回成立。 -/
@[legal_auxiliary "通用三值证据合取，不定义具体法律条件"]
def evidenceAnd (a b : Option Bool) : Option Bool :=
  if a = some false ∨ b = some false then
    some false
  else if a = some true ∧ b = some true then
    some true
  else
    none

@[legal_auxiliary "通用三值合取的逻辑规格证明"]
theorem evidenceAnd_true_iff (a b : Option Bool) :
    evidenceAnd a b = some true ↔
      a = some true ∧ b = some true := by
  by_cases h : a = some false ∨ b = some false
  · rcases h with ha | hb
    · simp [evidenceAnd, ha]
    · simp [evidenceAnd, hb]
  · by_cases h' : a = some true ∧ b = some true
    · simp [evidenceAnd, h, h']
    · simp [evidenceAnd, h, h']

/-! ## 5. 第23条时际适用 -/

def temporalReading : Reading SourceText where
  source := art23p2Source
  methods := [.literal, .systematic]
  conclusion :=
    "以人民法院新受理一审建设工程施工合同纠纷案件的日期判断解释二适用范围。"
  scopeNote :=
    "2026-06-30当日及其后新受理的一审案件进入本解释适用范围；不以合同订立、折价或裁判日期替代受理日期。"
  supporting := [
    {
      source := art23p1Source
      role := .companionNorm
      scopeNote := "确定施行日并包含施行当日。"
    },
    {
      source := art23p3Source
      role := .companionNorm
      scopeNote := "适用域内保留与既往司法解释的衔接。"
    }
  ]
  externalFacts := [
    "是否为人民法院新受理的一审建设工程施工合同纠纷案件",
    "真实受理日期"
  ]

/-- 缺失或不合法的公历日期不推定为适用或不适用。 -/
@[legal_model]
def acceptanceDateEvidence :
    Option Ymd → Option Bool
  | none => none
  | some d =>
    if d.valid then
      some (decide (20260630 ≤ d.toDay))
    else
      none

@[legal_model]
def temporalScope (f : CaseFacts) : Option Bool :=
  evidenceAnd f.newConstructionFirstInstance
    (acceptanceDateEvidence f.acceptedOn)

@[legal_model]
def temporalModel :
    LegalModel (CaseFacts → Option Bool) where
  reading := temporalReading
  expected := temporalScope

/-- 其他行权路径仅退出第18条专题，不产生权利否定。 -/
@[legal_model]
def routeEvidence : Option ExerciseRoute → Option Bool
  | none => none
  | some .agreementDiscount => some true
  | some .courtAuctionRequest => some false

@[legal_model]
def scopeEvidence (f : CaseFacts) : Option Bool :=
  evidenceAnd (temporalModel.expected f)
    (routeEvidence f.claimedRoute)

/-! ## 6. 催告及合理期限的实际时间判断 -/

/--
只比较外部已经认定的法律时点。

截止点早于催告点属于不一致输入，返回未知。
截止点本身仍为可履行时点，不视为期限已过。
缺失时间信息不得推定期限已过。
-/
@[legal_model]
def demandTiming
    (demand lastPermitted discount : Option Nat) :
    Option Bool :=
  match demand, lastPermitted, discount with
  | some d, some last, some t =>
    if last < d then
      none
    else
      some (decide (last < t))
  | _, _, _ => none

/-- 第18条第（三）项的合并证据。

逾期未付、承包人催告、合理期限届满未付，
以及折价时点相对于履行截止点的关系，
均进入实际判断，而非仅作为说明文字。
-/
@[legal_model]
def overdueAfterDemandEvidence
    (f : CaseFacts) : Option Bool :=
  evidenceAnd f.priceOverdueAndUnpaid
    (evidenceAnd f.contractorDemandEstablished
      (evidenceAnd f.unpaidAtDemandDeadline
        (demandTiming f.demandAt
          f.lastPermittedPaymentAt f.discountAt)))

/-! ## 7. 折价时价值证据 -/

/--
基本相当由外部证据认定，不采用固定百分比。

仅接受针对折价时实际价值的比较结论。
其他时点的比较不能直接证明或否定折价时价值基本相当。
-/
@[legal_model]
def valueEvidence
    (discount asOf : Option Nat)
    (comparable : Option Bool) : Option Bool :=
  match discount, asOf with
  | some t, some v =>
    if t = v then comparable else none
  | _, _ => none

/-! ## 8. 实际法定条件映射及最终判断 -/

/-- 将四项类型化法定条件连接到个案证据。 -/
@[legal_model]
def conditionEvidence
    (f : CaseFacts) : DiscountCondition → Option Bool
  | .qualifiedQuality => f.qualityQualified
  | .discountableProject => f.projectDiscountable
  | .overdueAfterDemand => overdueAfterDemandEvidence f
  | .substantialValueEquivalence =>
    valueEvidence f.discountAt
      f.valuationAsOf f.substantiallyEquivalent

/-- 实际判断直接遍历版本化法定条件名单。 -/
@[legal_model]
def conditionsEvidence (f : CaseFacts) : Option Bool :=
  (conditionList.expected.map (conditionEvidence f)).foldr
    evidenceAnd (some true)

/--
输出 `(适用范围, 第18条主张是否具备支持条件)`。

* `(some true, some true)`：该条所规定的支持条件成立；
* `(some true, some false)`：至少一项相关条件已查明不成立；
* `(some true, none)`：证据不足；
* `(some false, none)`：超出本专题适用范围；
* `(none, none)`：适用范围尚未查明。

第二项不是对整个建设工程价款优先受偿权的最终裁判。
-/
@[legal_model]
def assess (f : CaseFacts) : Option Bool × Option Bool :=
  let scope := scopeEvidence f
  let merits :=
    if scope = some true then
      evidenceAnd f.claimantContractor
        (evidenceAnd f.agreementEstablished
          (conditionsEvidence f))
    else
      none
  (scope, merits)

/-- 实际模型，而非另行构造的平行判断接口。 -/
@[legal_model]
def discountModel :
    LegalModel (CaseFacts → Option Bool × Option Bool) where
  reading := art18Reading
  expected := assess

/-! ## 9. 全称证明：适用范围 -/

theorem art23_valid_acceptance
    (d : Ymd) (h : d.valid = true) :
    acceptanceDateEvidence (some d) =
      some (decide (20260630 ≤ d.toDay)) := by
  simp [acceptanceDateEvidence, h]

theorem art23_invalid_acceptance
    (d : Ymd) (h : d.valid = false) :
    acceptanceDateEvidence (some d) = none := by
  simp [acceptanceDateEvidence, h]

theorem art23_not_new_first_instance
    (f : CaseFacts)
    (h : f.newConstructionFirstInstance = some false) :
    temporalScope f = some false := by
  simp [temporalScope, evidenceAnd, h]

theorem outside_scope_no_merits
    (f : CaseFacts)
    (h : scopeEvidence f = some false) :
    assess f = (some false, none) := by
  simp [assess, h]

theorem unknown_scope_no_merits
    (f : CaseFacts)
    (h : scopeEvidence f = none) :
    assess f = (none, none) := by
  simp [assess, h]

theorem auction_outside_discount_assessment
    (f : CaseFacts)
    (h : f.claimedRoute = some .courtAuctionRequest) :
    assess f = (some false, none) := by
  have hs : scopeEvidence f = some false := by
    simp [scopeEvidence, routeEvidence, evidenceAnd, h]
  exact outside_scope_no_merits f hs

/-! ## 10. 全称证明：时间及价值证据 -/

theorem demand_timing_true_iff
    (d last t : Nat) (h : d ≤ last) :
    demandTiming (some d) (some last) (some t) =
      some true ↔ last < t := by
  simp [demandTiming, Nat.not_lt.mpr h]

theorem demand_deadline_itself_not_elapsed
    (d last : Nat) (h : d ≤ last) :
    demandTiming (some d) (some last) (some last) =
      some false := by
  simp [demandTiming, Nat.not_lt.mpr h]

theorem demand_inconsistent_chronology_unknown
    (d last t : Nat) (h : last < d) :
    demandTiming (some d) (some last) (some t) =
      none := by
  simp [demandTiming, h]

theorem missing_demand_deadline_unknown
    (d t : Option Nat) :
    demandTiming d none t = none := by
  cases d <;> cases t <;> rfl

theorem no_contractor_demand_fails_condition
    (f : CaseFacts)
    (h : f.contractorDemandEstablished = some false) :
    overdueAfterDemandEvidence f = some false := by
  simp [overdueAfterDemandEvidence, evidenceAnd, h]

theorem payment_within_deadline_fails_condition
    (f : CaseFacts)
    (h : f.unpaidAtDemandDeadline = some false) :
    overdueAfterDemandEvidence f = some false := by
  simp [overdueAfterDemandEvidence, evidenceAnd, h]

theorem value_at_discount_uses_external_finding
    (t : Nat) (finding : Option Bool) :
    valueEvidence (some t) (some t) finding =
      finding := by
  simp [valueEvidence]

theorem value_at_other_time_unknown
    (t v : Nat) (finding : Option Bool)
    (h : t ≠ v) :
    valueEvidence (some t) (some v) finding =
      none := by
  simp [valueEvidence, h]

theorem missing_valuation_time_unknown
    (t : Option Nat) (finding : Option Bool) :
    valueEvidence t none finding = none := by
  cases t <;> rfl

/-! ## 11. 全称证明：法定条件及法律效果 -/

theorem art18_conditions_true_iff (f : CaseFacts) :
    conditionsEvidence f = some true ↔
      conditionEvidence f .qualifiedQuality = some true ∧
      conditionEvidence f .discountableProject = some true ∧
      conditionEvidence f .overdueAfterDemand = some true ∧
      conditionEvidence f .substantialValueEquivalence =
        some true := by
  simp [conditionsEvidence, conditionList,
    evidenceAnd_true_iff]

theorem art18_support_iff (f : CaseFacts) :
    (assess f).2 = some true ↔
      scopeEvidence f = some true ∧
      f.claimantContractor = some true ∧
      f.agreementEstablished = some true ∧
      conditionsEvidence f = some true := by
  by_cases h : scopeEvidence f = some true
  · simp [assess, h, evidenceAnd_true_iff]
  · simp [assess, h]

/-- 对任意案件、任意一项法定条件，
支持结论都要求该项条件已查明成立。 -/
theorem every_condition_required
    (f : CaseFacts) (c : DiscountCondition)
    (h : (assess f).2 = some true) :
    conditionEvidence f c = some true := by
  have hall :=
    (art18_conditions_true_iff f).mp
      ((art18_support_iff f).mp h).2.2.2
  rcases hall with ⟨hq, hd, hn, hv⟩
  cases c with
  | qualifiedQuality => exact hq
  | discountableProject => exact hd
  | overdueAfterDemand => exact hn
  | substantialValueEquivalence => exact hv

theorem missing_or_refuted_condition_cannot_support
    (f : CaseFacts) (c : DiscountCondition)
    (h : conditionEvidence f c ≠ some true) :
    (assess f).2 ≠ some true := by
  intro hs
  exact h (every_condition_required f c hs)

/-- 已知四项条件均成立，且主体、协议和适用范围
均已查明时，产生第18条所规定的支持结论。 -/
theorem art18_all_conditions_support
    (f : CaseFacts)
    (hs : scopeEvidence f = some true)
    (hc : f.claimantContractor = some true)
    (ha : f.agreementEstablished = some true)
    (hq : conditionEvidence f .qualifiedQuality = some true)
    (hd : conditionEvidence f .discountableProject = some true)
    (hn : conditionEvidence f .overdueAfterDemand = some true)
    (hv : conditionEvidence f .substantialValueEquivalence =
      some true) :
    (assess f).2 = some true := by
  apply (art18_support_iff f).mpr
  refine ⟨hs, hc, ha, ?_⟩
  exact (art18_conditions_true_iff f).mpr ⟨hq, hd, hn, hv⟩

theorem bound_model_is_actual_assessment
    (f : CaseFacts) :
    discountModel.expected f = assess f :=
  rfl

/-! ## 12. 非空合成场景及反例

不引用虚构案件，不将例示时间差作为法定期限。
-/

/-- S1：正例、逐项缺失、明确不成立及主体协议对照。 -/
example :
    let f : CaseFacts := {
      newConstructionFirstInstance := some true
      acceptedOn := some ⟨2026, 6, 30⟩
      claimedRoute := some .agreementDiscount
      claimantContractor := some true
      agreementEstablished := some true
      qualityQualified := some true
      projectDiscountable := some true
      priceOverdueAndUnpaid := some true
      contractorDemandEstablished := some true
      unpaidAtDemandDeadline := some true
      demandAt := some 10
      lastPermittedPaymentAt := some 20
      discountAt := some 21
      valuationAsOf := some 21
      substantiallyEquivalent := some true
    }
    assess f = (some true, some true) ∧
    assess { f with qualityQualified := some false } =
      (some true, some false) ∧
    assess { f with qualityQualified := none } =
      (some true, none) ∧
    assess { f with projectDiscountable := some false } =
      (some true, some false) ∧
    assess { f with projectDiscountable := none } =
      (some true, none) ∧
    assess { f with priceOverdueAndUnpaid := some false } =
      (some true, some false) ∧
    assess { f with priceOverdueAndUnpaid := none } =
      (some true, none) ∧
    assess { f with contractorDemandEstablished := some false } =
      (some true, some false) ∧
    assess { f with contractorDemandEstablished := none } =
      (some true, none) ∧
    assess { f with unpaidAtDemandDeadline := some false } =
      (some true, some false) ∧
    assess { f with unpaidAtDemandDeadline := none } =
      (some true, none) ∧
    assess { f with substantiallyEquivalent := some false } =
      (some true, some false) ∧
    assess { f with substantiallyEquivalent := none } =
      (some true, none) ∧
    assess { f with claimantContractor := some false } =
      (some true, some false) ∧
    assess { f with claimantContractor := none } =
      (some true, none) ∧
    assess { f with agreementEstablished := some false } =
      (some true, some false) ∧
    assess { f with agreementEstablished := none } =
      (some true, none) := by
  dsimp only
  repeat' apply And.intro
  all_goals first | rfl | decide

/-- S2：催告前后、期限截止点、价值时点及适用日期。 -/
example :
    let f : CaseFacts := {
      newConstructionFirstInstance := some true
      acceptedOn := some ⟨2026, 6, 30⟩
      claimedRoute := some .agreementDiscount
      claimantContractor := some true
      agreementEstablished := some true
      qualityQualified := some true
      projectDiscountable := some true
      priceOverdueAndUnpaid := some true
      contractorDemandEstablished := some true
      unpaidAtDemandDeadline := some true
      demandAt := some 10
      lastPermittedPaymentAt := some 20
      discountAt := some 21
      valuationAsOf := some 21
      substantiallyEquivalent := some true
    }
    assess {
      f with
      discountAt := some 9
      valuationAsOf := some 9
    } = (some true, some false) ∧
    assess {
      f with
      discountAt := some 10
      valuationAsOf := some 10
    } = (some true, some false) ∧
    assess {
      f with
      discountAt := some 20
      valuationAsOf := some 20
    } = (some true, some false) ∧
    assess f = (some true, some true) ∧
    assess {
      f with
      discountAt := some 22
      valuationAsOf := some 22
    } = (some true, some true) ∧
    assess { f with valuationAsOf := some 20 } =
      (some true, none) ∧
    assess { f with valuationAsOf := some 22 } =
      (some true, none) ∧
    assess { f with valuationAsOf := none } =
      (some true, none) ∧
    assess { f with lastPermittedPaymentAt := none } =
      (some true, none) ∧
    assess { f with demandAt := none } =
      (some true, none) ∧
    assess { f with lastPermittedPaymentAt := some 9 } =
      (some true, none) ∧
    assess { f with acceptedOn := some ⟨2026, 6, 29⟩ } =
      (some false, none) ∧
    assess { f with acceptedOn := some ⟨2026, 7, 1⟩ } =
      (some true, some true) ∧
    assess { f with acceptedOn := some ⟨2026, 6, 31⟩ } =
      (none, none) ∧
    assess { f with acceptedOn := none } =
      (none, none) ∧
    assess { f with newConstructionFirstInstance := some false } =
      (some false, none) ∧
    assess { f with newConstructionFirstInstance := none } =
      (none, none) ∧
    assess { f with claimedRoute := some .courtAuctionRequest } =
      (some false, none) ∧
    assess { f with claimedRoute := none } =
      (none, none) ∧
    assess {
      f with
      qualityQualified := some false
      valuationAsOf := none
    } = (some true, some false) := by
  dsimp only
  repeat' apply And.intro
  all_goals first | rfl | decide

/-! ## 13. 明列映射及动作适配的内核锚 -/

example :
    conditionList.expected = [
      .qualifiedQuality,
      .discountableProject,
      .overdueAfterDemand,
      .substantialValueEquivalence
    ] := rfl

example :
    conditionMapping.entries = [
      ("承包人施工的工程质量合格", [.qualifiedQuality]),
      ("建设工程可以折价", [.discountableProject]),
      ("发包人逾期支付工程价款，经承包人催告后在合理期限内仍未支付",
        [.overdueAfterDemand]),
      ("折价金额与折价时建设工程的实际价值基本相当",
        [.substantialValueEquivalence])
    ] := rfl

example :
    routeMapping.entries = [
      ("与发包人协议将该工程折价", [.agreementDiscount]),
      ("请求人民法院将该工程依法拍卖", [.courtAuctionRequest])
    ] := rfl

example :
    routeActionAdapter.expected .agreementDiscount =
      [.conclude] ∧
    routeActionAdapter.expected .courtAuctionRequest =
      [.request] := by
  exact ⟨rfl, rfl⟩

end CnLaw.Semantics.PriorityDiscount
