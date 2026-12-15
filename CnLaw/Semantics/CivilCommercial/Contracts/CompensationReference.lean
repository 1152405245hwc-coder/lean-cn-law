import Std
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 无效建设工程施工合同的折价补偿参照范围

JG11：法释〔2026〕12号第11条、第23条。

配套依据：
- 民法典第793条第1款、第155条。
- 法释〔2020〕25号第24条。

解释二于2026-03-17通过，2026-06-29公布，
自2026-06-30起施行。

JG11-S1：分别核验五类明列参照内容。
JG11-S2：保留其他相关约定及证据未知，
不将五项明列内容解释为累积构成要件。

本模块只判断折价补偿参照路径及候选参照内容，
不恢复无效合同的效力，不直接确定补偿数额，
不替代法院对具体约定的审查与裁量。

不重复第10条比例法、第12条折价补偿协议、
第14条质量保证金规则及保证金管理办法计算。
-/

namespace CnLaw.Semantics.CompensationReference

open CnLaw
open CnLaw.LawSource
open CnLaw.Interpretation
open CnLaw.TimePeriod
  (Ymd TimeOutcome TimeUnknownReason)
open CnLaw.Semantics.Shared.ActionVocabulary (Action)

/-! ## 1. 版本化法源 -/

@[legal_source]
def art11Source : SourceText where
  provision := {
    law := .pending "construction_contract_interp2"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（二）"
    edition := "2026-03-17"
    article := .ordinary 11
    paragraph := "1"
  }
  quotation :=
    "民法典第七百九十三条第一款中的“参照合同关于工程价款的约定”，包括参照建设工程施工合同约定的工程价款金额、计价方式、支付时间、调整方法和结算方法等相关内容。"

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
def art793p1Source : SourceText where
  provision := {
    law := .registered "cn_03_001"
    edition := "2020-05-28"
    article := .ordinary 793
    paragraph := "1"
  }
  quotation :=
    "建设工程施工合同无效，但是建设工程经验收合格的，可以参照合同关于工程价款的约定折价补偿承包人。"

@[legal_source]
def art155Source : SourceText where
  provision := {
    law := .registered "cn_03_001"
    edition := "2020-05-28"
    article := .ordinary 155
    paragraph := "1"
  }
  quotation :=
    "无效的或者被撤销的民事法律行为自始没有法律约束力。"

@[legal_source]
def interp1Art24p1Source : SourceText where
  provision := {
    law := .pending "construction_contract_interp1"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律若干问题的解释（一）"
    edition := "2020-12-25"
    article := .ordinary 24
    paragraph := "1"
  }
  quotation :=
    "当事人就同一建设工程订立的数份建设工程施工合同均无效，但建设工程质量合格，一方当事人请求参照实际履行的合同关于工程价款的约定折价补偿承包人的，人民法院应予支持。"

@[legal_source]
def interp1Art24p2Source : SourceText where
  provision := {
    law := .pending "construction_contract_interp1"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律若干问题的解释（一）"
    edition := "2020-12-25"
    article := .ordinary 24
    paragraph := "2"
  }
  quotation :=
    "实际履行的合同难以确定，当事人请求参照最后签订的合同关于工程价款的约定折价补偿承包人的，人民法院应予支持。"

/-! ## 2. 法律解释 -/

def art11Reading : Reading SourceText where
  source := art11Source
  methods := [.literal, .systematic]
  conclusion :=
    "在民法典第793条第1款所规定的折价补偿参照路径中，工程价款金额、计价方式、支付时间、调整方法、结算方法以及其他相关约定均可进入参照审查；五项明列内容不是必须同时具备的条件。"
  scopeNote :=
    "仅判断参照路径及候选参照内容，不确认无效合同有效，不自动认定具体约定可直接执行，不确定最终折价补偿金额。"
  supporting := [
    ⟨art793p1Source, .relatedProvision,
      "无效施工合同且工程经验收合格时的折价补偿依据。"⟩,
    ⟨art155Source, .relatedProvision,
      "参照无效合同中的相关内容不等于恢复合同法律效力。"⟩,
    ⟨interp1Art24p1Source, .companionNorm,
      "数份合同均无效时，实际履行合同的参照对象选择规则。"⟩,
    ⟨interp1Art24p2Source, .companionNorm,
      "实际履行合同难以确定时的最后签订合同参照路径。"⟩,
    ⟨art23p1Source, .companionNorm,
      "解释二的施行日期。"⟩,
    ⟨art23p2Source, .companionNorm,
      "新受理一审建设工程施工合同纠纷案件的适用范围。"⟩,
    ⟨art23p3Source, .companionNorm,
      "与此前司法解释不一致时的衔接规则。"⟩
  ]
  assumptions := [
    "一次判断针对同一争议工程及依法确定的参照合同。",
    "五类明列内容分别核验，不设累积具备条件。",
    "其他相关约定采用开放输入，不将等相关内容解释为封闭列举。",
    "已否定事实与尚未查明事实分别表示。",
    "参照候选不等于最终裁判采用该内容。"
  ]
  externalFacts := [
    "建设工程施工合同是否无效。",
    "建设工程是否经验收合格。",
    "依法应选择何份合同作为参照对象及该合同具体内容。",
    "五类明列约定是否存在并对应争议工程价款。",
    "其他约定是否存在及其与工程价款的相关性。",
    "具体约定能否依法作为最终补偿依据及其适用方式。"
  ]

def temporalReading : Reading SourceText where
  source := art23p2Source
  methods := [.literal, .systematic]
  conclusion :=
    "2026年6月30日起人民法院新受理的一审建设工程施工合同纠纷案件适用解释二。"
  scopeNote :=
    "使用法院实际受理日期；超出本解释适用范围不等于当事人的实体请求不能成立。"
  supporting := [
    ⟨art23p1Source, .companionNorm,
      "施行当日纳入适用范围。"⟩,
    ⟨art23p3Source, .companionNorm,
      "保留与此前司法解释的衔接规则。"⟩
  ]
  assumptions := [
    "采用共享公历日期类型并先核验日期合法性。",
    "适用范围不明时不输出第11条实体判断。"
  ]
  externalFacts := [
    "是否属于新受理的一审建设工程施工合同纠纷案件。",
    "人民法院实际受理日期。"
  ]

/-! ## 3. 第11条明列参照内容 -/

/--
五项明列内容属于参照对象类别，而非五种独立法律动作。

其他相关内容通过开放输入表示，不伪造第六个
法定明列词项。
-/
@[legal_model, legal_non_action]
inductive ReferenceKind where
  | priceAmount
  | pricingMethod
  | paymentTime
  | adjustmentMethod
  | settlementMethod
  deriving DecidableEq, Repr

@[legal_model]
def referenceKindModel : LegalModel (List ReferenceKind) where
  reading := art11Reading
  expected := [
    .priceAmount,
    .pricingMethod,
    .paymentTime,
    .adjustmentMethod,
    .settlementMethod
  ]

@[legal_model]
def referenceKindMapping :
    LegalModel.EnumerationMapping referenceKindModel where
  entries := [
    ("工程价款金额", [.priceAmount]),
    ("计价方式", [.pricingMethod]),
    ("支付时间", [.paymentTime]),
    ("调整方法", [.adjustmentMethod]),
    ("结算方法", [.settlementMethod])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := List.Perm.refl _

/-! ## 4. 专题动作与共享动作适配 -/

/--
第11条规范的行为是对合同相关约定进行参照。

金额、计价方式、支付时间等为参照对象，
不是独立授予支付、变更或者结算权限。
-/
@[legal_model, legal_action]
inductive ReferenceAction where
  | referPriceTerms
  deriving DecidableEq, Repr

@[legal_model]
def referenceActionModel :
    LegalModel (List ReferenceAction) where
  reading := art11Reading
  expected := [.referPriceTerms]

@[legal_model]
def referenceActionMapping :
    LegalModel.EnumerationMapping referenceActionModel where
  entries := [
    ("参照合同关于工程价款的约定", [.referPriceTerms])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := List.Perm.refl _

/--
共享词汇没有专门的 refer 构造器。

这里仅将参照约定抽象为对补偿依据的评估行为，
不将其映射为直接判给补偿款的 award 动作。
-/
@[legal_model]
def actionAdapter :
    LegalModel (ReferenceAction → List Action) where
  reading := art11Reading
  expected := fun
    | .referPriceTerms => [.assess]

/-! ## 5. 个案证据与开放输入 -/

/--
其他相关约定的逐项证据。

identifier 是外部提供的约定标识，不从名称推定
其法律性质或者相关性。

agreed 与 priceRelated 分别表示约定存在的认定
及与争议工程价款相关性的认定。
-/
@[legal_model]
structure OtherTermEvidence where
  identifier : String
  agreed : Option Bool := none
  priceRelated : Option Bool := none
  deriving DecidableEq, Repr

/--
Option Bool 的三值证据约定：

- some true：事实已经获得肯定认定。
- some false：事实已经获得否定认定。
- none：事实尚未查明。

五类字段表示依法选定的参照合同中存在相应的、
与争议工程价款有关的约定。

字段未获肯定认定不表示整个折价补偿请求败诉。

otherTerms 是已提交的其他候选约定集合；
空列表不证明不存在其他约定。
-/
@[legal_model]
structure CaseFacts where
  newConstructionFirstInstance : Option Bool := none
  acceptedOn : Option Ymd := none

  contractInvalid : Option Bool := none
  acceptanceQualified : Option Bool := none

  priceAmount : Option Bool := none
  pricingMethod : Option Bool := none
  paymentTime : Option Bool := none
  adjustmentMethod : Option Bool := none
  settlementMethod : Option Bool := none

  otherTerms : List OtherTermEvidence := []

  deriving DecidableEq, Repr

/-! ## 6. 三值证据组合 -/

@[legal_auxiliary "通用三值证据合取，不独立规定法律构成要件"]
def evidenceAnd (a b : Option Bool) : Option Bool :=
  if a = some false ∨ b = some false then
    some false
  else if a = some true ∧ b = some true then
    some true
  else
    none

/-! ## 7. 第23条时际适用 -/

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

/-! ## 8. 第793条第1款的参照基础 -/

/--
仅判断民法典第793条第1款的折价补偿参照基础。

不附加五类合同约定必须齐备、合同全部履行、
特定合同形式或者固定计价方式等条件。
-/
@[legal_model]
def compensationBasis (f : CaseFacts) : Option Bool :=
  evidenceAnd f.contractInvalid f.acceptanceQualified

/--
明列参照类别与真实个案证据之间的桥接。
-/
@[legal_model]
def namedEvidence (f : CaseFacts) :
    ReferenceKind → Option Bool
  | .priceAmount => f.priceAmount
  | .pricingMethod => f.pricingMethod
  | .paymentTime => f.paymentTime
  | .adjustmentMethod => f.adjustmentMethod
  | .settlementMethod => f.settlementMethod

/--
其他相关约定不能仅因未被五项明列而排除，
也不能仅因当事人提出而自动纳入。

约定存在及相关性均由外部证据提供。
-/
@[legal_model]
def otherEvidence (t : OtherTermEvidence) : Option Bool :=
  evidenceAnd t.agreed t.priceRelated

/-! ## 9. 实际参照审查模型 -/

/--
ReferencePlan 表示进入第11条参照审查的内容。

named 与 other 中的证据状态：
- some true：候选内容获得相应证据支持；
- some false：候选内容被否定；
- none：候选内容尚待查明。

actions 表示参照审查行为及其共享动作抽象，
不是法院已经实施该行为的事实认定。

本类型不包含最终补偿金额、合同有效性确认
或者裁判支持全部请求的字段。
-/
@[legal_model]
structure ReferencePlan where
  named : List (ReferenceKind × Option Bool)
  other : List (String × Option Bool)
  actions : List (ReferenceAction × List Action)
  deriving DecidableEq, Repr

@[legal_model]
structure ReferenceAssessment where
  basis : Option Bool
  plan : Option ReferencePlan
  deriving DecidableEq, Repr

/--
按照明列类型逐项读取事实，同时保留开放输入。

没有针对其他约定标识的白名单，没有对五项
证据执行 all 检查，也不筛除未知候选。
-/
@[legal_model]
def referencePlan (f : CaseFacts) : ReferencePlan where
  named :=
    referenceKindModel.expected.map
      (fun k => (k, namedEvidence f k))
  other :=
    f.otherTerms.map
      (fun t => (t.identifier, otherEvidence t))
  actions :=
    referenceActionModel.expected.map
      (fun a => (a, actionAdapter.expected a))

/--
第一项是解释二适用范围。

第二项：
- none：尚未进入第11条实体参照审查；
- some assessment：已进入第11条实体条件核验。

assessment.basis 是第793条第1款的参照基础，
assessment.plan 仅在该基础已获肯定认定时产生。

plan = none 不等于实体请求被驳回。
-/
@[legal_model]
def assess (f : CaseFacts) :
    TimeOutcome Bool × Option ReferenceAssessment :=
  let scope := temporalModel.expected f
  (scope,
    match scope with
    | .determined true =>
      let basis := compensationBasis f
      some {
        basis := basis
        plan :=
          if basis = some true then
            some (referencePlan f)
          else
            none
      }
    | _ => none)

@[legal_model]
def compensationReferenceModel :
    LegalModel
      (CaseFacts →
        TimeOutcome Bool × Option ReferenceAssessment) where
  reading := art11Reading
  expected := assess

/-! ## 10. 全称证明：时际适用 -/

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

theorem art23_missing_acceptance
    (f : CaseFacts)
    (hn : f.newConstructionFirstInstance ≠ some false)
    (hd : f.acceptedOn = none) :
    temporalModel.expected f =
      .unknown .unverifiedFact := by
  simp [temporalModel, temporalScope, hn, hd]

theorem art23_invalid_acceptance
    (f : CaseFacts) (d : Ymd)
    (hn : f.newConstructionFirstInstance ≠ some false)
    (hd : f.acceptedOn = some d)
    (hv : d.valid = false) :
    temporalModel.expected f =
      .unknown .invalidDate := by
  simp [temporalModel, temporalScope, hn, hd, hv]

theorem art23_not_new_first_instance
    (f : CaseFacts)
    (hn : f.newConstructionFirstInstance = some false) :
    temporalModel.expected f = .determined false := by
  simp [temporalModel, temporalScope, hn]

theorem outside_scope_no_assessment
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined false) :
    compensationReferenceModel.expected f =
      (.determined false, none) := by
  simp [compensationReferenceModel, assess, hs]

theorem unknown_scope_no_assessment
    (f : CaseFacts) (r : TimeUnknownReason)
    (hs : temporalModel.expected f = .unknown r) :
    compensationReferenceModel.expected f =
      (.unknown r, none) := by
  simp [compensationReferenceModel, assess, hs]

/-! ## 11. 全称证明：参照基础 -/

theorem art793_basis_iff (f : CaseFacts) :
    compensationBasis f = some true ↔
      f.contractInvalid = some true ∧
        f.acceptanceQualified = some true := by
  by_cases h :
      f.contractInvalid = some false ∨
        f.acceptanceQualified = some false
  · rcases h with hi | hq
    · simp [compensationBasis, evidenceAnd, hi]
    · simp [compensationBasis, evidenceAnd, hq]
  · by_cases ht :
        f.contractInvalid = some true ∧
          f.acceptanceQualified = some true
    · simp [compensationBasis, evidenceAnd, h, ht]
    · simp [compensationBasis, evidenceAnd, h, ht]

theorem art793_refuted_invalidity
    (f : CaseFacts)
    (hi : f.contractInvalid = some false) :
    compensationBasis f = some false := by
  simp [compensationBasis, evidenceAnd, hi]

theorem art793_refuted_acceptance
    (f : CaseFacts)
    (hq : f.acceptanceQualified = some false) :
    compensationBasis f = some false := by
  simp [compensationBasis, evidenceAnd, hq]

theorem art793_unknown_invalidity
    (f : CaseFacts)
    (hi : f.contractInvalid = none)
    (hq : f.acceptanceQualified = some true) :
    compensationBasis f = none := by
  simp [compensationBasis, evidenceAnd, hi, hq]

theorem art793_unknown_acceptance
    (f : CaseFacts)
    (hi : f.contractInvalid = some true)
    (hq : f.acceptanceQualified = none) :
    compensationBasis f = none := by
  simp [compensationBasis, evidenceAnd, hi, hq]

/--
进入参照审查不要求五项明列约定全部存在。
-/
theorem art11_eligible_any_terms
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (hi : f.contractInvalid = some true)
    (hq : f.acceptanceQualified = some true) :
    compensationReferenceModel.expected f =
      (.determined true,
        some ⟨some true, some (referencePlan f)⟩) := by
  have hb : compensationBasis f = some true :=
    (art793_basis_iff f).mpr ⟨hi, hq⟩
  simp [compensationReferenceModel, assess, hs, hb]

theorem art11_unconfirmed_basis_no_plan
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (hb : compensationBasis f ≠ some true) :
    compensationReferenceModel.expected f =
      (.determined true,
        some ⟨compensationBasis f, none⟩) := by
  simp [compensationReferenceModel, assess, hs, hb]

/--
实际参照计划只能在第793条第1款的两项基础
已经获得肯定认定时产生。

因此，参照计划的存在不可能被模型当作
施工合同有效的见证。
-/
theorem art11_plan_requires_invalidity
    (f : CaseFacts) (p : ReferencePlan)
    (h :
      (compensationReferenceModel.expected f).2.bind
        (fun a => a.plan) = some p) :
    f.contractInvalid = some true ∧
      f.acceptanceQualified = some true := by
  cases hs : temporalModel.expected f with
  | unknown r =>
    simp [compensationReferenceModel, assess, hs] at h
  | determined b =>
    cases b with
    | false =>
      simp [compensationReferenceModel, assess, hs] at h
    | true =>
      by_cases hb : compensationBasis f = some true
      · exact (art793_basis_iff f).mp hb
      · simp [compensationReferenceModel, assess, hs, hb] at h

/-! ## 12. 全称证明：明列内容及开放范围 -/

/--
实际综合模型逐项保留五种明列内容的证据状态。

没有使用第一项存在与否代替其他项目的核验。
-/
theorem art11_named_items
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (hi : f.contractInvalid = some true)
    (hq : f.acceptanceQualified = some true) :
    (compensationReferenceModel.expected f).2.bind
      (fun a => a.plan.map (fun p => p.named)) =
        some [
          (.priceAmount, f.priceAmount),
          (.pricingMethod, f.pricingMethod),
          (.paymentTime, f.paymentTime),
          (.adjustmentMethod, f.adjustmentMethod),
          (.settlementMethod, f.settlementMethod)
        ] := by
  rw [art11_eligible_any_terms f hs hi hq]
  rfl

/--
其他相关约定的开放输入全部保留。

本定理对任意长度的候选列表成立，
不要求候选属于五个明列类别。
-/
theorem art11_open_other_terms
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (hi : f.contractInvalid = some true)
    (hq : f.acceptanceQualified = some true) :
    (compensationReferenceModel.expected f).2.bind
      (fun a => a.plan.map (fun p => p.other)) =
        some (f.otherTerms.map
          (fun t => (t.identifier, otherEvidence t))) := by
  rw [art11_eligible_any_terms f hs hi hq]
  rfl

theorem other_term_confirmed
    (t : OtherTermEvidence)
    (ha : t.agreed = some true)
    (hr : t.priceRelated = some true) :
    otherEvidence t = some true := by
  simp [otherEvidence, evidenceAnd, ha, hr]

theorem other_term_not_related
    (t : OtherTermEvidence)
    (hr : t.priceRelated = some false) :
    otherEvidence t = some false := by
  simp [otherEvidence, evidenceAnd, hr]

theorem other_term_not_agreed
    (t : OtherTermEvidence)
    (ha : t.agreed = some false) :
    otherEvidence t = some false := by
  simp [otherEvidence, evidenceAnd, ha]

theorem other_term_unknown_relevance
    (t : OtherTermEvidence)
    (ha : t.agreed = some true)
    (hr : t.priceRelated = none) :
    otherEvidence t = none := by
  simp [otherEvidence, evidenceAnd, ha, hr]

theorem other_term_unknown_agreement
    (t : OtherTermEvidence)
    (ha : t.agreed = none)
    (hr : t.priceRelated = some true) :
    otherEvidence t = none := by
  simp [otherEvidence, evidenceAnd, ha, hr]

/--
实际参照计划使用专题动作及共享动作适配，
而不是只在独立元数据中声明该动作。
-/
theorem art11_action_bridge
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (hi : f.contractInvalid = some true)
    (hq : f.acceptanceQualified = some true) :
    (compensationReferenceModel.expected f).2.bind
      (fun a => a.plan.map (fun p => p.actions)) =
        some [(.referPriceTerms, [.assess])] := by
  rw [art11_eligible_any_terms f hs hi hq]
  rfl

/-! ## 13. 非空合成场景 -/

@[legal_auxiliary "仅供非空反例使用的合成案件事实，不是默认法律事实"]
private def witness : CaseFacts where
  newConstructionFirstInstance := some true
  acceptedOn := some ⟨2026, 6, 30⟩
  contractInvalid := some true
  acceptanceQualified := some true
  priceAmount := some false
  pricingMethod := some false
  paymentTime := some false
  adjustmentMethod := some false
  settlementMethod := some false
  otherTerms := [
    ⟨"其他与工程价款相关的约定", some true, some true⟩
  ]

/--
JG11-S1：五类内容分别改变一项证据。

每次只有一类明列约定获肯定认定，
其他四类不存在不阻断参照审查。
-/
example :
    let cases : List CaseFacts := [
      { witness with priceAmount := some true },
      { witness with pricingMethod := some true },
      { witness with paymentTime := some true },
      { witness with adjustmentMethod := some true },
      { witness with settlementMethod := some true }
    ]
    cases.map
      (fun f =>
        (compensationReferenceModel.expected f).2.bind
          (fun a => a.plan.map (fun p => p.named))) =
      [
        some [
          (.priceAmount, some true),
          (.pricingMethod, some false),
          (.paymentTime, some false),
          (.adjustmentMethod, some false),
          (.settlementMethod, some false)
        ],
        some [
          (.priceAmount, some false),
          (.pricingMethod, some true),
          (.paymentTime, some false),
          (.adjustmentMethod, some false),
          (.settlementMethod, some false)
        ],
        some [
          (.priceAmount, some false),
          (.pricingMethod, some false),
          (.paymentTime, some true),
          (.adjustmentMethod, some false),
          (.settlementMethod, some false)
        ],
        some [
          (.priceAmount, some false),
          (.pricingMethod, some false),
          (.paymentTime, some false),
          (.adjustmentMethod, some true),
          (.settlementMethod, some false)
        ],
        some [
          (.priceAmount, some false),
          (.pricingMethod, some false),
          (.paymentTime, some false),
          (.adjustmentMethod, some false),
          (.settlementMethod, some true)
        ]
      ] := by
  dsimp only
  first | rfl | decide

/--
五项分别保留证据未知与已经否定的差别。
-/
example :
    (compensationReferenceModel.expected {
      witness with
      priceAmount := none
      pricingMethod := some true
      paymentTime := none
      adjustmentMethod := some false
      settlementMethod := some true
    }).2.bind
      (fun a => a.plan.map (fun p => p.named)) =
        some [
          (.priceAmount, none),
          (.pricingMethod, some true),
          (.paymentTime, none),
          (.adjustmentMethod, some false),
          (.settlementMethod, some true)
        ] := by
  first | rfl | decide

/--
JG11-S2：五项明列内容全部不存在，
仍然可以核验其他相关约定。
-/
example :
    compensationReferenceModel.expected witness =
      (.determined true,
        some {
          basis := some true
          plan := some {
            named := [
              (.priceAmount, some false),
              (.pricingMethod, some false),
              (.paymentTime, some false),
              (.adjustmentMethod, some false),
              (.settlementMethod, some false)
            ]
            other := [
              ("其他与工程价款相关的约定", some true)
            ]
            actions := [(.referPriceTerms, [.assess])]
          }
        }) := by
  first | rfl | decide

/--
开放候选项：相关、无关、相关性未知、
约定存在未知、已经否定存在。
-/
example :
    (compensationReferenceModel.expected {
      witness with otherTerms := [
        ⟨"候选甲", some true, some true⟩,
        ⟨"候选乙", some true, some false⟩,
        ⟨"候选丙", some true, none⟩,
        ⟨"候选丁", none, some true⟩,
        ⟨"候选戊", some false, some true⟩
      ]
    }).2.bind
      (fun a => a.plan.map (fun p => p.other)) =
        some [
          ("候选甲", some true),
          ("候选乙", some false),
          ("候选丙", none),
          ("候选丁", none),
          ("候选戊", some false)
        ] := by
  first | rfl | decide

/--
没有提交任何其他候选约定不阻断参照基础，
也不自动证明具体补偿金额。
-/
example :
    (compensationReferenceModel.expected {
      witness with otherTerms := []
    }).2.bind
      (fun a => a.plan.map (fun p => p.other)) =
        some [] := by
  first | rfl | decide

/-! ## 14. 实体基础及证据边界 -/

example :
    compensationReferenceModel.expected {
      witness with contractInvalid := some false
    } =
      (.determined true, some ⟨some false, none⟩) ∧
    compensationReferenceModel.expected {
      witness with acceptanceQualified := some false
    } =
      (.determined true, some ⟨some false, none⟩) ∧
    compensationReferenceModel.expected {
      witness with contractInvalid := none
    } =
      (.determined true, some ⟨none, none⟩) ∧
    compensationReferenceModel.expected {
      witness with acceptanceQualified := none
    } =
      (.determined true, some ⟨none, none⟩) ∧
    compensationReferenceModel.expected {
      witness with
      contractInvalid := none
      acceptanceQualified := some false
    } =
      (.determined true, some ⟨some false, none⟩) := by
  repeat' apply And.intro
  all_goals first | rfl | decide

/-! ## 15. 第23条具体边界 -/

example :
    compensationReferenceModel.expected {
      witness with acceptedOn := some ⟨2026, 6, 29⟩
    } =
      (.determined false, none) ∧
    (compensationReferenceModel.expected witness).1 =
      .determined true ∧
    compensationReferenceModel.expected {
      witness with acceptedOn := none
    } =
      (.unknown .unverifiedFact, none) ∧
    compensationReferenceModel.expected {
      witness with acceptedOn := some ⟨2026, 6, 31⟩
    } =
      (.unknown .invalidDate, none) ∧
    compensationReferenceModel.expected {
      witness with acceptedOn := some ⟨2026, 2, 29⟩
    } =
      (.unknown .invalidDate, none) ∧
    compensationReferenceModel.expected {
      witness with newConstructionFirstInstance := none
    } =
      (.unknown .unverifiedFact, none) ∧
    compensationReferenceModel.expected {
      witness with newConstructionFirstInstance := some false
    } =
      (.determined false, none) := by
  repeat' apply And.intro
  all_goals first | rfl | decide

/-! ## 16. 法源词项与枚举内核锚 -/

example :
    referenceKindModel.expected = [
      .priceAmount,
      .pricingMethod,
      .paymentTime,
      .adjustmentMethod,
      .settlementMethod
    ] := rfl

example :
    referenceKindMapping.entries = [
      ("工程价款金额", [.priceAmount]),
      ("计价方式", [.pricingMethod]),
      ("支付时间", [.paymentTime]),
      ("调整方法", [.adjustmentMethod]),
      ("结算方法", [.settlementMethod])
    ] := rfl

example :
    referenceActionMapping.entries = [
      ("参照合同关于工程价款的约定", [.referPriceTerms])
    ] := rfl

example :
    actionAdapter.expected .referPriceTerms = [.assess] :=
  rfl

example :
    art11Source.quotation =
      "民法典第七百九十三条第一款中的“参照合同关于工程价款的约定”，包括参照建设工程施工合同约定的工程价款金额、计价方式、支付时间、调整方法和结算方法等相关内容。" :=
  rfl

end CnLaw.Semantics.CompensationReference
