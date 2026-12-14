import Std
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 建设工程施工合同：固定价格与工程价款调整

JG9 — 法释〔2026〕12号第9条、第23条。

基线：f9dcd6bc908a8b45fbc9f2315cadbc388396db5b
PR：#2004
分支：feat/construction-settlement-rules

解释二通过日期：2026-03-17。
公布日期：2026-06-29。
施行日期：2026-06-30。

JG9-S1：
固定价格结算、约定建设工期内人工费及主要建筑材料
价格重大变化与相应调价请求。

JG9-S2：
当事人另有约定、民法典第533条情势变更及缺证。
排除第9条不予支持规则，不等于判准调整工程价款。

不计算调价金额，不重新实现第10条比例法，
不处理质量保证金、优先受偿顺位或造价鉴定程序。
-/

namespace CnLaw.Semantics.FixedPriceAdjustment

open CnLaw
open CnLaw.LawSource
open CnLaw.Interpretation
open CnLaw.TimePeriod (Ymd TimeOutcome)
open CnLaw.Semantics.Shared.ActionVocabulary (Action)

/-! ## 1. 版本化法源 -/

@[legal_source]
def art9Source : SourceText where
  provision := {
    law := .pending "construction_contract_interp2"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（二）"
    edition := "2026-03-17"
    article := .ordinary 9
    paragraph := "1"
  }
  quotation :=
    "建设工程施工合同约定按照固定价格结算工程价款，当事人以约定的建设工期内人工费、主要建筑材料价格发生重大变化为由请求调整工程价款的，人民法院不予支持，但是当事人另有约定或者符合民法典第五百三十三条关于情势变更规定的除外。"

@[legal_source]
def art23p1Source : SourceText where
  provision := {
    law := .pending "construction_contract_interp2"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（二）"
    edition := "2026-03-17"
    article := .ordinary 23
    paragraph := "1"
  }
  quotation :=
    "本解释自2026年6月30日起施行。"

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
def art533p1Source : SourceText where
  provision := {
    law := .registered "cn_03_001"
    edition := "2020-05-28"
    article := .ordinary 533
    paragraph := "1"
  }
  quotation :=
    "合同成立后，合同的基础条件发生了当事人在订立合同时无法预见的、不属于商业风险的重大变化，继续履行合同对于当事人一方明显不公平的，受不利影响的当事人可以与对方重新协商；在合理期限内协商不成的，当事人可以请求人民法院或者仲裁机构变更或者解除合同。"

@[legal_source]
def art533p2Source : SourceText where
  provision := {
    law := .registered "cn_03_001"
    edition := "2020-05-28"
    article := .ordinary 533
    paragraph := "2"
  }
  quotation :=
    "人民法院或者仲裁机构应当结合案件的实际情况，根据公平原则变更或者解除合同。"

@[legal_source]
def art543Source : SourceText where
  provision := {
    law := .registered "cn_03_001"
    edition := "2020-05-28"
    article := .ordinary 543
    paragraph := "1"
  }
  quotation :=
    "当事人协商一致，可以变更合同。"

@[legal_source]
def interp1Art28Source : SourceText where
  provision := {
    law := .pending "construction_contract_interp1"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（一）"
    edition := "2020-12-25"
    article := .ordinary 28
    paragraph := "1"
  }
  quotation :=
    "当事人约定按照固定价结算工程价款，一方当事人请求对建设工程造价进行鉴定的，人民法院不予支持。"

/-! ## 2. 法律解释 -/

def art9Reading : Reading SourceText where
  source := art9Source
  methods := [.literal, .systematic, .purposive]
  conclusion :=
    "固定价格结算的建设工程施工合同，当事人以约定建设工期内人工费或者主要建筑材料价格重大变化为由请求调整工程价款，且不存在本条两项例外时，适用不予支持规则。"
  scopeNote :=
    "主解释区分情势变更实体条件与请求司法变更的进一步条件，并列保留将后者纳入第9条例外判断的较严格解释；两种解释均不直接判准调价。"
  supporting := [
    {
      source := art533p1Source
      role := .relatedProvision
      scopeNote :=
        "情势变更实体条件、重新协商及请求变更或者解除合同的条件。"
    },
    {
      source := art533p2Source
      role := .companionNorm
      scopeNote :=
        "依案件实际情况及公平原则作出裁判，不由排除第9条拒绝规则自动产生调价结果。"
    },
    {
      source := art543Source
      role := .relatedProvision
      scopeNote :=
        "当事人协商一致变更合同的一般依据；不当然推定任何调价约定均有效且覆盖具体请求。"
    },
    {
      source := interp1Art28Source
      role := .relatedProvision
      scopeNote :=
        "固定价结算下造价鉴定的相关规则；鉴定请求与调整工程价款请求不是同一法律判断。"
    },
    {
      source := art23p1Source
      role := .companionNorm
      scopeNote := "解释二施行日期。"
    },
    {
      source := art23p2Source
      role := .companionNorm
      scopeNote := "解释二适用的新受理一审案件范围。"
    },
    {
      source := art23p3Source
      role := .companionNorm
      scopeNote := "与此前司法解释不一致时的衔接规则。"
    }
  ]
  assumptions := [
    "人工费与主要建筑材料价格是并列价格变化对象，不要求二者同时发生重大变化。",
    "分别核验每一类价格变化的时间、重大程度及其是否为实际调价理由。",
    "固定价格不被擅自限缩为固定总价。",
    "另有约定指依法可适用且覆盖具体调价争议的约定。",
    "价格发生重大变化，不当然满足民法典第533条全部条件。",
    "主解释将情势变更实体条件与请求司法变更的进一步条件分开记录。",
    "较严格解释要求在第9条例外判断中一并满足第533条的司法请求条件。",
    "证据未知不同于已查明不成立。",
    "本条不予支持规则的排除不构成对调价金额、请求权成立或最终裁判的确认。"
  ]
  externalFacts := [
    "是否属于建设工程施工合同及固定价格结算约定",
    "当事人资格及实际调价请求",
    "人工费变化及其重大程度",
    "主要建筑材料价格变化及其重大程度",
    "具体价格变化是否发生于约定建设工期",
    "具体价格变化是否为相应调价请求的理由",
    "另有约定的效力、内容及适用范围",
    "合同基础条件变化及民法典第533条各项事实",
    "受不利影响的主体及合理期限内协商不成的事实",
    "新受理一审建设工程施工合同纠纷及受理日期"
  ]

def hardshipReading : Reading SourceText where
  source := art533p1Source
  methods := [.literal, .systematic]
  conclusion :=
    "分别核验情势变更实体条件及受不利影响的当事人在合理期限内协商不成后请求司法变更的条件。"
  scopeNote :=
    "不设定统一价格涨跌比例；不把固定价格约定或者一般商业风险自动认定为情势变更；不确定最终变更金额或解除结果。"
  supporting := [
    {
      source := art533p2Source
      role := .companionNorm
      scopeNote :=
        "保留结合具体案情及公平原则作出裁判的评价空间。"
    }
  ]
  externalFacts := [
    "合同成立后的基础条件重大变化",
    "订立合同时无法预见",
    "不属于商业风险",
    "继续履行对一方明显不公平",
    "提出请求的当事人受到不利影响",
    "合理期限内协商不成"
  ]

def temporalReading : Reading SourceText where
  source := art23p2Source
  methods := [.literal, .systematic]
  conclusion :=
    "解释二适用于2026年6月30日及其后新受理的一审建设工程施工合同纠纷案件。"
  scopeNote :=
    "合法受理日期是时际核验对象；缺失或者非法日期不自动推定适用或不适用。"
  supporting := [
    {
      source := art23p1Source
      role := .companionNorm
      scopeNote := "施行当日纳入适用范围。"
    },
    {
      source := art23p3Source
      role := .companionNorm
      scopeNote := "此前司法解释的衔接边界。"
    }
  ]
  externalFacts := [
    "是否为新受理的一审建设工程施工合同纠纷案件",
    "人民法院实际受理日期"
  ]

/-! ## 3. 第9条明列价格变化对象 -/

@[legal_model, legal_non_action]
inductive PriceKind where
  | labor
  | mainMaterials
  deriving Repr, DecidableEq

@[legal_model]
def priceKindList : LegalModel (List PriceKind) where
  reading := art9Reading
  expected := [.labor, .mainMaterials]

@[legal_model]
def priceKindMapping :
    LegalModel.EnumerationMapping priceKindList where
  entries := [
    ("人工费", [.labor]),
    ("主要建筑材料价格", [.mainMaterials])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by
    exact List.Perm.refl _

/-! ## 4. 第9条明列例外依据 -/

@[legal_model, legal_non_action]
inductive ExceptionKind where
  | agreement
  | hardship
  deriving Repr, DecidableEq

@[legal_model]
def exceptionList : LegalModel (List ExceptionKind) where
  reading := art9Reading
  expected := [.agreement, .hardship]

@[legal_model]
def exceptionMapping :
    LegalModel.EnumerationMapping exceptionList where
  entries := [
    ("当事人另有约定", [.agreement]),
    ("符合民法典第五百三十三条关于情势变更规定",
      [.hardship])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by
    exact List.Perm.refl _

/-! ## 5. 请求调整工程价款的动作及共享适配 -/

@[legal_model, legal_action]
inductive ClaimAction where
  | requestPriceAdjustment
  deriving Repr, DecidableEq

@[legal_model]
def claimActionList : LegalModel (List ClaimAction) where
  reading := art9Reading
  expected := [.requestPriceAdjustment]

@[legal_model]
def claimActionMapping :
    LegalModel.EnumerationMapping claimActionList where
  entries := [
    ("请求调整工程价款", [.requestPriceAdjustment])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by
    exact List.Perm.refl _

/--
共享动作仅表达请求和变更的抽象语义成分。
不表示工程价款已经发生变更。
-/
@[legal_model]
def claimActionAdapter :
    LegalModel (ClaimAction → List Action) where
  reading := art9Reading
  expected := fun
    | .requestPriceAdjustment => [.request, .change]

/-! ## 6. 三值证据组合 -/

/--
some true：已查明成立。
some false：已查明不成立。
none：尚未查明。
-/
@[legal_auxiliary "通用三值证据合取，不独立规定法律构成要件"]
def evidenceAnd (a b : Option Bool) : Option Bool :=
  if a = some false ∨ b = some false then
    some false
  else if a = some true ∧ b = some true then
    some true
  else
    none

@[legal_auxiliary "通用三值证据否定"]
def evidenceNot : Option Bool → Option Bool
  | none => none
  | some b => some (!b)

@[legal_auxiliary "通用三值证据析取"]
def evidenceOr (a b : Option Bool) : Option Bool :=
  evidenceNot
    (evidenceAnd (evidenceNot a) (evidenceNot b))

@[legal_auxiliary "通用三值证据合取成立的逻辑规格"]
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

@[legal_auxiliary "通用三值证据合取不成立的逻辑规格"]
theorem evidenceAnd_false_iff (a b : Option Bool) :
    evidenceAnd a b = some false ↔
      a = some false ∨ b = some false := by
  by_cases h : a = some false ∨ b = some false
  · simp [evidenceAnd, h]
  · by_cases ht : a = some true ∧ b = some true
    · simp [evidenceAnd, h, ht]
    · simp [evidenceAnd, h, ht]

@[legal_auxiliary "通用三值证据否定成立的逻辑规格"]
theorem evidenceNot_true_iff (a : Option Bool) :
    evidenceNot a = some true ↔ a = some false := by
  cases a with
  | none => decide
  | some b => cases b <;> decide

@[legal_auxiliary "通用三值证据否定不成立的逻辑规格"]
theorem evidenceNot_false_iff (a : Option Bool) :
    evidenceNot a = some false ↔ a = some true := by
  cases a with
  | none => decide
  | some b => cases b <;> decide

@[legal_auxiliary "通用三值证据析取成立的逻辑规格"]
theorem evidenceOr_true_iff (a b : Option Bool) :
    evidenceOr a b = some true ↔
      a = some true ∨ b = some true := by
  simp only [
    evidenceOr,
    evidenceNot_true_iff,
    evidenceAnd_false_iff,
    evidenceNot_false_iff
  ]

@[legal_auxiliary "通用三值证据析取不成立的逻辑规格"]
theorem evidenceOr_false_iff (a b : Option Bool) :
    evidenceOr a b = some false ↔
      a = some false ∧ b = some false := by
  simp only [
    evidenceOr,
    evidenceNot_false_iff,
    evidenceAnd_true_iff,
    evidenceNot_true_iff
  ]

/-! ## 7. 情势变更实体条件及司法请求条件 -/

@[legal_model]
structure HardshipFacts where
  afterFormation : Option Bool := none
  fundamentalMajorChange : Option Bool := none
  unforeseeableAtFormation : Option Bool := none
  outsideCommercialRisk : Option Bool := none
  manifestUnfairness : Option Bool := none
  affectedClaimant : Option Bool := none
  reasonableNegotiationFailed : Option Bool := none
  deriving Repr, DecidableEq

@[legal_model]
def hardshipConditions (f : HardshipFacts) : Option Bool :=
  evidenceAnd f.afterFormation
    (evidenceAnd f.fundamentalMajorChange
      (evidenceAnd f.unforeseeableAtFormation
        (evidenceAnd f.outsideCommercialRisk
          f.manifestUnfairness)))

/--
第一项为情势变更实体条件；
第二项为请求司法变更所涉及的进一步条件。

第二项成立不等于请求已经获准。
-/
@[legal_model]
def assessHardship (f : HardshipFacts) :
    Option Bool × Option Bool :=
  let substantive := hardshipConditions f
  (substantive,
    evidenceAnd substantive
      (evidenceAnd f.affectedClaimant
        f.reasonableNegotiationFailed))

@[legal_model]
def hardshipModel :
    LegalModel
      (HardshipFacts → Option Bool × Option Bool) where
  reading := hardshipReading
  expected := assessHardship

/-! ## 8. 个案事实 -/

/--
分别记录每一价格变化对象的证据。

majorChange 是个案法律事实评价，
不是任意设定的固定涨跌百分比。
-/
@[legal_model]
structure PriceFacts where
  inAgreedPeriod : Option Bool := none
  majorChange : Option Bool := none
  reliedOn : Option Bool := none
  deriving Repr, DecidableEq

/--
otherAgreement 表示存在依法可适用且覆盖本项请求
的另行约定，不是仅仅存在一份合同文本。

claimedAction：
some (.inl a) 为已查明的明列请求；
some (.inr ()) 为已查明并非该请求；
none 为请求性质尚未查明。
-/
@[legal_model]
structure CaseFacts where
  newConstructionFirstInstance : Option Bool := none
  acceptedOn : Option Ymd := none
  claimantParty : Option Bool := none
  fixedPrice : Option Bool := none
  claimedAction : Option (Sum ClaimAction Unit) := none
  labor : PriceFacts := {}
  mainMaterials : PriceFacts := {}
  otherAgreement : Option Bool := none
  hardship : HardshipFacts := {}
  deriving Repr, DecidableEq

/-! ## 9. 第23条时际适用 -/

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

/-! ## 10. 明列对象、实际请求及例外证据桥接 -/

@[legal_model]
def priceFactsEvidence (f : PriceFacts) : Option Bool :=
  evidenceAnd f.inAgreedPeriod
    (evidenceAnd f.majorChange f.reliedOn)

@[legal_model]
def priceKindEvidence
    (f : CaseFacts) (k : PriceKind) : Option Bool :=
  if k ∈ priceKindList.expected then
    match k with
    | .labor => priceFactsEvidence f.labor
    | .mainMaterials => priceFactsEvidence f.mainMaterials
  else
    some false

/--
两类价格变化采用析取，而非要求同时发生。

人工费在约定工期内重大变化，
不因材料价格未变化而被排除；反之亦然。
-/
@[legal_model]
def priceEvidence (f : CaseFacts) : Option Bool :=
  evidenceOr
    (priceKindEvidence f .labor)
    (priceKindEvidence f .mainMaterials)

@[legal_model]
def claimEvidence (f : CaseFacts) : Option Bool :=
  match f.claimedAction with
  | none => none
  | some (.inr ()) => some false
  | some (.inl a) =>
    some (decide (
      a ∈ claimActionList.expected ∧
      Action.request ∈ claimActionAdapter.expected a ∧
      Action.change ∈ claimActionAdapter.expected a))

@[legal_model]
def exceptionEvidence
    (f : CaseFacts) (k : ExceptionKind) : Option Bool :=
  if k ∈ exceptionList.expected then
    match k with
    | .agreement => f.otherAgreement
    | .hardship => (hardshipModel.expected f.hardship).1
  else
    some false

/--
第9条拒绝规则的基础触发事实。
不含两项例外的否定。
-/
@[legal_model]
def baseTrigger (f : CaseFacts) : Option Bool :=
  evidenceAnd f.claimantParty
    (evidenceAnd f.fixedPrice
      (evidenceAnd (claimEvidence f) (priceEvidence f)))

/-! ## 11. 第9条实际法律判断 -/

/--
所有字段均为实质法律判断的组成部分。

refusal：
  some true：第9条不予支持规则成立；
  some false：第9条不予支持规则不成立；
  none：尚不能确定该规则是否成立。

strictRefusal：
  较严格解释下的同一拒绝规则，
  将情势变更司法请求条件一并纳入例外。

上述结果均不是整个诉讼请求的最终裁判。
-/
@[legal_model]
structure MeritsAssessment where
  trigger : Option Bool
  agreement : Option Bool
  hardship : Option Bool
  hardshipJudicialRoute : Option Bool
  refusal : Option Bool
  strictRefusal : Option Bool
  deriving Repr, DecidableEq

@[legal_model]
def reviewWithinScope (f : CaseFacts) : MeritsAssessment :=
  let trigger := baseTrigger f
  let agreement := exceptionEvidence f .agreement
  let hardship := exceptionEvidence f .hardship
  let route := (hardshipModel.expected f.hardship).2
  {
    trigger := trigger
    agreement := agreement
    hardship := hardship
    hardshipJudicialRoute := route
    refusal :=
      evidenceAnd trigger
        (evidenceNot (evidenceOr agreement hardship))
    strictRefusal :=
      evidenceAnd trigger
        (evidenceNot (evidenceOr agreement route))
  }

/--
第23条适用判断与第9条判断分别保留。

第23条不适用或者未知时，不输出第9条实体判断。
不生成实体败诉、调整金额或解除合同结果。
-/
@[legal_model]
def assess (f : CaseFacts) :
    TimeOutcome Bool × Option MeritsAssessment :=
  let scope := temporalModel.expected f
  (scope,
    match scope with
    | .determined true => some (reviewWithinScope f)
    | _ => none)

@[legal_model]
def adjustmentModel :
    LegalModel
      (CaseFacts →
        TimeOutcome Bool × Option MeritsAssessment) where
  reading := art9Reading
  expected := assess

/-! ## 12. 全称证明：时际适用 -/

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
    temporalModel.expected f = .unknown .invalidDate := by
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

theorem outside_scope_no_merits
    (f : CaseFacts)
    (h : temporalModel.expected f = .determined false) :
    adjustmentModel.expected f =
      (.determined false, none) := by
  simp [adjustmentModel, assess, h]

theorem unknown_scope_no_merits
    (f : CaseFacts) (r : CnLaw.TimePeriod.TimeUnknownReason)
    (h : temporalModel.expected f = .unknown r) :
    adjustmentModel.expected f = (.unknown r, none) := by
  simp [adjustmentModel, assess, h]

theorem within_scope
    (f : CaseFacts)
    (h : temporalModel.expected f = .determined true) :
    adjustmentModel.expected f =
      (.determined true, some (reviewWithinScope f)) := by
  simp [adjustmentModel, assess, h]

/-! ## 13. 全称证明：明列对象与请求 -/

theorem every_listed_price_kind (k : PriceKind) :
    k ∈ priceKindList.expected := by
  cases k <;> decide

theorem every_listed_exception (k : ExceptionKind) :
    k ∈ exceptionList.expected := by
  cases k <;> decide

theorem claim_action_adapter :
    claimActionAdapter.expected .requestPriceAdjustment =
      [.request, .change] := by
  rfl

theorem adjustment_claim_recognized
    (f : CaseFacts) :
    claimEvidence {
      f with claimedAction := some (.inl .requestPriceAdjustment)
    } = some true := by
  rfl

theorem other_claim_not_recognized (f : CaseFacts) :
    claimEvidence {
      f with claimedAction := some (.inr ())
    } = some false := by
  rfl

theorem missing_claim_unknown (f : CaseFacts) :
    claimEvidence { f with claimedAction := none } =
      none := by
  rfl

theorem price_kind_bridge (f : CaseFacts) :
    priceKindEvidence f .labor =
      priceFactsEvidence f.labor ∧
    priceKindEvidence f .mainMaterials =
      priceFactsEvidence f.mainMaterials := by
  exact ⟨rfl, rfl⟩

theorem price_facts_true_iff (f : PriceFacts) :
    priceFactsEvidence f = some true ↔
      f.inAgreedPeriod = some true ∧
      f.majorChange = some true ∧
      f.reliedOn = some true := by
  simp only [priceFactsEvidence, evidenceAnd_true_iff]

theorem either_price_kind_suffices (f : CaseFacts) :
    priceEvidence f = some true ↔
      priceFactsEvidence f.labor = some true ∨
      priceFactsEvidence f.mainMaterials = some true := by
  simp only [
    priceEvidence,
    evidenceOr_true_iff,
    (price_kind_bridge f).1,
    (price_kind_bridge f).2
  ]

theorem base_trigger_iff (f : CaseFacts) :
    baseTrigger f = some true ↔
      f.claimantParty = some true ∧
      f.fixedPrice = some true ∧
      claimEvidence f = some true ∧
      (priceFactsEvidence f.labor = some true ∨
        priceFactsEvidence f.mainMaterials = some true) := by
  simp only [
    baseTrigger,
    evidenceAnd_true_iff,
    either_price_kind_suffices
  ]

theorem price_change_outside_period
    (f : PriceFacts)
    (h : f.inAgreedPeriod = some false) :
    priceFactsEvidence f = some false := by
  simp [priceFactsEvidence, evidenceAnd, h]

theorem price_change_not_major
    (f : PriceFacts)
    (h : f.majorChange = some false) :
    priceFactsEvidence f = some false := by
  simp [priceFactsEvidence, evidenceAnd, h]

theorem price_change_not_relied_on
    (f : PriceFacts)
    (h : f.reliedOn = some false) :
    priceFactsEvidence f = some false := by
  simp [priceFactsEvidence, evidenceAnd, h]

/-! ## 14. 全称证明：情势变更 -/

theorem hardship_substantive_iff (f : HardshipFacts) :
    (hardshipModel.expected f).1 = some true ↔
      f.afterFormation = some true ∧
      f.fundamentalMajorChange = some true ∧
      f.unforeseeableAtFormation = some true ∧
      f.outsideCommercialRisk = some true ∧
      f.manifestUnfairness = some true := by
  simp only [
    hardshipModel,
    assessHardship,
    hardshipConditions,
    evidenceAnd_true_iff
  ]

theorem hardship_judicial_route_iff
    (f : HardshipFacts) :
    (hardshipModel.expected f).2 = some true ↔
      (hardshipModel.expected f).1 = some true ∧
      f.affectedClaimant = some true ∧
      f.reasonableNegotiationFailed = some true := by
  simp only [
    hardshipModel,
    assessHardship,
    evidenceAnd_true_iff
  ]

theorem commercial_risk_excludes_hardship
    (f : HardshipFacts)
    (h : f.outsideCommercialRisk = some false) :
    (hardshipModel.expected f).1 = some false := by
  simp [
    hardshipModel,
    assessHardship,
    hardshipConditions,
    evidenceAnd,
    h
  ]

theorem no_negotiation_failure_no_judicial_route
    (f : HardshipFacts)
    (h : f.reasonableNegotiationFailed = some false) :
    (hardshipModel.expected f).2 = some false := by
  simp [
    hardshipModel,
    assessHardship,
    evidenceAnd,
    h
  ]

theorem exception_bridge (f : CaseFacts) :
    exceptionEvidence f .agreement = f.otherAgreement ∧
    exceptionEvidence f .hardship =
      (hardshipModel.expected f.hardship).1 := by
  exact ⟨rfl, rfl⟩

/-! ## 15. 全称证明：第9条拒绝规则及例外 -/

theorem refusal_iff
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true) :
    (adjustmentModel.expected f).2.map
        MeritsAssessment.refusal = some (some true) ↔
      baseTrigger f = some true ∧
      f.otherAgreement = some false ∧
      (hardshipModel.expected f.hardship).1 =
        some false := by
  rw [within_scope f hs]
  simp [
    reviewWithinScope,
    (exception_bridge f).1,
    (exception_bridge f).2,
    evidenceAnd_true_iff,
    evidenceNot_true_iff,
    evidenceOr_false_iff
  ]

theorem strict_refusal_iff
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true) :
    (adjustmentModel.expected f).2.map
        MeritsAssessment.strictRefusal =
          some (some true) ↔
      baseTrigger f = some true ∧
      f.otherAgreement = some false ∧
      (hardshipModel.expected f.hardship).2 =
        some false := by
  rw [within_scope f hs]
  simp [
    reviewWithinScope,
    (exception_bridge f).1,
    evidenceAnd_true_iff,
    evidenceNot_true_iff,
    evidenceOr_false_iff
  ]

/--
另有约定已经查明时，
无论另一例外证据如何，均不能据第9条拒绝规则
否定该调价请求。
-/
theorem agreement_excludes_refusal
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (ha : f.otherAgreement = some true) :
    (adjustmentModel.expected f).2.map
        MeritsAssessment.refusal =
          some (some false) := by
  rw [within_scope f hs]
  have h := (exception_bridge f).1.trans ha
  simp [
    reviewWithinScope,
    h,
    evidenceAnd,
    evidenceOr,
    evidenceNot
  ]

theorem hardship_excludes_refusal
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (hh : (hardshipModel.expected f.hardship).1 =
      some true) :
    (adjustmentModel.expected f).2.map
        MeritsAssessment.refusal =
          some (some false) := by
  rw [within_scope f hs]
  have h := (exception_bridge f).2.trans hh
  simp [
    reviewWithinScope,
    h,
    evidenceAnd,
    evidenceOr,
    evidenceNot
  ]

theorem unknown_agreement_preserved
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (ht : baseTrigger f = some true)
    (ha : f.otherAgreement = none)
    (hh : (hardshipModel.expected f.hardship).1 =
      some false) :
    (adjustmentModel.expected f).2.map
        MeritsAssessment.refusal = some none := by
  rw [within_scope f hs]
  have a := (exception_bridge f).1.trans ha
  have h := (exception_bridge f).2.trans hh
  simp [
    reviewWithinScope,
    ht, a, h,
    evidenceAnd,
    evidenceOr,
    evidenceNot
  ]

theorem unknown_hardship_preserved
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (ht : baseTrigger f = some true)
    (ha : f.otherAgreement = some false)
    (hh : (hardshipModel.expected f.hardship).1 = none) :
    (adjustmentModel.expected f).2.map
        MeritsAssessment.refusal = some none := by
  rw [within_scope f hs]
  have a := (exception_bridge f).1.trans ha
  have h := (exception_bridge f).2.trans hh
  simp [
    reviewWithinScope,
    ht, a, h,
    evidenceAnd,
    evidenceOr,
    evidenceNot
  ]

theorem absent_trigger_excludes_refusal
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (ht : baseTrigger f = some false) :
    (adjustmentModel.expected f).2.map
        MeritsAssessment.refusal =
          some (some false) := by
  rw [within_scope f hs]
  simp [
    reviewWithinScope,
    ht,
    evidenceAnd
  ]

/--
可复核的解释分歧：

情势变更实体条件成立，但合理期限内协商不成等
司法请求条件已查明不成立时，主解释与较严格解释
可能产生不同的第9条拒绝判断。

本定理不判定应当采用哪一种解释。
-/
theorem interpretation_disagreement
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (ht : baseTrigger f = some true)
    (ha : f.otherAgreement = some false)
    (hh : (hardshipModel.expected f.hardship).1 =
      some true)
    (hr : (hardshipModel.expected f.hardship).2 =
      some false) :
    (adjustmentModel.expected f).2.map
        MeritsAssessment.refusal = some (some false) ∧
    (adjustmentModel.expected f).2.map
        MeritsAssessment.strictRefusal =
          some (some true) := by
  constructor
  · exact hardship_excludes_refusal f hs hh
  · exact (strict_refusal_iff f hs).2 ⟨ht, ha, hr⟩

theorem bound_model_is_actual_assessment
    (f : CaseFacts) :
    adjustmentModel.expected f = assess f := by
  rfl

/-! ## 16. 非空反例及临界边界 -/

@[legal_auxiliary "合成价格变化正例，不是独立法律规则"]
def confirmedPriceChange : PriceFacts := {
  inAgreedPeriod := some true
  majorChange := some true
  reliedOn := some true
}

@[legal_auxiliary "合成价格变化反例，不是独立法律规则"]
def refutedPriceChange : PriceFacts := {
  inAgreedPeriod := some true
  majorChange := some false
  reliedOn := some true
}

@[legal_auxiliary "合成情势变更完整条件见证"]
def confirmedHardship : HardshipFacts := {
  afterFormation := some true
  fundamentalMajorChange := some true
  unforeseeableAtFormation := some true
  outsideCommercialRisk := some true
  manifestUnfairness := some true
  affectedClaimant := some true
  reasonableNegotiationFailed := some true
}

@[legal_auxiliary "JG9合成基准案件，仅用于非空证明"]
def baselineCase : CaseFacts := {
  newConstructionFirstInstance := some true
  acceptedOn := some ⟨2026, 6, 30⟩
  claimantParty := some true
  fixedPrice := some true
  claimedAction := some (.inl .requestPriceAdjustment)
  labor := confirmedPriceChange
  mainMaterials := refutedPriceChange
  otherAgreement := some false
  hardship := {
    confirmedHardship with outsideCommercialRisk := some false
  }
}

/-! ### S1：人工费与主要建筑材料价格 -/

-- 仅人工费重大变化，适用拒绝规则。
example :
    (adjustmentModel.expected baselineCase).2.map
      MeritsAssessment.refusal = some (some true) := by
  rfl

-- 仅主要建筑材料价格重大变化，结果相同。
example :
    (adjustmentModel.expected {
      baselineCase with
      labor := refutedPriceChange
      mainMaterials := confirmedPriceChange
    }).2.map MeritsAssessment.refusal =
      some (some true) := by
  rfl

-- 两类均重大变化，不要求额外条件。
example :
    (adjustmentModel.expected {
      baselineCase with mainMaterials := confirmedPriceChange
    }).2.map MeritsAssessment.refusal =
      some (some true) := by
  rfl

-- 两类均无重大变化，不触发本条拒绝规则。
example :
    (adjustmentModel.expected {
      baselineCase with labor := refutedPriceChange
    }).2.map MeritsAssessment.refusal =
      some (some false) := by
  rfl

-- 价格变化发生于约定工期外。
example :
    (adjustmentModel.expected {
      baselineCase with labor := {
        confirmedPriceChange with inAgreedPeriod := some false
      }
    }).2.map MeritsAssessment.refusal =
      some (some false) := by
  rfl

-- 工期归属不明，不自动判定拒绝条件成立。
example :
    (adjustmentModel.expected {
      baselineCase with labor := {
        confirmedPriceChange with inAgreedPeriod := none
      }
    }).2.map MeritsAssessment.refusal =
      some none := by
  rfl

-- 存在变化，但没有以该变化作为调价理由。
example :
    (adjustmentModel.expected {
      baselineCase with labor := {
        confirmedPriceChange with reliedOn := some false
      }
    }).2.map MeritsAssessment.refusal =
      some (some false) := by
  rfl

-- 价格重大程度未知。
example :
    (adjustmentModel.expected {
      baselineCase with labor := {
        confirmedPriceChange with majorChange := none
      }
    }).2.map MeritsAssessment.refusal =
      some none := by
  rfl

-- 一类已经查明成立，不要求另一类也查明。
example :
    (adjustmentModel.expected {
      baselineCase with mainMaterials := {}
    }).2.map MeritsAssessment.refusal =
      some (some true) := by
  rfl

-- 非固定价格结算。
example :
    (adjustmentModel.expected {
      baselineCase with fixedPrice := some false
    }).2.map MeritsAssessment.refusal =
      some (some false) := by
  rfl

-- 固定价格约定未知。
example :
    (adjustmentModel.expected {
      baselineCase with fixedPrice := none
    }).2.map MeritsAssessment.refusal =
      some none := by
  rfl

-- 请求性质明确不是调价。
example :
    (adjustmentModel.expected {
      baselineCase with claimedAction := some (.inr ())
    }).2.map MeritsAssessment.refusal =
      some (some false) := by
  rfl

-- 请求性质尚未查明。
example :
    (adjustmentModel.expected {
      baselineCase with claimedAction := none
    }).2.map MeritsAssessment.refusal =
      some none := by
  rfl

/-! ### S2：另有约定与情势变更 -/

example :
    (adjustmentModel.expected {
      baselineCase with otherAgreement := some true
    }).2.map MeritsAssessment.refusal =
      some (some false) := by
  rfl

example :
    (adjustmentModel.expected {
      baselineCase with otherAgreement := none
    }).2.map MeritsAssessment.refusal =
      some none := by
  rfl

example :
    (adjustmentModel.expected {
      baselineCase with hardship := confirmedHardship
    }).2.map MeritsAssessment.refusal =
      some (some false) := by
  rfl

-- 仅将无法预见事实改为不成立。
example :
    (adjustmentModel.expected {
      baselineCase with hardship := {
        confirmedHardship with
        unforeseeableAtFormation := some false
      }
    }).2.map MeritsAssessment.refusal =
      some (some true) := by
  rfl

-- 仅将明显不公平改为不成立。
example :
    (adjustmentModel.expected {
      baselineCase with hardship := {
        confirmedHardship with manifestUnfairness := some false
      }
    }).2.map MeritsAssessment.refusal =
      some (some true) := by
  rfl

-- 仅将商业风险评价改为未知。
example :
    (adjustmentModel.expected {
      baselineCase with hardship := {
        confirmedHardship with outsideCommercialRisk := none
      }
    }).2.map MeritsAssessment.refusal =
      some none := by
  rfl

-- 情势变更未知，但另有约定已经查明。
example :
    (adjustmentModel.expected {
      baselineCase with
      otherAgreement := some true
      hardship := {}
    }).2.map MeritsAssessment.refusal =
      some (some false) := by
  rfl

-- 两项例外均未知。
example :
    (adjustmentModel.expected {
      baselineCase with
      otherAgreement := none
      hardship := {}
    }).2.map MeritsAssessment.refusal =
      some none := by
  rfl

-- 情势变更实体条件与司法请求条件不能混同。
example :
    hardshipModel.expected {
      confirmedHardship with
      reasonableNegotiationFailed := some false
    } = (some true, some false) := by
  rfl

-- 两种解释具有实际非空分歧。
example :
    let f := {
      baselineCase with hardship := {
        confirmedHardship with
        reasonableNegotiationFailed := some false
      }
    }
    (adjustmentModel.expected f).2.map
        MeritsAssessment.refusal = some (some false) ∧
    (adjustmentModel.expected f).2.map
        MeritsAssessment.strictRefusal = some (some true) := by
  dsimp only
  constructor <;> rfl

-- 协商证据未知：主解释排除拒绝规则，
-- 较严格解释保留未知。
example :
    let f := {
      baselineCase with hardship := {
        confirmedHardship with reasonableNegotiationFailed := none
      }
    }
    (adjustmentModel.expected f).2.map
        MeritsAssessment.refusal = some (some false) ∧
    (adjustmentModel.expected f).2.map
        MeritsAssessment.strictRefusal = some none := by
  dsimp only
  constructor <;> rfl

/-! ### 第23条日期边界 -/

example :
    adjustmentModel.expected {
      baselineCase with acceptedOn := some ⟨2026, 6, 29⟩
    } = (.determined false, none) := by
  rfl

example :
    (adjustmentModel.expected baselineCase).1 =
      .determined true := by
  rfl

example :
    (adjustmentModel.expected {
      baselineCase with acceptedOn := some ⟨2026, 7, 1⟩
    }).1 = .determined true := by
  rfl

example :
    adjustmentModel.expected {
      baselineCase with acceptedOn := none
    } = (.unknown .unverifiedFact, none) := by
  rfl

-- 6月31日不是有效公历日期。
example :
    adjustmentModel.expected {
      baselineCase with acceptedOn := some ⟨2026, 6, 31⟩
    } = (.unknown .invalidDate, none) := by
  rfl

-- 2026年不是闰年。
example :
    adjustmentModel.expected {
      baselineCase with acceptedOn := some ⟨2026, 2, 29⟩
    } = (.unknown .invalidDate, none) := by
  rfl

example :
    adjustmentModel.expected {
      baselineCase with newConstructionFirstInstance := none
    } = (.unknown .unverifiedFact, none) := by
  rfl

example :
    adjustmentModel.expected {
      baselineCase with
      newConstructionFirstInstance := some false
    } = (.determined false, none) := by
  rfl

/-! ### 枚举原文词项及实际名单的内核见证 -/

example :
    priceKindMapping.entries = [
      ("人工费", [.labor]),
      ("主要建筑材料价格", [.mainMaterials])
    ] := by
  rfl

example :
    exceptionMapping.entries = [
      ("当事人另有约定", [.agreement]),
      ("符合民法典第五百三十三条关于情势变更规定",
        [.hardship])
    ] := by
  rfl

example :
    claimActionMapping.entries = [
      ("请求调整工程价款", [.requestPriceAdjustment])
    ] := by
  rfl

end CnLaw.Semantics.FixedPriceAdjustment
