import Std
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 建设工程质量保证金：预留基数与返还期限起算日

JG14：法释〔2026〕12号第14条、第23条。

S1：建设工程施工合同解除。
S2：建设工程施工合同无效且工程未完工。

分别判断预留基数主张与返还期限起算日。

不重复 ConstructionTerminationPrice 的工程价款比例法，
不重复 ContractorPaymentRetention 的保证金比例及金额计算。

本条特别规定不适用，不意味着承包人的其他实体请求不能成立。
-/

namespace CnLaw.Semantics.RetentionReturnStart

open CnLaw
open CnLaw.LawSource
open CnLaw.Interpretation
open CnLaw.TimePeriod (Ymd TimeOutcome TimeUnknownReason)
open CnLaw.Semantics.Shared.ActionVocabulary (Action)

/-! ## 1. 版本化法源 -/

@[legal_source]
def art14p1Source : SourceText where
  provision := {
    law := .pending "construction_contract_interp2"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（二）"
    edition := "2026-03-17"
    article := .ordinary 14
    paragraph := "1"
  }
  quotation :=
    "建设工程施工合同解除，承包人主张预留工程质量保证金以其应得工程价款为基数计算的，人民法院应予支持。工程质量保证金返还期限从承包人退场之日起算；施工合同在承包人退场后解除的，从解除之日起算。"

@[legal_source]
def art14p2Source : SourceText where
  provision := {
    law := .pending "construction_contract_interp2"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（二）"
    edition := "2026-03-17"
    article := .ordinary 14
    paragraph := "2"
  }
  quotation :=
    "建设工程施工合同无效且工程未完工，承包人主张预留工程质量保证金以其应得折价补偿款为基数计算的，人民法院应予支持。工程质量保证金返还期限从承包人退场之日起算。"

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
def art806p3Source : SourceText where
  provision := {
    law := .registered "cn_03_001"
    edition := "2020-05-28"
    article := .ordinary 806
    paragraph := "3"
  }
  quotation :=
    "合同解除后，已经完成的建设工程质量合格的，发包人应当按照约定支付相应的工程价款；已经完成的建设工程质量不合格的，参照本法第七百九十三条的规定处理。"

@[legal_source]
def interp1Art17p1Source : SourceText where
  provision := {
    law := .pending "construction_contract_interp1"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（一）"
    edition := "2020-12-25"
    article := .ordinary 17
    paragraph := "1"
  }
  quotation :=
    "有下列情形之一，承包人请求发包人返还工程质量保证金的，人民法院应予支持："

@[legal_source]
def interp1Art17p2Source : SourceText where
  provision := {
    law := .pending "construction_contract_interp1"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（一）"
    edition := "2020-12-25"
    article := .ordinary 17
    paragraph := "2"
  }
  quotation :=
    "发包人返还工程质量保证金后，不影响承包人根据合同约定或者法律规定履行工程保修义务。"

/-! ## 2. 法律解释 -/

def art14Reading : Reading SourceText where
  source := art14p1Source
  methods := [.literal, .systematic, .purposive]
  conclusion :=
    "合同解除时支持承包人以应得工程价款为预留基数的主张，返还期限取退场日与解除日中较晚之日作为起点；合同无效且工程未完工时支持以应得折价补偿款为基数的主张，并以退场日为返还期限起点。"
  scopeNote :=
    "分别核验基数主张与起算日，不将基数支持等同于最终金额确认或者保证金立即返还，不消灭工程保修义务。"
  supporting := [
    ⟨art14p2Source, .companionNorm,
      "无效且工程未完工时的独立处理规则。"⟩,
    ⟨art23p1Source, .companionNorm,
      "司法解释施行日期。"⟩,
    ⟨art23p2Source, .companionNorm,
      "新受理一审案件的时际适用范围。"⟩,
    ⟨art23p3Source, .companionNorm,
      "与此前司法解释不一致时的衔接规则。"⟩,
    ⟨art793p1Source, .relatedProvision,
      "无效合同折价补偿的实体法依据。"⟩,
    ⟨art806p3Source, .relatedProvision,
      "解除后已完成工程价款及质量问题的处理依据。"⟩,
    ⟨interp1Art17p1Source, .relatedProvision,
      "保证金返还请求的一般规则；此处引用该款引导语。"⟩,
    ⟨interp1Art17p2Source, .companionNorm,
      "返还保证金不影响工程保修义务。"⟩
  ]
  assumptions := [
    "一次判断针对同一争议工程及对应质量保证金。",
    "合同解除指已获得相应法律认定的解除。",
    "应得工程价款与应得折价补偿款由其他实体规则及证据确定。",
    "两种基数均以分为金额输入单位，不重算预留比例。",
    "基数支持条款中的主张条件不自动延伸至独立的起算日句。",
    "退场日及解除日使用共享公历日期类型并核验合法性。",
    "同日解除与退场时，两种日期表述产生同一公历起点。",
    "两款独立核验，存在效力认定冲突时不自动合并或累加结果。"
  ]
  externalFacts := [
    "施工合同解除、无效及工程是否未完工的法律与事实认定。",
    "承包人主体及其对相应预留基数的具体主张。",
    "应得工程价款或者应得折价补偿款。",
    "承包人实际退场日期及其证据。",
    "施工合同发生解除法律效果的日期。",
    "工程质量、修复、验收及相应价款认定。",
    "质量保证金约定、保修义务及其他返还条件。"
  ]

def temporalReading : Reading SourceText where
  source := art23p2Source
  methods := [.literal, .systematic]
  conclusion :=
    "自2026年6月30日起新受理的一审建设工程施工合同纠纷案件适用解释二。"
  scopeNote :=
    "使用法院实际受理日期；范围之外不作实体否定。"
  supporting := [
    ⟨art23p1Source, .companionNorm,
      "确定施行当日。"⟩,
    ⟨art23p3Source, .companionNorm,
      "确定新旧司法解释衔接关系。"⟩
  ]
  assumptions := [
    "先验证公历日期，再比较受理日期。"
  ]
  externalFacts := [
    "是否为新受理的一审建设工程施工合同纠纷案件。",
    "法院实际受理日期。"
  ]

/-! ## 3. 两款明示基数及动作 -/

/--
两款分别指定的基数对象。
不把证据未知或者其他基数虚构为本条明列类别。
-/
@[legal_model, legal_non_action]
inductive RetentionBasis where
  | earnedPrice
  | earnedCompensation
  deriving DecidableEq, Repr

@[legal_model]
def basisModel : LegalModel (List RetentionBasis) where
  reading := art14Reading
  expected := [.earnedPrice, .earnedCompensation]

@[legal_model]
def basisMapping :
    LegalModel.EnumerationMapping basisModel where
  entries := [
    ("应得工程价款", [.earnedPrice]),
    ("应得折价补偿款", [.earnedCompensation])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := List.Perm.refl _

/--
承包人分别提出两种基数主张。
实际退场及合同解除作为案件事件核验，
不将其错误解释为本条新授予的解除权。
-/
@[legal_model, legal_action]
inductive RetentionAction where
  | claimPriceBasis
  | claimCompensationBasis
  deriving DecidableEq, Repr

@[legal_model]
def actionModel : LegalModel (List RetentionAction) where
  reading := art14Reading
  expected := [.claimPriceBasis, .claimCompensationBasis]

@[legal_model]
def actionMapping :
    LegalModel.EnumerationMapping actionModel where
  entries := [
    ("承包人主张预留工程质量保证金以其应得工程价款为基数计算",
      [.claimPriceBasis]),
    ("承包人主张预留工程质量保证金以其应得折价补偿款为基数计算",
      [.claimCompensationBasis])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := List.Perm.refl _

@[legal_model]
def actionAdapter :
    LegalModel (RetentionAction → List Action) where
  reading := art14Reading
  expected := fun a =>
    match a with
    | .claimPriceBasis => [.request]
    | .claimCompensationBasis => [.request]

/-! ## 4. 案件事实与证据 -/

/--
Option Bool 的三值含义：

some true：已肯定认定。
some false：已否定认定。
none：尚未查明。

金额字段仅接受依其他实体规则认定的应得金额。
none 不等于零，也不等于请求被驳回。

terminated 不表示仅发送解除通知。
withdrawnOn 不表示仅停工、计划退场或者拟移交现场。
-/
@[legal_model]
structure CaseFacts where
  newConstructionFirstInstance : Option Bool := none
  acceptedOn : Option Ymd := none

  terminated : Option Bool := none
  invalidContract : Option Bool := none
  unfinished : Option Bool := none

  claimantContractor : Option Bool := none
  claimPriceBasis : Option Bool := none
  claimCompensationBasis : Option Bool := none

  earnedPriceFen : Option Nat := none
  earnedCompensationFen : Option Nat := none

  withdrawnOn : Option Ymd := none
  terminatedOn : Option Ymd := none

  deriving DecidableEq, Repr

/--
一款内部保留两项独立判断。

basis：
- determined (some (kind, some amount))：
  基数主张符合本条，且应得金额已经给定。
- determined (some (kind, none))：
  基数类别符合本条，但实际金额尚未查明。
- determined none：
  本款未产生相应基数支持结论。
- unknown：
  本款基数条件或者相应主张尚未查明。

start：
- determined (some d)：本款确定的返还期限起点。
- determined none：本款起算规则未被触发。
- unknown：证据不足或者日期不合法。

以上均不表示最终返还金额或者返还请求胜败。
-/
@[legal_model]
structure PathResult where
  basis : TimeOutcome (Option (RetentionBasis × Option Nat))
  start : TimeOutcome (Option Ymd)
  deriving DecidableEq, Repr

/-! ## 5. 通用证据及日期辅助 -/

@[legal_auxiliary "通用三值证据合取，不独立规定法律构成要件"]
def evidenceAnd (a b : Option Bool) : Option Bool :=
  if a = some false ∨ b = some false then
    some false
  else if a = some true ∧ b = some true then
    some true
  else
    none

@[legal_auxiliary "通用三值证据门控，不决定具体法律条件"]
def gated {α : Type}
    (e : Option Bool)
    (result : TimeOutcome (Option α)) :
    TimeOutcome (Option α) :=
  match e with
  | some true => result
  | some false => .determined none
  | none => .unknown .unverifiedFact

@[legal_auxiliary "可选日期的共享公历合法性核验"]
def checkedDate (d : Option Ymd) : TimeOutcome Ymd :=
  match d with
  | none => .unknown .unverifiedFact
  | some day =>
    if day.valid then
      .determined day
    else
      .unknown .invalidDate

/-! ## 6. 第23条时际适用 -/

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

/-! ## 7. 动作证据与基数实际判断 -/

@[legal_model]
def actionEvidence
    (f : CaseFacts) : RetentionAction → Option Bool
  | .claimPriceBasis => f.claimPriceBasis
  | .claimCompensationBasis => f.claimCompensationBasis

@[legal_model]
def priceBasis (f : CaseFacts) :
    TimeOutcome (Option (RetentionBasis × Option Nat)) :=
  gated
    (evidenceAnd f.claimantContractor
      (actionEvidence f .claimPriceBasis))
    (.determined
      (some (.earnedPrice, f.earnedPriceFen)))

@[legal_model]
def compensationBasis (f : CaseFacts) :
    TimeOutcome (Option (RetentionBasis × Option Nat)) :=
  gated
    (evidenceAnd f.claimantContractor
      (actionEvidence f .claimCompensationBasis))
    (.determined
      (some (.earnedCompensation, f.earnedCompensationFen)))

/-! ## 8. 两款起算规则 -/

/--
第1款：

解除日不晚于退场日，取退场日；
解除日晚于退场日，取解除日。

两日均经过共享 Ymd 合法性验证。
没有根据停工日、受理日或者结算日推定退场日的分支。
-/
@[legal_model]
def terminationStart (f : CaseFacts) :
    TimeOutcome (Option Ymd) :=
  (checkedDate f.withdrawnOn).bind fun exitDay =>
    (checkedDate f.terminatedOn).map fun endDay =>
      some (
        if exitDay.toDay < endDay.toDay then
          endDay
        else
          exitDay
      )

/--
第2款仅采用实际退场日。

不读取解除日期，不读取工程价款，
不将合同无效认定之日当作退场日。
-/
@[legal_model]
def invalidContractStart (f : CaseFacts) :
    TimeOutcome (Option Ymd) :=
  (checkedDate f.withdrawnOn).map some

/-! ## 9. 两款统一实际模型 -/

@[legal_model]
def terminatedPath (f : CaseFacts) : PathResult where
  basis := gated f.terminated (priceBasis f)
  start := gated f.terminated (terminationStart f)

@[legal_model]
def invalidUnfinishedEvidence (f : CaseFacts) : Option Bool :=
  evidenceAnd f.invalidContract f.unfinished

@[legal_model]
def invalidUnfinishedPath (f : CaseFacts) : PathResult where
  basis := gated (invalidUnfinishedEvidence f) (compensationBasis f)
  start := gated (invalidUnfinishedEvidence f) (invalidContractStart f)

/--
保留第23条判断及第14条两款结果。

仅在第23条适用已经确定时进入实体条件核验。

两款结果不互相覆盖。若输入同时肯定解除与无效，
调用方须核查是否属于不同合同或者存在互相竞争的法律认定。
本模型不将两款结果合并为双重保证金。
-/
@[legal_model]
def assess (f : CaseFacts) :
    TimeOutcome Bool × Option (PathResult × PathResult) :=
  let scope := temporalModel.expected f
  (scope,
    match scope with
    | .determined true =>
      some (terminatedPath f, invalidUnfinishedPath f)
    | _ => none)

/--
单一综合规范绑定。

两个同型路径函数由本模型成组承载，
不重复登记为相互重叠的独立 LegalModel。
-/
@[legal_model]
def retentionModel :
    LegalModel
      (CaseFacts →
        TimeOutcome Bool × Option (PathResult × PathResult)) where
  reading := art14Reading
  expected := assess

/-! ## 10. 时际适用全称定理 -/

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
    temporalModel.expected f = .unknown .unverifiedFact := by
  simp [temporalModel, temporalScope, hn, hd]

theorem art23_not_first_instance
    (f : CaseFacts)
    (hn : f.newConstructionFirstInstance = some false) :
    retentionModel.expected f = (.determined false, none) := by
  simp [retentionModel, assess, temporalModel, temporalScope, hn]

theorem outside_temporal_scope
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined false) :
    retentionModel.expected f = (.determined false, none) := by
  simp [retentionModel, assess, hs]

theorem unresolved_temporal_scope
    (f : CaseFacts) (reason : TimeUnknownReason)
    (hs : temporalModel.expected f = .unknown reason) :
    retentionModel.expected f = (.unknown reason, none) := by
  simp [retentionModel, assess, hs]

/-! ## 11. 两款模型投影及完整分支规格 -/

theorem within_temporal_scope
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true) :
    retentionModel.expected f =
      (.determined true,
        some (terminatedPath f, invalidUnfinishedPath f)) := by
  simp [retentionModel, assess, hs]

theorem art14p1_branch
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (ht : f.terminated = some true) :
    ((retentionModel.expected f).2.map Prod.fst) =
      some {
        basis := priceBasis f
        start := terminationStart f
      } := by
  rw [within_temporal_scope f hs]
  simp [terminatedPath, gated, ht]

theorem art14p2_branch
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (hi : f.invalidContract = some true)
    (hu : f.unfinished = some true) :
    ((retentionModel.expected f).2.map Prod.snd) =
      some {
        basis := compensationBasis f
        start := invalidContractStart f
      } := by
  rw [within_temporal_scope f hs]
  simp [
    invalidUnfinishedPath, invalidUnfinishedEvidence,
    evidenceAnd, gated, hi, hu
  ]

/-! ## 12. JG14-S1 全称证明 -/

/--
解除分支支持应得工程价款基数，
并使用退场日与解除日中的较晚日期。

金额参数可为 none，表示实际金额尚未查明。
-/
theorem art14p1_support
    (f : CaseFacts) (exitDay endDay : Ymd)
    (hs : temporalModel.expected f = .determined true)
    (ht : f.terminated = some true)
    (hc : f.claimantContractor = some true)
    (hq : f.claimPriceBasis = some true)
    (he : f.withdrawnOn = some exitDay)
    (hd : f.terminatedOn = some endDay)
    (hev : exitDay.valid = true)
    (hdv : endDay.valid = true) :
    ((retentionModel.expected f).2.map Prod.fst) =
      some {
        basis := .determined
          (some (.earnedPrice, f.earnedPriceFen))
        start := .determined
          (some (
            if exitDay.toDay < endDay.toDay then
              endDay
            else
              exitDay
          ))
      } := by
  rw [art14p1_branch f hs ht]
  simp [
    priceBasis, actionEvidence, evidenceAnd, gated,
    terminationStart, checkedDate,
    TimeOutcome.bind, TimeOutcome.map,
    hc, hq, he, hd, hev, hdv
  ]

/-- 解除不晚于退场时，采用退场日。 -/
theorem art14p1_exit_after_or_on_termination
    (f : CaseFacts) (exitDay endDay : Ymd)
    (hs : temporalModel.expected f = .determined true)
    (ht : f.terminated = some true)
    (he : f.withdrawnOn = some exitDay)
    (hd : f.terminatedOn = some endDay)
    (hev : exitDay.valid = true)
    (hdv : endDay.valid = true)
    (ho : endDay.toDay ≤ exitDay.toDay) :
    ((retentionModel.expected f).2.map
      (fun p => p.1.start)) =
      some (.determined (some exitDay)) := by
  have hn : ¬ exitDay.toDay < endDay.toDay :=
    Nat.not_lt_of_ge ho
  rw [within_temporal_scope f hs]
  simp [
    terminatedPath, gated, ht,
    terminationStart, checkedDate,
    TimeOutcome.bind, TimeOutcome.map,
    he, hd, hev, hdv, hn
  ]

/-- 退场后解除时，必须采用解除日。 -/
theorem art14p1_termination_after_exit
    (f : CaseFacts) (exitDay endDay : Ymd)
    (hs : temporalModel.expected f = .determined true)
    (ht : f.terminated = some true)
    (he : f.withdrawnOn = some exitDay)
    (hd : f.terminatedOn = some endDay)
    (hev : exitDay.valid = true)
    (hdv : endDay.valid = true)
    (ho : exitDay.toDay < endDay.toDay) :
    ((retentionModel.expected f).2.map
      (fun p => p.1.start)) =
      some (.determined (some endDay)) := by
  rw [within_temporal_scope f hs]
  simp [
    terminatedPath, gated, ht,
    terminationStart, checkedDate,
    TimeOutcome.bind, TimeOutcome.map,
    he, hd, hev, hdv, ho
  ]

theorem art14p1_same_day
    (f : CaseFacts) (d : Ymd)
    (hs : temporalModel.expected f = .determined true)
    (ht : f.terminated = some true)
    (he : f.withdrawnOn = some d)
    (hd : f.terminatedOn = some d)
    (hv : d.valid = true) :
    ((retentionModel.expected f).2.map
      (fun p => p.1.start)) =
      some (.determined (some d)) := by
  exact art14p1_exit_after_or_on_termination
    f d d hs ht he hd hv hv (Nat.le_refl _)

/-- 未提出基数主张，不影响独立起算日规则的核验。 -/
theorem art14p1_no_basis_claim
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (ht : f.terminated = some true)
    (hq : f.claimPriceBasis = some false) :
    ((retentionModel.expected f).2.map Prod.fst) =
      some {
        basis := .determined none
        start := terminationStart f
      } := by
  rw [art14p1_branch f hs ht]
  simp [priceBasis, actionEvidence, evidenceAnd, gated, hq]

theorem art14p1_unknown_basis_claim
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (ht : f.terminated = some true)
    (hc : f.claimantContractor = some true)
    (hq : f.claimPriceBasis = none) :
    ((retentionModel.expected f).2.map
      (fun p => p.1.basis)) =
      some (.unknown .unverifiedFact) := by
  rw [within_temporal_scope f hs]
  simp [
    terminatedPath, priceBasis, actionEvidence,
    evidenceAnd, gated, ht, hc, hq
  ]

/-- 缺失解除日期不得以退场日期自动替代。 -/
theorem art14p1_missing_termination_date
    (f : CaseFacts) (exitDay : Ymd)
    (hs : temporalModel.expected f = .determined true)
    (ht : f.terminated = some true)
    (he : f.withdrawnOn = some exitDay)
    (hv : exitDay.valid = true)
    (hd : f.terminatedOn = none) :
    ((retentionModel.expected f).2.map
      (fun p => p.1.start)) =
      some (.unknown .unverifiedFact) := by
  rw [within_temporal_scope f hs]
  simp [
    terminatedPath, gated, ht,
    terminationStart, checkedDate,
    TimeOutcome.bind, TimeOutcome.map,
    he, hv, hd
  ]

theorem art14p1_missing_exit
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (ht : f.terminated = some true)
    (he : f.withdrawnOn = none) :
    ((retentionModel.expected f).2.map
      (fun p => p.1.start)) =
      some (.unknown .unverifiedFact) := by
  rw [within_temporal_scope f hs]
  simp [
    terminatedPath, gated, ht,
    terminationStart, checkedDate, TimeOutcome.bind, he
  ]

theorem art14p1_invalid_termination_date
    (f : CaseFacts) (exitDay endDay : Ymd)
    (hs : temporalModel.expected f = .determined true)
    (ht : f.terminated = some true)
    (he : f.withdrawnOn = some exitDay)
    (hd : f.terminatedOn = some endDay)
    (hev : exitDay.valid = true)
    (hdv : endDay.valid = false) :
    ((retentionModel.expected f).2.map
      (fun p => p.1.start)) =
      some (.unknown .invalidDate) := by
  rw [within_temporal_scope f hs]
  simp [
    terminatedPath, gated, ht,
    terminationStart, checkedDate,
    TimeOutcome.bind, TimeOutcome.map,
    he, hd, hev, hdv
  ]

theorem art14p1_not_terminated
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (ht : f.terminated = some false) :
    ((retentionModel.expected f).2.map Prod.fst) =
      some {
        basis := .determined none
        start := .determined none
      } := by
  rw [within_temporal_scope f hs]
  simp [terminatedPath, gated, ht]

theorem art14p1_unknown_termination
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (ht : f.terminated = none) :
    ((retentionModel.expected f).2.map Prod.fst) =
      some {
        basis := .unknown .unverifiedFact
        start := .unknown .unverifiedFact
      } := by
  rw [within_temporal_scope f hs]
  simp [terminatedPath, gated, ht]

/-! ## 13. JG14-S2 全称证明 -/

theorem art14p2_support
    (f : CaseFacts) (exitDay : Ymd)
    (hs : temporalModel.expected f = .determined true)
    (hi : f.invalidContract = some true)
    (hu : f.unfinished = some true)
    (hc : f.claimantContractor = some true)
    (hq : f.claimCompensationBasis = some true)
    (he : f.withdrawnOn = some exitDay)
    (hv : exitDay.valid = true) :
    ((retentionModel.expected f).2.map Prod.snd) =
      some {
        basis := .determined
          (some (.earnedCompensation, f.earnedCompensationFen))
        start := .determined (some exitDay)
      } := by
  rw [art14p2_branch f hs hi hu]
  simp [
    compensationBasis, actionEvidence, evidenceAnd, gated,
    invalidContractStart, checkedDate, TimeOutcome.map,
    hc, hq, he, hv
  ]

/-- 工程已经完工，不触发第2款特别规则。 -/
theorem art14p2_completed
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (hu : f.unfinished = some false) :
    ((retentionModel.expected f).2.map Prod.snd) =
      some {
        basis := .determined none
        start := .determined none
      } := by
  rw [within_temporal_scope f hs]
  simp [
    invalidUnfinishedPath, invalidUnfinishedEvidence,
    evidenceAnd, gated, hu
  ]

theorem art14p2_not_invalid
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (hi : f.invalidContract = some false) :
    ((retentionModel.expected f).2.map Prod.snd) =
      some {
        basis := .determined none
        start := .determined none
      } := by
  rw [within_temporal_scope f hs]
  simp [
    invalidUnfinishedPath, invalidUnfinishedEvidence,
    evidenceAnd, gated, hi
  ]

theorem art14p2_unknown_validity
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (hi : f.invalidContract = none)
    (hu : f.unfinished = some true) :
    ((retentionModel.expected f).2.map Prod.snd) =
      some {
        basis := .unknown .unverifiedFact
        start := .unknown .unverifiedFact
      } := by
  rw [within_temporal_scope f hs]
  simp [
    invalidUnfinishedPath, invalidUnfinishedEvidence,
    evidenceAnd, gated, hi, hu
  ]

theorem art14p2_unknown_completion
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (hi : f.invalidContract = some true)
    (hu : f.unfinished = none) :
    ((retentionModel.expected f).2.map Prod.snd) =
      some {
        basis := .unknown .unverifiedFact
        start := .unknown .unverifiedFact
      } := by
  rw [within_temporal_scope f hs]
  simp [
    invalidUnfinishedPath, invalidUnfinishedEvidence,
    evidenceAnd, gated, hi, hu
  ]

theorem art14p2_no_basis_claim
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (hi : f.invalidContract = some true)
    (hu : f.unfinished = some true)
    (hq : f.claimCompensationBasis = some false) :
    ((retentionModel.expected f).2.map Prod.snd) =
      some {
        basis := .determined none
        start := invalidContractStart f
      } := by
  rw [art14p2_branch f hs hi hu]
  simp [
    compensationBasis, actionEvidence,
    evidenceAnd, gated, hq
  ]

theorem art14p2_unknown_basis_claim
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (hi : f.invalidContract = some true)
    (hu : f.unfinished = some true)
    (hc : f.claimantContractor = some true)
    (hq : f.claimCompensationBasis = none) :
    ((retentionModel.expected f).2.map
      (fun p => p.2.basis)) =
      some (.unknown .unverifiedFact) := by
  rw [within_temporal_scope f hs]
  simp [
    invalidUnfinishedPath, invalidUnfinishedEvidence,
    compensationBasis, actionEvidence,
    evidenceAnd, gated, hi, hu, hc, hq
  ]

theorem art14p2_missing_exit
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (hi : f.invalidContract = some true)
    (hu : f.unfinished = some true)
    (he : f.withdrawnOn = none) :
    ((retentionModel.expected f).2.map
      (fun p => p.2.start)) =
      some (.unknown .unverifiedFact) := by
  rw [within_temporal_scope f hs]
  simp [
    invalidUnfinishedPath, invalidUnfinishedEvidence,
    evidenceAnd, gated, invalidContractStart,
    checkedDate, TimeOutcome.map, hi, hu, he
  ]

theorem art14p2_invalid_exit
    (f : CaseFacts) (exitDay : Ymd)
    (hs : temporalModel.expected f = .determined true)
    (hi : f.invalidContract = some true)
    (hu : f.unfinished = some true)
    (he : f.withdrawnOn = some exitDay)
    (hv : exitDay.valid = false) :
    ((retentionModel.expected f).2.map
      (fun p => p.2.start)) =
      some (.unknown .invalidDate) := by
  rw [within_temporal_scope f hs]
  simp [
    invalidUnfinishedPath, invalidUnfinishedEvidence,
    evidenceAnd, gated, invalidContractStart,
    checkedDate, TimeOutcome.map, hi, hu, he, hv
  ]

/-! ## 14. 跨款隔离与基数证据边界 -/

/--
第2款完全独立于解除日期。

修改解除日期不会改变第2款基数或者起算结果，
包括将解除日期修改为未知或者无效日期。
-/
theorem art14p2_termination_date_irrelevant
    (f : CaseFacts) (d : Option Ymd) :
    ((retentionModel.expected
      { f with terminatedOn := d }).2.map Prod.snd) =
    ((retentionModel.expected f).2.map Prod.snd) := by
  have hscope :
      temporalModel.expected { f with terminatedOn := d } =
        temporalModel.expected f := by
    unfold temporalModel temporalScope <;> rfl
  cases hs : temporalModel.expected f with
  | determined applies =>
    cases applies with
    | false =>
      rw [outside_temporal_scope _ (hscope.trans hs),
        outside_temporal_scope f hs]
    | true =>
      rw [within_temporal_scope _ (hscope.trans hs),
        within_temporal_scope f hs] <;>
        simp only [Option.map, invalidUnfinishedPath,
          invalidUnfinishedEvidence, compensationBasis,
          actionEvidence, invalidContractStart] <;> rfl
  | unknown reason =>
    rw [unresolved_temporal_scope _ reason (hscope.trans hs),
      unresolved_temporal_scope f reason hs]

theorem art14p2_earned_price_irrelevant
    (f : CaseFacts) (n : Option Nat) :
    ((retentionModel.expected
      { f with earnedPriceFen := n }).2.map Prod.snd) =
    ((retentionModel.expected f).2.map Prod.snd) := by
  have hscope :
      temporalModel.expected { f with earnedPriceFen := n } =
        temporalModel.expected f := by
    unfold temporalModel temporalScope <;> rfl
  cases hs : temporalModel.expected f with
  | determined applies =>
    cases applies with
    | false =>
      rw [outside_temporal_scope _ (hscope.trans hs),
        outside_temporal_scope f hs]
    | true =>
      rw [within_temporal_scope _ (hscope.trans hs),
        within_temporal_scope f hs] <;>
        simp only [Option.map, invalidUnfinishedPath,
          invalidUnfinishedEvidence, compensationBasis,
          actionEvidence, invalidContractStart] <;> rfl
  | unknown reason =>
    rw [unresolved_temporal_scope _ reason (hscope.trans hs),
      unresolved_temporal_scope f reason hs]

theorem art14p1_compensation_irrelevant
    (f : CaseFacts) (n : Option Nat) :
    ((retentionModel.expected
      { f with earnedCompensationFen := n }).2.map Prod.fst) =
    ((retentionModel.expected f).2.map Prod.fst) := by
  have hscope :
      temporalModel.expected { f with earnedCompensationFen := n } =
        temporalModel.expected f := by
    unfold temporalModel temporalScope <;> rfl
  cases hs : temporalModel.expected f with
  | determined applies =>
    cases applies with
    | false =>
      rw [outside_temporal_scope _ (hscope.trans hs),
        outside_temporal_scope f hs]
    | true =>
      rw [within_temporal_scope _ (hscope.trans hs),
        within_temporal_scope f hs] <;>
        simp only [Option.map, terminatedPath, priceBasis,
          actionEvidence, terminationStart] <;> rfl
  | unknown reason =>
    rw [unresolved_temporal_scope _ reason (hscope.trans hs),
      unresolved_temporal_scope f reason hs]

/-- 任何应得金额均按实际输入保留，不乘预留比例。 -/
theorem art14p1_exact_basis
    (f : CaseFacts) (n : Option Nat)
    (hs : temporalModel.expected f = .determined true)
    (ht : f.terminated = some true)
    (hc : f.claimantContractor = some true)
    (hq : f.claimPriceBasis = some true)
    (hn : f.earnedPriceFen = n) :
    ((retentionModel.expected f).2.map
      (fun p => p.1.basis)) =
      some (.determined (some (.earnedPrice, n))) := by
  rw [within_temporal_scope f hs]
  simp [
    terminatedPath, gated, priceBasis, actionEvidence,
    evidenceAnd, ht, hc, hq, hn
  ]

theorem art14p2_exact_basis
    (f : CaseFacts) (n : Option Nat)
    (hs : temporalModel.expected f = .determined true)
    (hi : f.invalidContract = some true)
    (hu : f.unfinished = some true)
    (hc : f.claimantContractor = some true)
    (hq : f.claimCompensationBasis = some true)
    (hn : f.earnedCompensationFen = n) :
    ((retentionModel.expected f).2.map
      (fun p => p.2.basis)) =
      some (.determined (some (.earnedCompensation, n))) := by
  rw [within_temporal_scope f hs]
  simp [
    invalidUnfinishedPath, invalidUnfinishedEvidence,
    gated, compensationBasis, actionEvidence,
    evidenceAnd, hi, hu, hc, hq, hn
  ]

/-! ## 15. JG14-S1 非空合成对照 -/

example :
    let f : CaseFacts := {
      newConstructionFirstInstance := some true
      acceptedOn := some ⟨2026, 6, 30⟩
      terminated := some true
      invalidContract := some false
      unfinished := some true
      claimantContractor := some true
      claimPriceBasis := some true
      earnedPriceFen := some 80000000
      withdrawnOn := some ⟨2026, 7, 5⟩
      terminatedOn := some ⟨2026, 7, 4⟩
    }
    ((retentionModel.expected f).2.map Prod.fst) =
      some {
        basis := .determined (some (.earnedPrice, some 80000000))
        start := .determined (some ⟨2026, 7, 5⟩)
      } ∧
    ((retentionModel.expected {
      f with terminatedOn := some ⟨2026, 7, 5⟩
    }).2.map Prod.fst) =
      some {
        basis := .determined (some (.earnedPrice, some 80000000))
        start := .determined (some ⟨2026, 7, 5⟩)
      } ∧
    ((retentionModel.expected {
      f with terminatedOn := some ⟨2026, 7, 6⟩
    }).2.map Prod.fst) =
      some {
        basis := .determined (some (.earnedPrice, some 80000000))
        start := .determined (some ⟨2026, 7, 6⟩)
      } ∧
    ((retentionModel.expected {
      f with terminatedOn := none
    }).2.map Prod.fst) =
      some {
        basis := .determined (some (.earnedPrice, some 80000000))
        start := .unknown .unverifiedFact
      } ∧
    ((retentionModel.expected {
      f with terminatedOn := some ⟨2026, 7, 32⟩
    }).2.map Prod.fst) =
      some {
        basis := .determined (some (.earnedPrice, some 80000000))
        start := .unknown .invalidDate
      } := by
  dsimp only
  repeat' apply And.intro
  all_goals first | rfl | decide

/-! ## 16. JG14-S2 非空合成对照 -/

example :
    let f : CaseFacts := {
      newConstructionFirstInstance := some true
      acceptedOn := some ⟨2026, 6, 30⟩
      terminated := some false
      invalidContract := some true
      unfinished := some true
      claimantContractor := some true
      claimCompensationBasis := some true
      earnedPriceFen := some 80000000
      earnedCompensationFen := some 60000000
      withdrawnOn := some ⟨2026, 7, 5⟩
      terminatedOn := some ⟨2026, 7, 6⟩
    }
    retentionModel.expected f =
      (.determined true, some (
        {
          basis := .determined none
          start := .determined none
        },
        {
          basis := .determined
            (some (.earnedCompensation, some 60000000))
          start := .determined (some ⟨2026, 7, 5⟩)
        }
      )) ∧
    ((retentionModel.expected {
      f with earnedCompensationFen := none
    }).2.map Prod.snd) =
      some {
        basis := .determined (some (.earnedCompensation, none))
        start := .determined (some ⟨2026, 7, 5⟩)
      } ∧
    ((retentionModel.expected {
      f with earnedCompensationFen := some 0
    }).2.map Prod.snd) =
      some {
        basis := .determined (some (.earnedCompensation, some 0))
        start := .determined (some ⟨2026, 7, 5⟩)
      } ∧
    ((retentionModel.expected {
      f with unfinished := some false
    }).2.map Prod.snd) =
      some {
        basis := .determined none
        start := .determined none
      } ∧
    ((retentionModel.expected {
      f with unfinished := none
    }).2.map Prod.snd) =
      some {
        basis := .unknown .unverifiedFact
        start := .unknown .unverifiedFact
      } ∧
    ((retentionModel.expected {
      f with withdrawnOn := some ⟨2026, 2, 29⟩
    }).2.map Prod.snd) =
      some {
        basis := .determined
          (some (.earnedCompensation, some 60000000))
        start := .unknown .invalidDate
      } := by
  dsimp only
  repeat' apply And.intro
  all_goals first | rfl | decide

/-! ## 17. 主张、主体、金额和起算日相互隔离 -/

example :
    let f : CaseFacts := {
      newConstructionFirstInstance := some true
      acceptedOn := some ⟨2026, 6, 30⟩
      terminated := some true
      invalidContract := some false
      claimantContractor := some true
      claimPriceBasis := some true
      earnedPriceFen := none
      withdrawnOn := some ⟨2026, 7, 5⟩
      terminatedOn := some ⟨2026, 7, 6⟩
    }
    ((retentionModel.expected f).2.map Prod.fst) =
      some {
        basis := .determined (some (.earnedPrice, none))
        start := .determined (some ⟨2026, 7, 6⟩)
      } ∧
    ((retentionModel.expected {
      f with claimPriceBasis := some false
    }).2.map Prod.fst) =
      some {
        basis := .determined none
        start := .determined (some ⟨2026, 7, 6⟩)
      } ∧
    ((retentionModel.expected {
      f with claimantContractor := none
    }).2.map Prod.fst) =
      some {
        basis := .unknown .unverifiedFact
        start := .determined (some ⟨2026, 7, 6⟩)
      } ∧
    ((retentionModel.expected {
      f with claimantContractor := some false
    }).2.map Prod.fst) =
      some {
        basis := .determined none
        start := .determined (some ⟨2026, 7, 6⟩)
      } ∧
    ((retentionModel.expected {
      f with withdrawnOn := none
    }).2.map Prod.fst) =
      some {
        basis := .determined (some (.earnedPrice, none))
        start := .unknown .unverifiedFact
      } := by
  dsimp only
  repeat' apply And.intro
  all_goals first | rfl | decide

/-! ## 18. 时际适用非空边界 -/

example :
    let f : CaseFacts := {
      newConstructionFirstInstance := some true
      acceptedOn := some ⟨2026, 6, 30⟩
      terminated := some true
      claimantContractor := some true
      claimPriceBasis := some true
      earnedPriceFen := some 100000
      withdrawnOn := some ⟨2026, 5, 1⟩
      terminatedOn := some ⟨2026, 4, 30⟩
    }
    retentionModel.expected {
      f with acceptedOn := some ⟨2026, 6, 29⟩
    } = (.determined false, none) ∧
    ((retentionModel.expected f).2.map Prod.fst) =
      some {
        basis := .determined (some (.earnedPrice, some 100000))
        start := .determined (some ⟨2026, 5, 1⟩)
      } ∧
    retentionModel.expected {
      f with acceptedOn := none
    } = (.unknown .unverifiedFact, none) ∧
    retentionModel.expected {
      f with acceptedOn := some ⟨2026, 6, 31⟩
    } = (.unknown .invalidDate, none) ∧
    retentionModel.expected {
      f with newConstructionFirstInstance := none
    } = (.unknown .unverifiedFact, none) ∧
    retentionModel.expected {
      f with newConstructionFirstInstance := some false
    } = (.determined false, none) := by
  dsimp only
  repeat' apply And.intro
  all_goals first | rfl | decide

/-!
## 19. 反例：一律采用退场日不能覆盖第1款

以下为合成对照，不冒充真实裁判事实。
-/

example :
    let f : CaseFacts := {
      newConstructionFirstInstance := some true
      acceptedOn := some ⟨2026, 6, 30⟩
      terminated := some true
      withdrawnOn := some ⟨2026, 7, 5⟩
      terminatedOn := some ⟨2026, 7, 6⟩
    }
    ((retentionModel.expected f).2.map
      (fun p => p.1.start)) ≠
      some (.determined (some ⟨2026, 7, 5⟩)) := by
  dsimp only
  decide

/--
反例：第1款较晚日期算法不能直接移植到第2款。
-/
example :
    let f : CaseFacts := {
      newConstructionFirstInstance := some true
      acceptedOn := some ⟨2026, 6, 30⟩
      invalidContract := some true
      unfinished := some true
      withdrawnOn := some ⟨2026, 7, 5⟩
      terminatedOn := some ⟨2026, 7, 6⟩
    }
    ((retentionModel.expected f).2.map
      (fun p => p.2.start)) ≠
      some (.determined (some ⟨2026, 7, 6⟩)) := by
  dsimp only
  decide

/-! ## 20. 明列映射及共享动作内核锚 -/

example :
    basisModel.expected =
      [.earnedPrice, .earnedCompensation] := rfl

example :
    basisMapping.entries = [
      ("应得工程价款", [.earnedPrice]),
      ("应得折价补偿款", [.earnedCompensation])
    ] := rfl

example :
    actionMapping.entries = [
      ("承包人主张预留工程质量保证金以其应得工程价款为基数计算",
        [.claimPriceBasis]),
      ("承包人主张预留工程质量保证金以其应得折价补偿款为基数计算",
        [.claimCompensationBasis])
    ] := rfl

example :
    actionAdapter.expected .claimPriceBasis = [.request] ∧
    actionAdapter.expected .claimCompensationBasis = [.request] :=
  ⟨rfl, rfl⟩

end CnLaw.Semantics.RetentionReturnStart
