import Std
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.TimePeriod
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 建设工程修复费用请求

JG16：法释〔2026〕12号第16条、第23条。

S1：承包人原因导致工程质量不符合约定，
发包人未通知修复即请求先行支付修复费用。

S2：承包人拒绝修复或者在合理期限内未修复至符合约定，
发包人实际修复后请求承担合理修复费用。

解释二于2026-03-17通过，2026-06-29公布，
自2026-06-30起施行。

区分明确反证、证据未知、特别规则不适用及明确不予支持。
不计算具体费用，不判断质量保证金、优先受偿权、
合同解除效力或其他独立请求权。
-/

namespace CnLaw.Semantics.ConstructionRepairCosts

open CnLaw
open CnLaw.LawSource
open CnLaw.Interpretation
open CnLaw.TimePeriod
  (Ymd TimeOutcome TimeUnknownReason)
open CnLaw.Organization (FactStatus)
open CnLaw.Semantics.Shared.ActionVocabulary (Action)

/-! ## 1. 版本化法源 -/

@[legal_source]
def art16p1Source : SourceText where
  provision := {
    law := .pending "construction_contract_interp2"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（二）"
    edition := "2026-03-17"
    article := .ordinary 16
    paragraph := "1"
  }
  quotation :=
    "因承包人原因致使建设工程质量不符合约定，发包人未通知承包人修复而请求判令承包人先行支付修复费用的，人民法院不予支持。"

@[legal_source]
def art16p2Source : SourceText where
  provision := {
    law := .pending "construction_contract_interp2"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（二）"
    edition := "2026-03-17"
    article := .ordinary 16
    paragraph := "2"
  }
  quotation :=
    "承包人拒绝修复或者在合理期限内未修复至符合约定，发包人修复后请求承包人承担合理修复费用的，人民法院应予支持。"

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
def civil801Source : SourceText where
  provision := {
    law := .registered "cn_03_001"
    edition := "2020-05-28"
    article := .ordinary 801
    paragraph := "1"
  }
  quotation :=
    "因施工人的原因致使建设工程质量不符合约定的，发包人有权请求施工人在合理期限内无偿修理或者返工、改建。经过修理或者返工、改建后，造成逾期交付的，施工人应当承担违约责任。"

@[legal_source]
def civil793p2Source : SourceText where
  provision := {
    law := .registered "cn_03_001"
    edition := "2020-05-28"
    article := .ordinary 793
    paragraph := "2"
  }
  quotation :=
    "建设工程施工合同无效，且建设工程经验收不合格的，按照以下情形处理：\n（一）修复后的建设工程经验收合格的，发包人可以请求承包人承担修复费用；"

@[legal_source]
def interp1Art12Source : SourceText where
  provision := {
    law := .pending "construction_contract_interp1"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（一）"
    edition := "2020-12-25"
    article := .ordinary 12
    paragraph := "1"
  }
  quotation :=
    "因承包人的原因造成建设工程质量不符合约定，承包人拒绝修理、返工或者改建，发包人请求减少支付工程价款的，人民法院应予支持。"

@[legal_source]
def interp1Art16Source : SourceText where
  provision := {
    law := .pending "construction_contract_interp1"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（一）"
    edition := "2020-12-25"
    article := .ordinary 16
    paragraph := "1"
  }
  quotation :=
    "发包人在承包人提起的建设工程施工合同纠纷案件中，以建设工程质量不符合合同约定或者法律规定为由，就承包人支付违约金或者赔偿修理、返工、改建的合理费用等损失提出反诉的，人民法院可以合并审理。"

/-! ## 2. 法律解释 -/

def temporalReading : Reading SourceText where
  source := art23p2Source
  methods := [.literal, .systematic]
  conclusion :=
    "2026年6月30日起新受理的一审建设工程施工合同纠纷案件适用解释二。"
  scopeNote :=
    "采用法院实际受理日期，不以合同订立、工程修复、起诉或裁判日期替代。"
  supporting := [
    ⟨art23p1Source, .companionNorm,
      "确定施行日期，包含施行当日。"⟩,
    ⟨art23p3Source, .companionNorm,
      "保留新旧司法解释的衔接规则。"⟩
  ]
  assumptions := [
    "先核验已提供的公历日期是否合法。",
    "不适用本解释不等于请求权不存在。"
  ]
  externalFacts := [
    "案件是否属于新受理的一审建设工程施工合同纠纷。",
    "法院实际受理日期。"
  ]

def repairReading : Reading SourceText where
  source := art16p1Source
  methods := [.literal, .systematic, .purposive]
  conclusion :=
    "未通知修复的先行支付请求适用第一款否定规则；拒修或者合理期限内未修复达标且发包人实际修复后的合理费用请求适用第二款支持规则。"
  scopeNote :=
    "仅判断第16条的特定请求，不替代全部实体责任、举证责任及费用数额裁判。"
  supporting := [
    ⟨art16p2Source, .companionNorm,
      "实际修复后的合理修复费用请求。"⟩,
    ⟨art23p1Source, .companionNorm,
      "解释二施行日期。"⟩,
    ⟨art23p2Source, .companionNorm,
      "新受理一审案件的适用范围。"⟩,
    ⟨art23p3Source, .companionNorm,
      "与此前司法解释不一致时的衔接。"⟩,
    ⟨civil801Source, .relatedProvision,
      "施工人无偿修理、返工、改建及合理期限的主法基础。"⟩,
    ⟨civil793p2Source, .relatedProvision,
      "合同无效情形下修复费用请求的独立规范依据；引文为第二款第一项。"⟩,
    ⟨interp1Art12Source, .relatedProvision,
      "拒绝修理时减少支付工程价款的不同请求路径。"⟩,
    ⟨interp1Art16Source, .relatedProvision,
      "合理修复费用等损失反诉的合并审理规则。"⟩
  ]
  assumptions := [
    "一次判断针对同一工程质量缺陷及同一具体请求。",
    "第二款延续第一款的承包人原因及质量不符合约定背景。",
    "拒绝修复与合理期限内未修复达标是析取条件，不要求同时成立。",
    "已通知仅排除第一款特定否定条件，不当然取得先行支付请求权。",
    "第二款的文义路径不额外要求独立的通知证明；严格通知路径作为解释对照保留。",
    "严格通知路径仅表示第二款支持条件的收紧，不将该路径未成立解释为第一款明确驳回。",
    "合理费用证据针对可认定的合理部分，不要求全部申报费用均合理或已实际付清。"
  ]
  externalFacts := [
    "当事人身份、请求对象及请求类型。",
    "质量不符合约定及承包人原因之间的关联。",
    "修复通知的内容、到达及相关时间顺序。",
    "承包人是否拒绝修复。",
    "合理期限及期限内是否修复至符合约定。",
    "发包人是否已经对相应缺陷实施修复。",
    "修复范围、必要性、费用合理性及相应证据。",
    "发包人过错、紧急修复及其他独立抗辩或请求权。"
  ]

/-! ## 3. 两类请求动作 -/

@[legal_model, legal_action]
inductive RepairClaim where
  | advancePayment
  | reasonableCostsAfterRepair
  deriving DecidableEq, Repr

@[legal_model]
def claimModel : LegalModel (List RepairClaim) where
  reading := repairReading
  expected := [.advancePayment, .reasonableCostsAfterRepair]

@[legal_model]
def claimMapping :
    LegalModel.EnumerationMapping claimModel where
  entries := [
    ("请求判令承包人先行支付修复费用",
      [.advancePayment]),
    ("请求承包人承担合理修复费用",
      [.reasonableCostsAfterRepair])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := List.Perm.refl _

@[legal_model]
def claimActionAdapter :
    LegalModel (RepairClaim → List Action) where
  reading := repairReading
  expected := fun
    | .advancePayment => [.request]
    | .reasonableCostsAfterRepair => [.request]

/-! ## 4. 第二款的两个并列触发条件

这里表示请求权判断的事实条件，而非承包人动作权限。
-/

@[legal_model, legal_non_action]
inductive RepairGround where
  | refusal
  | failureWithinReasonablePeriod
  deriving DecidableEq, Repr

@[legal_model]
def groundModel : LegalModel (List RepairGround) where
  reading := repairReading
  expected := [.refusal, .failureWithinReasonablePeriod]

@[legal_model]
def groundMapping :
    LegalModel.EnumerationMapping groundModel where
  entries := [
    ("拒绝修复", [.refusal]),
    ("在合理期限内未修复至符合约定",
      [.failureWithinReasonablePeriod])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := List.Perm.refl _

/-! ## 5. 第23条适用范围 -/

@[legal_model]
structure CaseScope where
  newFirstInstance : FactStatus
  acceptedOn : Option Ymd
  deriving Repr, DecidableEq

@[legal_model]
def effectiveDate : Ymd := ⟨2026, 6, 30⟩

@[legal_model]
def evaluateTemporal (s : CaseScope) : TimeOutcome Bool :=
  match s.acceptedOn with
  | none =>
    match s.newFirstInstance with
    | .negated => .determined false
    | _ => .unknown .unverifiedFact
  | some d =>
    if !d.valid then
      .unknown .invalidDate
    else if d.lt effectiveDate then
      .determined false
    else
      match s.newFirstInstance with
      | .established => .determined true
      | .negated => .determined false
      | .undetermined => .unknown .unverifiedFact

@[legal_model]
def temporalModel :
    LegalModel (CaseScope → TimeOutcome Bool) where
  reading := temporalReading
  expected := evaluateTemporal

/-! ## 6. 个案事实

所有FactStatus字段均区分已证实、已证伪和未查明。

notice:
先行支付路径指提出请求前的修复通知；
修复后费用路径指自行组织修复前的通知。

reasonablePeriodFailed:
已认定合理期限届满且未修复至符合约定。
尚在期限内不属于该事实成立。

employerRepaired:
发包人自行或者组织第三人实际修复相应缺陷，
不包括仅取得报价、鉴定意见或者计划修复。

reasonableCosts:
已具有足以认定合理修复费用部分的事实依据，
不等于本模块已经确定具体金额。
-/

@[legal_model]
structure RepairFacts where
  scope : CaseScope
  claim : RepairClaim
  employerClaim : FactStatus
  contractorCause : FactStatus
  qualityNonconforming : FactStatus
  notice : FactStatus
  refused : FactStatus
  reasonablePeriodFailed : FactStatus
  employerRepaired : FactStatus
  reasonableCosts : FactStatus
  deriving Repr, DecidableEq

@[legal_model]
def commonFacts (f : RepairFacts) : FactStatus :=
  f.employerClaim.and
    (f.contractorCause.and f.qualityNonconforming)

@[legal_model]
def groundEvidence
    (f : RepairFacts) (g : RepairGround) : FactStatus :=
  match g with
  | .refusal => f.refused
  | .failureWithinReasonablePeriod =>
    f.reasonablePeriodFailed

@[legal_model]
def replacementRepairGround (f : RepairFacts) : FactStatus :=
  (groundEvidence f .refusal).or
    (groundEvidence f .failureWithinReasonablePeriod)

@[legal_model]
def postRepairEvidence (f : RepairFacts) : FactStatus :=
  (replacementRepairGround f).and
    (f.employerRepaired.and f.reasonableCosts)

/-! ## 7. 第16条实际判断

TimeOutcome (Option Bool) 的法律含义：

* determined (some true)：本条明确支持该请求。
* determined (some false)：本条明确不予支持该请求。
* determined none：本条对应特别规则未成立，
  或者不能据此取得确定的支持、否定结论。
* unknown unverifiedFact：决定性事实尚未查明。
* unknown invalidDate：已提供的受理日期不合法。

determined none 不表示实体败诉。

返回有序二元组：
第一项为文义及体系解释路径；
第二项为第二款另要求通知的严格通知对照路径。

两项仅在第二款可能分歧。
-/

@[legal_model]
def advanceEffect
    (notice : FactStatus) : TimeOutcome (Option Bool) :=
  match notice with
  | .negated => .determined (some false)
  | .established => .determined none
  | .undetermined => .unknown .unverifiedFact

@[legal_model]
def supportIf
    (facts : FactStatus) : TimeOutcome (Option Bool) :=
  match facts with
  | .established => .determined (some true)
  | .negated => .determined none
  | .undetermined => .unknown .unverifiedFact

@[legal_model]
def evaluateRepair (f : RepairFacts) :
    TimeOutcome (Option Bool) × TimeOutcome (Option Bool) :=
  match temporalModel.expected f.scope with
  | .unknown reason => (.unknown reason, .unknown reason)
  | .determined false => (.determined none, .determined none)
  | .determined true =>
    match commonFacts f with
    | .negated => (.determined none, .determined none)
    | .undetermined =>
      (.unknown .unverifiedFact, .unknown .unverifiedFact)
    | .established =>
      match f.claim with
      | .advancePayment =>
        let result := advanceEffect f.notice
        (result, result)
      | .reasonableCostsAfterRepair =>
        let evidence := postRepairEvidence f
        (supportIf evidence,
          supportIf (f.notice.and evidence))

@[legal_model]
def repairModel :
    LegalModel
      (RepairFacts →
        TimeOutcome (Option Bool) × TimeOutcome (Option Bool)) where
  reading := repairReading
  expected := evaluateRepair

/-! ## 8. 词项、枚举及动作适配的内核锚 -/

theorem claim_mapping_exact :
    claimMapping.entries = [
      ("请求判令承包人先行支付修复费用",
        [RepairClaim.advancePayment]),
      ("请求承包人承担合理修复费用",
        [RepairClaim.reasonableCostsAfterRepair])
    ] := rfl

theorem ground_mapping_exact :
    groundMapping.entries = [
      ("拒绝修复", [RepairGround.refusal]),
      ("在合理期限内未修复至符合约定",
        [RepairGround.failureWithinReasonablePeriod])
    ] := rfl

theorem claims_remain_distinct :
    RepairClaim.advancePayment ≠
      RepairClaim.reasonableCostsAfterRepair := by
  decide

theorem claim_adapter_exact (a : RepairClaim) :
    claimActionAdapter.expected a = [.request] := by
  cases a <;> rfl

theorem ground_evidence_exact (f : RepairFacts) :
    groundEvidence f .refusal = f.refused ∧
    groundEvidence f .failureWithinReasonablePeriod =
      f.reasonablePeriodFailed := by
  exact ⟨rfl, rfl⟩

theorem alternative_grounds_exact (f : RepairFacts) :
    replacementRepairGround f =
      f.refused.or f.reasonablePeriodFailed := rfl

/-! ## 9. 第23条全称边界 -/

theorem temporal_invalid_date
    (stage : FactStatus) (d : Ymd)
    (h : d.valid = false) :
    temporalModel.expected ⟨stage, some d⟩ =
      .unknown .invalidDate := by
  simp [temporalModel, evaluateTemporal, h]

theorem temporal_before_effective
    (stage : FactStatus) (d : Ymd)
    (hv : d.valid = true)
    (hb : d.lt effectiveDate = true) :
    temporalModel.expected ⟨stage, some d⟩ =
      .determined false := by
  simp [temporalModel, evaluateTemporal, hv, hb]

theorem temporal_on_or_after_effective
    (d : Ymd)
    (hv : d.valid = true)
    (hb : d.lt effectiveDate = false) :
    temporalModel.expected ⟨.established, some d⟩ =
      .determined true := by
  simp [temporalModel, evaluateTemporal, hv, hb]

theorem temporal_stage_partition
    (d : Ymd)
    (hv : d.valid = true)
    (hb : d.lt effectiveDate = false) :
    temporalModel.expected ⟨.established, some d⟩ =
      .determined true ∧
    temporalModel.expected ⟨.negated, some d⟩ =
      .determined false ∧
    temporalModel.expected ⟨.undetermined, some d⟩ =
      .unknown .unverifiedFact := by
  simp [temporalModel, evaluateTemporal, hv, hb]

theorem temporal_missing_date :
    temporalModel.expected ⟨.established, none⟩ =
      .unknown .unverifiedFact := rfl

theorem temporal_date_boundary :
    temporalModel.expected
      ⟨.established, some ⟨2026, 6, 29⟩⟩ =
        .determined false ∧
    temporalModel.expected
      ⟨.established, some ⟨2026, 6, 30⟩⟩ =
        .determined true ∧
    temporalModel.expected
      ⟨.established, some ⟨2026, 7, 1⟩⟩ =
        .determined true := by
  exact ⟨rfl, rfl, rfl⟩

theorem temporal_invalid_concrete :
    temporalModel.expected
      ⟨.established, some ⟨2026, 6, 31⟩⟩ =
        .unknown .invalidDate ∧
    temporalModel.expected
      ⟨.established, some ⟨2026, 2, 29⟩⟩ =
        .unknown .invalidDate ∧
    temporalModel.expected
      ⟨.established, some ⟨0, 6, 30⟩⟩ =
        .unknown .invalidDate := by
  exact ⟨rfl, rfl, rfl⟩

theorem temporal_exclusion_not_merits
    (f : RepairFacts)
    (h : temporalModel.expected f.scope = .determined false) :
    repairModel.expected f =
      (.determined none, .determined none) := by
  simp [repairModel, evaluateRepair, h]

theorem temporal_uncertainty_propagates
    (f : RepairFacts) (reason : TimeUnknownReason)
    (h : temporalModel.expected f.scope = .unknown reason) :
    repairModel.expected f =
      (.unknown reason, .unknown reason) := by
  simp [repairModel, evaluateRepair, h]

/-! ## 10. 两类请求的共同事实边界 -/

theorem refuted_common_facts_not_merits
    (f : RepairFacts)
    (ht : temporalModel.expected f.scope = .determined true)
    (hc : commonFacts f = .negated) :
    repairModel.expected f =
      (.determined none, .determined none) := by
  simp [repairModel, evaluateRepair, ht, hc]

theorem missing_common_facts_preserved
    (f : RepairFacts)
    (ht : temporalModel.expected f.scope = .determined true)
    (hc : commonFacts f = .undetermined) :
    repairModel.expected f =
      (.unknown .unverifiedFact,
        .unknown .unverifiedFact) := by
  simp [repairModel, evaluateRepair, ht, hc]

theorem contractor_cause_required
    (s : CaseScope) (a : RepairClaim)
    (n r t p c : FactStatus)
    (h : temporalModel.expected s = .determined true) :
    repairModel.expected
      ⟨s, a, .established, .negated, .established,
        n, r, t, p, c⟩ =
      (.determined none, .determined none) := by
  simp [repairModel, evaluateRepair, commonFacts,
    FactStatus.and, h]

theorem contractor_cause_unknown
    (s : CaseScope) (a : RepairClaim)
    (n r t p c : FactStatus)
    (h : temporalModel.expected s = .determined true) :
    repairModel.expected
      ⟨s, a, .established, .undetermined, .established,
        n, r, t, p, c⟩ =
      (.unknown .unverifiedFact,
        .unknown .unverifiedFact) := by
  simp [repairModel, evaluateRepair, commonFacts,
    FactStatus.and, h]

/-! ## 11. JG16-S1：通知事实的三分边界 -/

/--
对任意拒修、合理期限届满、实际修复及费用证据输入，
第一款特定判断仍由通知状态决定。
-/
theorem advance_notice_partition
    (s : CaseScope) (r t p c : FactStatus)
    (h : temporalModel.expected s = .determined true) :
    repairModel.expected
      ⟨s, .advancePayment,
        .established, .established, .established,
        .negated, r, t, p, c⟩ =
      (.determined (some false), .determined (some false)) ∧
    repairModel.expected
      ⟨s, .advancePayment,
        .established, .established, .established,
        .established, r, t, p, c⟩ =
      (.determined none, .determined none) ∧
    repairModel.expected
      ⟨s, .advancePayment,
        .established, .established, .established,
        .undetermined, r, t, p, c⟩ =
      (.unknown .unverifiedFact, .unknown .unverifiedFact) := by
  simp [repairModel, evaluateRepair, commonFacts,
    FactStatus.and, advanceEffect, h]

theorem advance_notice_never_positive
    (f : RepairFacts)
    (ht : temporalModel.expected f.scope = .determined true)
    (hc : commonFacts f = .established)
    (ha : f.claim = .advancePayment) :
    (repairModel.expected f).1 ≠
      .determined (some true) := by
  cases hn : f.notice <;>
    simp [repairModel, evaluateRepair, ht, hc, ha,
      advanceEffect, hn]

theorem advance_readings_agree
    (f : RepairFacts)
    (ha : f.claim = .advancePayment) :
    (repairModel.expected f).1 =
      (repairModel.expected f).2 := by
  cases ht : temporalModel.expected f.scope with
  | unknown reason =>
    simp [repairModel, evaluateRepair, ht]
  | determined applies =>
    cases applies with
    | false =>
      simp [repairModel, evaluateRepair, ht]
    | true =>
      cases hc : commonFacts f <;>
        simp [repairModel, evaluateRepair, ht, hc, ha]

/-! ## 12. JG16-S2：拒修与合理期限内未修复达标 -/

theorem refusal_suffices_as_ground
    (f : RepairFacts)
    (h : f.refused = .established) :
    replacementRepairGround f = .established := by
  cases ht : f.reasonablePeriodFailed <;>
    simp [replacementRepairGround, groundEvidence,
      FactStatus.or, h, ht]

theorem timeout_suffices_as_ground
    (f : RepairFacts)
    (h : f.reasonablePeriodFailed = .established) :
    replacementRepairGround f = .established := by
  cases hr : f.refused <;>
    simp [replacementRepairGround, groundEvidence,
      FactStatus.or, hr, h]

theorem both_grounds_refuted
    (f : RepairFacts)
    (hr : f.refused = .negated)
    (ht : f.reasonablePeriodFailed = .negated) :
    replacementRepairGround f = .negated := by
  simp [replacementRepairGround, groundEvidence,
    FactStatus.or, hr, ht]

theorem unknown_alternative_not_refuted
    (f : RepairFacts)
    (hr : f.refused = .negated)
    (ht : f.reasonablePeriodFailed = .undetermined) :
    replacementRepairGround f = .undetermined := by
  simp [replacementRepairGround, groundEvidence,
    FactStatus.or, hr, ht]

theorem post_refusal_support
    (s : CaseScope) (other : FactStatus)
    (h : temporalModel.expected s = .determined true) :
    repairModel.expected
      ⟨s, .reasonableCostsAfterRepair,
        .established, .established, .established,
        .established, .established, other,
        .established, .established⟩ =
      (.determined (some true), .determined (some true)) := by
  cases other <;>
    simp [repairModel, evaluateRepair, commonFacts,
      postRepairEvidence, replacementRepairGround,
      groundEvidence, FactStatus.and, FactStatus.or,
      supportIf, h]

theorem post_timeout_support
    (s : CaseScope) (other : FactStatus)
    (h : temporalModel.expected s = .determined true) :
    repairModel.expected
      ⟨s, .reasonableCostsAfterRepair,
        .established, .established, .established,
        .established, other, .established,
        .established, .established⟩ =
      (.determined (some true), .determined (some true)) := by
  cases other <;>
    simp [repairModel, evaluateRepair, commonFacts,
      postRepairEvidence, replacementRepairGround,
      groundEvidence, FactStatus.and, FactStatus.or,
      supportIf, h]

/-! ## 13. 实际修复与合理费用证明 -/

theorem post_before_repair_not_supported
    (s : CaseScope) (n r t c : FactStatus)
    (h : temporalModel.expected s = .determined true) :
    repairModel.expected
      ⟨s, .reasonableCostsAfterRepair,
        .established, .established, .established,
        n, r, t, .negated, c⟩ =
      (.determined none, .determined none) := by
  cases n <;> cases r <;> cases t <;> cases c <;>
    simp [repairModel, evaluateRepair, commonFacts,
      postRepairEvidence, replacementRepairGround,
      groundEvidence, FactStatus.and, FactStatus.or,
      supportIf, h]

theorem post_repair_unknown_preserved
    (s : CaseScope)
    (h : temporalModel.expected s = .determined true) :
    repairModel.expected
      ⟨s, .reasonableCostsAfterRepair,
        .established, .established, .established,
        .established, .established, .negated,
        .undetermined, .established⟩ =
      (.unknown .unverifiedFact, .unknown .unverifiedFact) := by
  simp [repairModel, evaluateRepair, commonFacts,
    postRepairEvidence, replacementRepairGround,
    groundEvidence, FactStatus.and, FactStatus.or,
    supportIf, h]

theorem post_cost_evidence_partition
    (s : CaseScope)
    (h : temporalModel.expected s = .determined true) :
    repairModel.expected
      ⟨s, .reasonableCostsAfterRepair,
        .established, .established, .established,
        .established, .established, .negated,
        .established, .established⟩ =
      (.determined (some true), .determined (some true)) ∧
    repairModel.expected
      ⟨s, .reasonableCostsAfterRepair,
        .established, .established, .established,
        .established, .established, .negated,
        .established, .negated⟩ =
      (.determined none, .determined none) ∧
    repairModel.expected
      ⟨s, .reasonableCostsAfterRepair,
        .established, .established, .established,
        .established, .established, .negated,
        .established, .undetermined⟩ =
      (.unknown .unverifiedFact, .unknown .unverifiedFact) := by
  simp [repairModel, evaluateRepair, commonFacts,
    postRepairEvidence, replacementRepairGround,
    groundEvidence, FactStatus.and, FactStatus.or,
    supportIf, h]

/--
完整刻画第二款文义路径的肯定判断。

证明双向条件，避免仅证明充分性而遗漏
实际修复、合理费用或者两个择一条件。
-/
theorem post_support_iff
    (f : RepairFacts)
    (ht : temporalModel.expected f.scope = .determined true)
    (hc : commonFacts f = .established)
    (ha : f.claim = .reasonableCostsAfterRepair) :
    (repairModel.expected f).1 = .determined (some true) ↔
      (f.refused = .established ∨
        f.reasonablePeriodFailed = .established) ∧
      f.employerRepaired = .established ∧
      f.reasonableCosts = .established := by
  cases hr : f.refused <;>
    cases hd : f.reasonablePeriodFailed <;>
    cases hp : f.employerRepaired <;>
    cases hf : f.reasonableCosts <;>
    simp [repairModel, evaluateRepair, ht, hc, ha,
      postRepairEvidence, replacementRepairGround,
      groundEvidence, FactStatus.and, FactStatus.or,
      supportIf, hr, hd, hp, hf]

/-! ## 14. 解释对照

严格通知路径不会比第二款文义路径更宽。
通知事实不能由拒修、报价或者其他事实机械推定。

该解释对照不是对司法解释新增法定条件，
也不宣布严格路径为已经独立确认的唯一解释。
-/

theorem strict_support_implies_literal
    (f : RepairFacts)
    (ht : temporalModel.expected f.scope = .determined true)
    (hc : commonFacts f = .established)
    (ha : f.claim = .reasonableCostsAfterRepair)
    (hs : (repairModel.expected f).2 =
      .determined (some true)) :
    (repairModel.expected f).1 =
      .determined (some true) := by
  cases hn : f.notice <;>
    cases he : postRepairEvidence f <;>
    simp [repairModel, evaluateRepair, ht, hc, ha,
      hn, he, FactStatus.and, supportIf] at hs ⊢

theorem post_readings_agree_when_notified
    (f : RepairFacts)
    (ht : temporalModel.expected f.scope = .determined true)
    (hc : commonFacts f = .established)
    (ha : f.claim = .reasonableCostsAfterRepair)
    (hn : f.notice = .established) :
    (repairModel.expected f).1 =
      (repairModel.expected f).2 := by
  cases he : postRepairEvidence f <;>
    simp [repairModel, evaluateRepair, ht, hc, ha,
      hn, he, FactStatus.and]

theorem post_notice_reading_disagreement
    (s : CaseScope)
    (h : temporalModel.expected s = .determined true) :
    repairModel.expected
      ⟨s, .reasonableCostsAfterRepair,
        .established, .established, .established,
        .negated, .established, .negated,
        .established, .established⟩ =
      (.determined (some true), .determined none) := by
  simp [repairModel, evaluateRepair, commonFacts,
    postRepairEvidence, replacementRepairGround,
    groundEvidence, FactStatus.and, FactStatus.or,
    supportIf, h]

theorem post_unknown_notice_reading_disagreement
    (s : CaseScope)
    (h : temporalModel.expected s = .determined true) :
    repairModel.expected
      ⟨s, .reasonableCostsAfterRepair,
        .established, .established, .established,
        .undetermined, .established, .negated,
        .established, .established⟩ =
      (.determined (some true), .unknown .unverifiedFact) := by
  simp [repairModel, evaluateRepair, commonFacts,
    postRepairEvidence, replacementRepairGround,
    groundEvidence, FactStatus.and, FactStatus.or,
    supportIf, h]

/-! ## 15. 非空具体反例与单字段变异锚 -/

@[legal_auxiliary "仅供反例对照的假设个案，不构成真实裁判事实或一般法定前提"]
def sampleFacts : RepairFacts :=
  {
    scope := ⟨.established, some ⟨2026, 6, 30⟩⟩
    claim := .advancePayment
    employerClaim := .established
    contractorCause := .established
    qualityNonconforming := .established
    notice := .negated
    refused := .undetermined
    reasonablePeriodFailed := .undetermined
    employerRepaired := .negated
    reasonableCosts := .undetermined
  }

theorem s1_notice_mutation :
    repairModel.expected sampleFacts =
      (.determined (some false), .determined (some false)) ∧
    repairModel.expected
      { sampleFacts with notice := .established } =
      (.determined none, .determined none) ∧
    repairModel.expected
      { sampleFacts with notice := .undetermined } =
      (.unknown .unverifiedFact, .unknown .unverifiedFact) := by
  exact ⟨rfl, rfl, rfl⟩

theorem s1_causation_mutation :
    repairModel.expected
      { sampleFacts with contractorCause := .negated } =
      (.determined none, .determined none) ∧
    repairModel.expected
      { sampleFacts with contractorCause := .undetermined } =
      (.unknown .unverifiedFact, .unknown .unverifiedFact) := by
  exact ⟨rfl, rfl⟩

theorem s1_quality_and_claim_mutation :
    repairModel.expected
      { sampleFacts with qualityNonconforming := .negated } =
      (.determined none, .determined none) ∧
    repairModel.expected
      { sampleFacts with qualityNonconforming := .undetermined } =
      (.unknown .unverifiedFact, .unknown .unverifiedFact) ∧
    repairModel.expected
      { sampleFacts with employerClaim := .negated } =
      (.determined none, .determined none) := by
  exact ⟨rfl, rfl, rfl⟩

@[legal_auxiliary "用于逐字段改变拒修、实际修复、通知和费用证据的假设对照个案"]
def postSample : RepairFacts :=
  {
    sampleFacts with
    claim := .reasonableCostsAfterRepair
    notice := .established
    refused := .established
    reasonablePeriodFailed := .negated
    employerRepaired := .established
    reasonableCosts := .established
  }

theorem s2_refusal_alternative_mutation :
    repairModel.expected postSample =
      (.determined (some true), .determined (some true)) ∧
    repairModel.expected
      { postSample with refused := .negated } =
      (.determined none, .determined none) ∧
    repairModel.expected
      { postSample with refused := .undetermined } =
      (.unknown .unverifiedFact, .unknown .unverifiedFact) ∧
    repairModel.expected
      { postSample with reasonablePeriodFailed := .undetermined } =
      (.determined (some true), .determined (some true)) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem s2_timeout_alternative_mutation :
    repairModel.expected
      { postSample with
        refused := .negated
        reasonablePeriodFailed := .established } =
      (.determined (some true), .determined (some true)) ∧
    repairModel.expected
      { postSample with
        refused := .undetermined
        reasonablePeriodFailed := .established } =
      (.determined (some true), .determined (some true)) ∧
    repairModel.expected
      { postSample with
        refused := .negated
        reasonablePeriodFailed := .undetermined } =
      (.unknown .unverifiedFact, .unknown .unverifiedFact) := by
  exact ⟨rfl, rfl, rfl⟩

theorem s2_actual_repair_mutation :
    repairModel.expected postSample =
      (.determined (some true), .determined (some true)) ∧
    repairModel.expected
      { postSample with employerRepaired := .negated } =
      (.determined none, .determined none) ∧
    repairModel.expected
      { postSample with employerRepaired := .undetermined } =
      (.unknown .unverifiedFact, .unknown .unverifiedFact) := by
  exact ⟨rfl, rfl, rfl⟩

theorem s2_reasonable_cost_mutation :
    repairModel.expected postSample =
      (.determined (some true), .determined (some true)) ∧
    repairModel.expected
      { postSample with reasonableCosts := .negated } =
      (.determined none, .determined none) ∧
    repairModel.expected
      { postSample with reasonableCosts := .undetermined } =
      (.unknown .unverifiedFact, .unknown .unverifiedFact) := by
  exact ⟨rfl, rfl, rfl⟩

theorem s2_notification_reading_mutation :
    repairModel.expected postSample =
      (.determined (some true), .determined (some true)) ∧
    repairModel.expected
      { postSample with notice := .negated } =
      (.determined (some true), .determined none) ∧
    repairModel.expected
      { postSample with notice := .undetermined } =
      (.determined (some true), .unknown .unverifiedFact) := by
  exact ⟨rfl, rfl, rfl⟩

theorem s1_temporal_mutation :
    repairModel.expected
      { sampleFacts with scope :=
        ⟨.established, some ⟨2026, 6, 29⟩⟩ } =
      (.determined none, .determined none) ∧
    repairModel.expected sampleFacts =
      (.determined (some false), .determined (some false)) ∧
    repairModel.expected
      { sampleFacts with scope := ⟨.established, none⟩ } =
      (.unknown .unverifiedFact, .unknown .unverifiedFact) ∧
    repairModel.expected
      { sampleFacts with scope :=
        ⟨.established, some ⟨2026, 6, 31⟩⟩ } =
      (.unknown .invalidDate, .unknown .invalidDate) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem s2_temporal_mutation :
    repairModel.expected
      { postSample with scope :=
        ⟨.established, some ⟨2026, 6, 29⟩⟩ } =
      (.determined none, .determined none) ∧
    repairModel.expected postSample =
      (.determined (some true), .determined (some true)) ∧
    repairModel.expected
      { postSample with scope :=
        ⟨.established, some ⟨2026, 7, 1⟩⟩ } =
      (.determined (some true), .determined (some true)) ∧
    repairModel.expected
      { postSample with scope := ⟨.established, none⟩ } =
      (.unknown .unverifiedFact, .unknown .unverifiedFact) ∧
    repairModel.expected
      { postSample with scope :=
        ⟨.established, some ⟨2026, 2, 29⟩⟩ } =
      (.unknown .invalidDate, .unknown .invalidDate) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem s2_non_first_instance_mutation :
    repairModel.expected
      { postSample with scope :=
        ⟨.negated, some ⟨2026, 6, 30⟩⟩ } =
      (.determined none, .determined none) ∧
    repairModel.expected
      { postSample with scope :=
        ⟨.undetermined, some ⟨2026, 6, 30⟩⟩ } =
      (.unknown .unverifiedFact, .unknown .unverifiedFact) := by
  exact ⟨rfl, rfl⟩

end CnLaw.Semantics.ConstructionRepairCosts
