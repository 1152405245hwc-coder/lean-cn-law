import Std
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 建设工程价款优先受偿权：替代给付

JG20 — 法释〔2026〕12号第20条、第23条。

配套法源：
* 《民法典》第807条；
* 法释〔2020〕25号第41条。

解释二版别：2026-03-17；公布：2026-06-29；
施行：2026-06-30。

S1：工程毁损、灭失、被征收与保险金、赔偿金、
补偿金分别列举，不设置法无明文的一一对应限制。

S2：款项与工程的对应关系、实际获得事实及证据未知。

本模块仅核验第20条替代给付路径及第23条时际适用。
不计算债权金额、清偿顺位、分配结果或行权期限长度。
不将超出本条适用范围解释为实体权利当然不存在。
-/

namespace CnLaw.Semantics.PrioritySubstitute

open CnLaw
open CnLaw.LawSource
open CnLaw.Interpretation
open CnLaw.TimePeriod (Ymd)
open CnLaw.Semantics.Shared.ActionVocabulary (Action)

/-! ## 1. 版本化法源 -/

@[legal_source]
def art20Source : SourceText where
  provision := {
    law := .pending "construction_contract_interp2"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（二）"
    edition := "2026-03-17"
    article := .ordinary 20
    paragraph := "1"
  }
  quotation :=
    "建设工程毁损、灭失或者被征收，承包人就获得的保险金、赔偿金或者补偿金主张优先受偿的，人民法院应予支持。"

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

/-! ## 2. 法律解释 -/

def art20Reading : Reading SourceText where
  source := art20Source
  methods := [.literal, .systematic, .purposive]
  conclusion :=
    "建设工程毁损、灭失或者被征收时，依法享有建设工程价款优先受偿权的承包人，可以就对应工程已经获得的保险金、赔偿金或者补偿金主张优先受偿。"
  scopeNote :=
    "依据替代给付的代位性核验第20条的支持条件；不预设三种工程事由与三种款项之间的一一对应关系，不独立裁判全部优先受偿权争议。"
  supporting := [
    {
      source := art807Source
      role := .relatedProvision
      scopeNote :=
        "建设工程价款优先受偿权的基础规范；第20条规定其替代给付路径，不要求受损工程仍可实际折价或者拍卖。"
    },
    {
      source := interp1Art41Source
      role := .companionNorm
      scopeNote :=
        "一般行权期限仍应依法审查；本模块不计算期限长度或起算日。"
    },
    {
      source := art23p1Source
      role := .companionNorm
      scopeNote := "解释二施行日期。"
    },
    {
      source := art23p2Source
      role := .companionNorm
      scopeNote := "新受理一审建设工程施工合同纠纷的适用范围。"
    },
    {
      source := art23p3Source
      role := .companionNorm
      scopeNote := "与此前司法解释不一致时的衔接规则。"
    }
  ]
  assumptions := [
    "分别核验具体受损工程与具体被主张款项，不从款项名称直接推定其对应工程。",
    "采用成立、不成立、尚未查明三值证据表示。",
    "依法享有基础优先受偿权是外部法律事实评价，不要求承包人必须事先取得确认优先权的生效裁判。",
    "本模型按已经实际获得替代给付理解获得，不将仅有未来给付请求权当然视为已经获得。",
    "款项由何主体获得、是否依法形成替代关系及混合款项的识别由外部证据和法律评价确定。"
  ]
  externalFacts := [
    "承包人主体资格及基础建设工程价款优先受偿权",
    "建设工程毁损、灭失或者被征收的事实",
    "被主张款项的真实法律性质",
    "被主张款项与享有优先受偿权的工程之间的对应关系",
    "替代给付是否已经实际获得",
    "承包人是否提出就替代给付优先受偿的主张",
    "案件是否属于新受理的一审建设工程施工合同纠纷及受理日期"
  ]

def temporalReading : Reading SourceText where
  source := art23p2Source
  methods := [.literal, .systematic]
  conclusion :=
    "解释二适用于2026年6月30日及其后人民法院新受理的一审建设工程施工合同纠纷案件。"
  scopeNote :=
    "受理日期缺失或者不是合法公历日期时，不据此推定适用或不适用；不以合同订立、工程毁损或裁判日期替代受理日期。"
  supporting := [
    {
      source := art23p1Source
      role := .companionNorm
      scopeNote := "确定施行日，包含施行当日。"
    },
    {
      source := art23p3Source
      role := .companionNorm
      scopeNote := "保留既往司法解释的衔接边界。"
    }
  ]
  externalFacts := [
    "是否为新受理的一审建设工程施工合同纠纷",
    "人民法院真实受理日期"
  ]

/-! ## 3. 第20条法定非动作枚举 -/

/-- 工程状态，不是法律行为类别。 -/
@[legal_model, legal_non_action]
inductive ProjectEvent where
  | damaged
  | destroyed
  | expropriated
  deriving Repr, DecidableEq

@[legal_model]
def eventList : LegalModel (List ProjectEvent) where
  reading := art20Reading
  expected := [.damaged, .destroyed, .expropriated]

@[legal_model]
def eventMapping :
    LegalModel.EnumerationMapping eventList where
  entries := [
    ("毁损", [.damaged]),
    ("灭失", [.destroyed]),
    ("被征收", [.expropriated])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by
    exact List.Perm.refl _

/-- 被主张的替代给付类别，不是法律行为类别。 -/
@[legal_model, legal_non_action]
inductive ProceedsKind where
  | insurance
  | damages
  | compensation
  deriving Repr, DecidableEq

@[legal_model]
def proceedsList : LegalModel (List ProceedsKind) where
  reading := art20Reading
  expected := [.insurance, .damages, .compensation]

@[legal_model]
def proceedsMapping :
    LegalModel.EnumerationMapping proceedsList where
  entries := [
    ("保险金", [.insurance]),
    ("赔偿金", [.damages]),
    ("补偿金", [.compensation])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by
    exact List.Perm.refl _

/-! ## 4. 实际主张动作及共享动作适配 -/

@[legal_model, legal_action]
inductive ClaimAction where
  | claimPriority
  deriving Repr, DecidableEq

@[legal_model]
def claimActionList : LegalModel (List ClaimAction) where
  reading := art20Reading
  expected := [.claimPriority]

@[legal_model]
def claimActionMapping :
    LegalModel.EnumerationMapping claimActionList where
  entries := [
    ("主张优先受偿", [.claimPriority])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by
    exact List.Perm.refl _

/--
共享 request 仅表达提出主张的抽象行为成分。
不等同于人民法院已经支持该主张。
-/
@[legal_model]
def claimActionAdapter :
    LegalModel (ClaimAction → List Action) where
  reading := art20Reading
  expected := fun
    | .claimPriority => [.request]

/-! ## 5. 个案事实与证据边界 -/

/--
Option Bool：
* some true：已经查明成立；
* some false：已经查明不成立；
* none：尚未查明。

Option (Sum α Unit)：
* some (.inl value)：已经查明为具体明列类别；
* some (.inr ())：已经查明不属于本条明列类别；
* none：尚未查明类别。

inr 不是增加新的法定枚举构造器，而是保留非明列输入。
-/
@[legal_model]
structure CaseFacts where
  newConstructionFirstInstance : Option Bool
  acceptedOn : Option Ymd
  claimantContractor : Option Bool
  underlyingPriority : Option Bool
  claimedAction : Option (Sum ClaimAction Unit)
  projectEvent : Option (Sum ProjectEvent Unit)
  proceedsKind : Option (Sum ProceedsKind Unit)
  correspondsToProject : Option Bool
  proceedsActuallyObtained : Option Bool
  deriving Repr, DecidableEq

/-- 通用三值证据合取，已知反面事实优先。 -/
@[legal_auxiliary "通用三值逻辑，不独立规定具体法律条件"]
def evidenceAnd (a b : Option Bool) : Option Bool :=
  if a = some false ∨ b = some false then
    some false
  else if a = some true ∧ b = some true then
    some true
  else
    none

@[legal_auxiliary "通用三值逻辑的成立规格"]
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

@[legal_auxiliary "通用三值逻辑的左单位元规格"]
theorem evidenceAnd_true_left (b : Option Bool) :
    evidenceAnd (some true) b = b := by
  cases b with
  | none => rfl
  | some b => cases b <;> rfl

@[legal_auxiliary "通用三值逻辑的左反面事实规格"]
theorem evidenceAnd_false_left (b : Option Bool) :
    evidenceAnd (some false) b = some false := by
  simp [evidenceAnd]

@[legal_auxiliary "通用三值逻辑的右反面事实规格"]
theorem evidenceAnd_false_right (a : Option Bool) :
    evidenceAnd a (some false) = some false := by
  simp [evidenceAnd]

/-- 通用明列集合与外部类别证据的连接工具。 -/
@[legal_auxiliary "通用集合成员及未知证据转换，不确定具体法定名单"]
def listedEvidence {α : Type} [DecidableEq α]
    (values : List α) :
    Option (Sum α Unit) → Option Bool
  | none => none
  | some (.inr ()) => some false
  | some (.inl value) =>
      some (decide (value ∈ values))

/-! ## 6. 第23条时际适用 -/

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

/-! ## 7. 类型化法定事实与实际判断 -/

@[legal_model]
def eventEvidence (f : CaseFacts) : Option Bool :=
  listedEvidence eventList.expected f.projectEvent

@[legal_model]
def proceedsEvidence (f : CaseFacts) : Option Bool :=
  listedEvidence proceedsList.expected f.proceedsKind

@[legal_model]
def claimEvidence (f : CaseFacts) : Option Bool :=
  listedEvidence claimActionList.expected f.claimedAction

/--
独立核验工程事由、款项类别、真实对应关系及获得事实。

不存在从 ProjectEvent 到 ProceedsKind 的固定配对函数。
仅仅同时属于两个明列集合，不足以推定款项与工程对应。
-/
@[legal_model]
def meritsEvidence (f : CaseFacts) : Option Bool :=
  evidenceAnd f.claimantContractor
    (evidenceAnd f.underlyingPriority
      (evidenceAnd (claimEvidence f)
        (evidenceAnd (eventEvidence f)
          (evidenceAnd (proceedsEvidence f)
            (evidenceAnd f.correspondsToProject
              f.proceedsActuallyObtained)))))

/--
返回 `(第23条适用范围, 第20条支持条件)`。

* (some true, some true)：本条支持条件成立；
* (some true, some false)：存在已查明不成立的条件；
* (some true, none)：本条相关证据不足；
* (some false, none)：超出解释二时际适用范围；
* (none, none)：时际适用尚未查明。

第二项不是对整个优先受偿权争议的最终裁判。
-/
@[legal_model]
def assess (f : CaseFacts) :
    Option Bool × Option Bool :=
  let scope := temporalModel.expected f
  (scope,
    if scope = some true then
      meritsEvidence f
    else
      none)

@[legal_model]
def substituteModel :
    LegalModel (CaseFacts → Option Bool × Option Bool) where
  reading := art20Reading
  expected := assess

/-! ## 8. 全称证明：时际适用 -/

theorem art23_valid_acceptance
    (d : Ymd) (h : d.valid = true) :
    acceptanceDateEvidence (some d) =
      some (decide (20260630 ≤ d.toDay)) := by
  simp [acceptanceDateEvidence, h]

theorem art23_invalid_acceptance
    (d : Ymd) (h : d.valid = false) :
    acceptanceDateEvidence (some d) = none := by
  simp [acceptanceDateEvidence, h]

theorem art23_missing_acceptance :
    acceptanceDateEvidence none = none := by
  rfl

theorem art23_temporal_support_iff
    (f : CaseFacts) :
    temporalModel.expected f = some true ↔
      f.newConstructionFirstInstance = some true ∧
      acceptanceDateEvidence f.acceptedOn = some true := by
  simp [temporalModel, temporalScope, evidenceAnd_true_iff]

theorem art23_not_new_first_instance
    (f : CaseFacts)
    (h : f.newConstructionFirstInstance = some false) :
    temporalModel.expected f = some false := by
  simp [temporalModel, temporalScope, h,
    evidenceAnd_false_left]

theorem outside_scope_no_merits
    (f : CaseFacts)
    (h : temporalModel.expected f = some false) :
    substituteModel.expected f = (some false, none) := by
  simp [substituteModel, assess, h]

theorem unknown_scope_no_merits
    (f : CaseFacts)
    (h : temporalModel.expected f = none) :
    substituteModel.expected f = (none, none) := by
  simp [substituteModel, assess, h]

/-! ## 9. 全称证明：枚举及真实事实连接 -/

theorem every_listed_event_recognized
    (e : ProjectEvent) :
    listedEvidence eventList.expected
      (some (.inl e)) = some true := by
  cases e <;> rfl

theorem every_listed_proceeds_recognized
    (p : ProceedsKind) :
    listedEvidence proceedsList.expected
      (some (.inl p)) = some true := by
  cases p <;> rfl

theorem priority_claim_recognized :
    listedEvidence claimActionList.expected
      (some (.inl .claimPriority)) = some true := by
  rfl

theorem priority_claim_action_adapter :
    claimActionAdapter.expected .claimPriority =
      [.request] := by
  rfl

theorem event_missing_unknown
    (f : CaseFacts) :
    eventEvidence { f with projectEvent := none } =
      none := by
  rfl

theorem event_outside_list_refuted
    (f : CaseFacts) :
    eventEvidence {
      f with projectEvent := some (.inr ())
    } = some false := by
  rfl

theorem proceeds_missing_unknown
    (f : CaseFacts) :
    proceedsEvidence { f with proceedsKind := none } =
      none := by
  rfl

theorem proceeds_outside_list_refuted
    (f : CaseFacts) :
    proceedsEvidence {
      f with proceedsKind := some (.inr ())
    } = some false := by
  rfl

/-! ## 10. 全称证明：第20条支持条件 -/

theorem art20_support_iff
    (f : CaseFacts) :
    (substituteModel.expected f).2 = some true ↔
      temporalModel.expected f = some true ∧
      f.claimantContractor = some true ∧
      f.underlyingPriority = some true ∧
      claimEvidence f = some true ∧
      eventEvidence f = some true ∧
      proceedsEvidence f = some true ∧
      f.correspondsToProject = some true ∧
      f.proceedsActuallyObtained = some true := by
  by_cases h : temporalModel.expected f = some true
  · simp [substituteModel, assess, h, meritsEvidence,
      evidenceAnd_true_iff]
  · simp [substituteModel, assess, h]

/--
当其余条件成立时，实际模型仍须核验对应关系及获得事实。
适用于任意案件，不是单一数值算例。
-/
theorem correspondence_and_receipt_control_result
    (f : CaseFacts)
    (hs : temporalModel.expected f = some true)
    (hc : f.claimantContractor = some true)
    (hp : f.underlyingPriority = some true)
    (ha : claimEvidence f = some true)
    (he : eventEvidence f = some true)
    (hk : proceedsEvidence f = some true) :
    substituteModel.expected f =
      (some true,
        evidenceAnd f.correspondsToProject
          f.proceedsActuallyObtained) := by
  simp [substituteModel, assess, hs, meritsEvidence,
    hc, hp, ha, he, hk, evidenceAnd_true_left]

/-- 不对应是已知反面事实，不因另一条件缺证而消失。 -/
theorem noncorresponding_proceeds_not_supported
    (f : CaseFacts)
    (hs : temporalModel.expected f = some true)
    (h : f.correspondsToProject = some false) :
    substituteModel.expected f =
      (some true, some false) := by
  simp [substituteModel, assess, hs, meritsEvidence,
    h, evidenceAnd_false_left, evidenceAnd_false_right]

theorem proceeds_not_obtained_not_supported
    (f : CaseFacts)
    (hs : temporalModel.expected f = some true)
    (h : f.proceedsActuallyObtained = some false) :
    substituteModel.expected f =
      (some true, some false) := by
  simp [substituteModel, assess, hs, meritsEvidence,
    h, evidenceAnd_false_right]

theorem supported_requires_correspondence
    (f : CaseFacts)
    (h : (substituteModel.expected f).2 = some true) :
    f.correspondsToProject = some true :=
  ((art20_support_iff f).mp h).2.2.2.2.2.2.1

theorem supported_requires_actual_receipt
    (f : CaseFacts)
    (h : (substituteModel.expected f).2 = some true) :
    f.proceedsActuallyObtained = some true :=
  ((art20_support_iff f).mp h).2.2.2.2.2.2.2

theorem unknown_correspondence_cannot_establish_support
    (f : CaseFacts)
    (h : f.correspondsToProject = none) :
    (substituteModel.expected f).2 ≠ some true := by
  intro hs
  have hc := supported_requires_correspondence f hs
  rw [h] at hc
  contradiction

theorem unknown_receipt_cannot_establish_support
    (f : CaseFacts)
    (h : f.proceedsActuallyObtained = none) :
    (substituteModel.expected f).2 ≠ some true := by
  intro hs
  have hr := supported_requires_actual_receipt f hs
  rw [h] at hr
  contradiction

theorem bound_model_is_actual_assessment
    (f : CaseFacts) :
    substituteModel.expected f = assess f := by
  rfl

/-! ## 11. JG20-S1：非空事由与替代给付组合

以下为合成事实，不冒充真实案例。
九种组合在其他事实确实成立时均进入支持分支；
不意味着现实中九种组合必然发生或者当然对应。
-/

theorem art20_all_nine_pairs
    (e : ProjectEvent) (p : ProceedsKind) :
    substituteModel.expected {
      newConstructionFirstInstance := some true
      acceptedOn := some ⟨2026, 6, 30⟩
      claimantContractor := some true
      underlyingPriority := some true
      claimedAction := some (.inl .claimPriority)
      projectEvent := some (.inl e)
      proceedsKind := some (.inl p)
      correspondsToProject := some true
      proceedsActuallyObtained := some true
    } = (some true, some true) := by
  cases e <;> cases p <;> rfl

/-! ## 12. JG20-S2：单变量证据对照 -/

example :
    let f : CaseFacts := {
      newConstructionFirstInstance := some true
      acceptedOn := some ⟨2026, 6, 30⟩
      claimantContractor := some true
      underlyingPriority := some true
      claimedAction := some (.inl .claimPriority)
      projectEvent := some (.inl .damaged)
      proceedsKind := some (.inl .insurance)
      correspondsToProject := some true
      proceedsActuallyObtained := some true
    }
    substituteModel.expected f =
      (some true, some true) ∧
    substituteModel.expected {
      f with correspondsToProject := some false
    } = (some true, some false) ∧
    substituteModel.expected {
      f with correspondsToProject := none
    } = (some true, none) ∧
    substituteModel.expected {
      f with proceedsActuallyObtained := some false
    } = (some true, some false) ∧
    substituteModel.expected {
      f with proceedsActuallyObtained := none
    } = (some true, none) ∧
    substituteModel.expected {
      f with
      correspondsToProject := some false
      proceedsActuallyObtained := none
    } = (some true, some false) ∧
    substituteModel.expected {
      f with
      correspondsToProject := none
      proceedsActuallyObtained := some false
    } = (some true, some false) ∧
    substituteModel.expected {
      f with
      correspondsToProject := none
      proceedsActuallyObtained := none
    } = (some true, none) := by
  dsimp only
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 13. 施行日及非法日期反例 -/

example :
    let f : CaseFacts := {
      newConstructionFirstInstance := some true
      acceptedOn := some ⟨2026, 6, 30⟩
      claimantContractor := some true
      underlyingPriority := some true
      claimedAction := some (.inl .claimPriority)
      projectEvent := some (.inl .expropriated)
      proceedsKind := some (.inl .compensation)
      correspondsToProject := some true
      proceedsActuallyObtained := some true
    }
    substituteModel.expected {
      f with acceptedOn := some ⟨2026, 6, 29⟩
    } = (some false, none) ∧
    substituteModel.expected f =
      (some true, some true) ∧
    substituteModel.expected {
      f with acceptedOn := some ⟨2026, 7, 1⟩
    } = (some true, some true) ∧
    substituteModel.expected {
      f with acceptedOn := none
    } = (none, none) ∧
    substituteModel.expected {
      f with acceptedOn := some ⟨2026, 6, 31⟩
    } = (none, none) ∧
    substituteModel.expected {
      f with acceptedOn := some ⟨2026, 2, 29⟩
    } = (none, none) ∧
    substituteModel.expected {
      f with newConstructionFirstInstance := some false
    } = (some false, none) ∧
    substituteModel.expected {
      f with newConstructionFirstInstance := none
    } = (none, none) := by
  dsimp only
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 14. 主体、基础权利及非明列类别反例 -/

example :
    let f : CaseFacts := {
      newConstructionFirstInstance := some true
      acceptedOn := some ⟨2026, 6, 30⟩
      claimantContractor := some true
      underlyingPriority := some true
      claimedAction := some (.inl .claimPriority)
      projectEvent := some (.inl .destroyed)
      proceedsKind := some (.inl .damages)
      correspondsToProject := some true
      proceedsActuallyObtained := some true
    }
    substituteModel.expected f =
      (some true, some true) ∧
    substituteModel.expected {
      f with claimantContractor := some false
    } = (some true, some false) ∧
    substituteModel.expected {
      f with claimantContractor := none
    } = (some true, none) ∧
    substituteModel.expected {
      f with underlyingPriority := some false
    } = (some true, some false) ∧
    substituteModel.expected {
      f with underlyingPriority := none
    } = (some true, none) ∧
    substituteModel.expected {
      f with projectEvent := some (.inr ())
    } = (some true, some false) ∧
    substituteModel.expected {
      f with projectEvent := none
    } = (some true, none) ∧
    substituteModel.expected {
      f with proceedsKind := some (.inr ())
    } = (some true, some false) ∧
    substituteModel.expected {
      f with proceedsKind := none
    } = (some true, none) ∧
    substituteModel.expected {
      f with claimedAction := some (.inr ())
    } = (some true, some false) ∧
    substituteModel.expected {
      f with claimedAction := none
    } = (some true, none) := by
  dsimp only
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl⟩

/-! ## 15. 原文枚举值的内核锚定 -/

example :
    eventMapping.entries = [
      ("毁损", [.damaged]),
      ("灭失", [.destroyed]),
      ("被征收", [.expropriated])
    ] := by
  rfl

example :
    proceedsMapping.entries = [
      ("保险金", [.insurance]),
      ("赔偿金", [.damages]),
      ("补偿金", [.compensation])
    ] := by
  rfl

example :
    claimActionMapping.entries = [
      ("主张优先受偿", [.claimPriority])
    ] := by
  rfl

example :
    eventList.expected =
      [.damaged, .destroyed, .expropriated] ∧
    proceedsList.expected =
      [.insurance, .damages, .compensation] ∧
    claimActionList.expected =
      [.claimPriority] := by
  exact ⟨rfl, rfl, rfl⟩

end CnLaw.Semantics.PrioritySubstitute
