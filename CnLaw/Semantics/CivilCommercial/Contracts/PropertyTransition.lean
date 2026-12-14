import Std
import CnLaw.Kernel.LegalModel.Attributes

namespace CnLaw.Semantics.PropertyTransition

open CnLaw.LawSource CnLaw.Interpretation

/-- Civil Code, national edition key 2020-05-28 (adoption); effective 2021-01-01. -/
@[legal_source] def art950Source : SourceText :=
  { provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 950, "1"⟩
    quotation := "物业服务合同终止后，在业主或者业主大会选聘的新物业服务人或者决定自行管理的业主接管之前，原物业服务人应当继续处理物业服务事项，并可以请求业主支付该期间的物业费。" }

@[legal_source] def art948ContinuationSource : SourceText :=
  { provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 948, "1"⟩
    quotation := "物业服务期限届满后，业主没有依法作出续聘或者另聘物业服务人的决定，物业服务人继续提供物业服务的，原物业服务合同继续有效，但是服务期限为不定期。" }

@[legal_source] def art949HandoverSource : SourceText :=
  { provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 949, "1"⟩
    quotation := "物业服务合同终止的，原物业服务人应当在约定期限或者合理期限内退出物业服务区域，将物业服务用房、相关设施、物业服务所必需的相关资料等交还给业主委员会、决定自行管理的业主或者其指定的人，配合新物业服务人做好交接工作，并如实告知物业的使用和管理状况。" }

@[legal_source] def art949BarSource : SourceText :=
  { provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 949, "2"⟩
    quotation := "原物业服务人违反前款规定的，不得请求业主支付物业服务合同终止后的物业费；造成业主损失的，应当赔偿损失。" }

/-- Corpus key property_service_interp; no national registry ID is asserted.
2020-12-23 revision under Fa Shi [2020] No. 17, effective 2021-01-01. -/
@[legal_source] def feeDefenseSource : SourceText :=
  { provision := ⟨.pending "property_service_interp" "最高人民法院关于审理物业服务纠纷案件适用法律若干问题的解释",
      "2020-12-23", .ordinary 2, "1"⟩
    quotation := "物业服务人违反物业服务合同约定或者法律、法规、部门规章规定，擅自扩大收费范围、提高收费标准或者重复收费，业主以违规收费为由提出抗辩的，人民法院应予支持。" }

@[legal_source] def prepaidRefundSource : SourceText :=
  { provision := ⟨.pending "property_service_interp" "最高人民法院关于审理物业服务纠纷案件适用法律若干问题的解释",
      "2020-12-23", .ordinary 3, "1"⟩
    quotation := "物业服务合同的权利义务终止后，业主请求物业服务人退还已经预收，但尚未提供物业服务期间的物业费的，人民法院应予支持。" }

/-- Actual qualifying takeover, not a selection or contract-signing event. -/
@[legal_model, legal_non_action] inductive Takeover where
  | pending
  | newProvider (time : Nat)
  | selfManaged (time : Nat)
  deriving Repr, DecidableEq

-- A factual state of no takeover is not a third statutory successor.
attribute [legal_auxiliary "Non-enumerated absence of actual takeover; not a successor or a legal action. Its temporal effect remains in the bound rules."] Takeover.pending

/-- The statutory slice contains the two successor roles. Zero is only a
representative time payload for constructor coverage, not a takeover finding. -/
@[legal_model] def takeoverModel : LegalModel (List Takeover) :=
  { reading :=
      { source := art950Source
        methods := [.literal]
        conclusion := "接管主体为业主或者业主大会选聘的新物业服务人、决定自行管理的业主。"
        scopeNote := "这是接管主体及状态的分类，不是法定行为类别；尚未接管不是第三类主体。"
        assumptions := ["时间载荷0仅用于明列构造子的代表值，不是法定时点。"]
        externalFacts := ["适格接管主体、实际接管事实及其有效时点；选聘或签约不等同于接管。"] }
    expected := [.newProvider 0, .selfManaged 0] }

@[legal_model] def takeoverMapping : LegalModel.EnumerationMapping takeoverModel :=
  { entries := [("业主或者业主大会选聘的新物业服务人", [.newProvider 0]),
                ("决定自行管理的业主", [.selfManaged 0])]
    termsPresent := by decide +kernel
    distinctTerms := by decide +kernel
    distinctValues := by decide
    complete := by exact List.Perm.refl _ }

/-- Times are ordered effective instants; amounts are externally assessed fen. -/
@[legal_model] structure TransitionCase where
  termination : Option Nat
  takeover : Takeover
  actualService : Bool
  breach949 : Bool
  assessedFeeFen : Option Nat
  deriving Repr

@[legal_model] def afterTermination (c : TransitionCase) (t : Nat) : Bool :=
  match c.termination with
  | none => false
  | some e => decide (e ≤ t)

@[legal_model] def beforeTakeover (k : Takeover) (t : Nat) : Bool :=
  match k with
  | .pending => true
  | .newProvider e => decide (t < e)
  | .selfManaged e => decide (t < e)

@[legal_model] def endsByTakeover (k : Takeover) (stop : Nat) : Bool :=
  match k with
  | .pending => true
  | .newProvider e => decide (stop ≤ e)
  | .selfManaged e => decide (stop ≤ e)

/-- Art. 950 duty at an instant; neither service nor breach is a time gate. -/
@[legal_model] def dutyAt (c : TransitionCase) (t : Nat) : Bool :=
  afterTermination c t && beforeTakeover c.takeover t

/-- Entire nonempty half-open claim slice [start, stop). -/
@[legal_model] def periodWithin (c : TransitionCase) (start stop : Nat) : Bool :=
  decide (start < stop) &&
    (afterTermination c start && endsByTakeover c.takeover stop)

/-- Article 949 bar is supplied as a legal finding, not inferred from delay. -/
@[legal_model] def feeEligible (c : TransitionCase) (start stop : Nat) : Bool :=
  periodWithin c start stop && (c.actualService && !c.breach949)

/-- Forward an assessed amount for this slice, never calculate a rate. -/
@[legal_model] def claimAmountFen (c : TransitionCase) (start stop : Nat) : Option Nat :=
  if feeEligible c start stop then c.assessedFeeFen else none

/-- The timing convention is an interpretation, not a statutory daily rate. -/
def transitionReading : Reading SourceText :=
  { source := art950Source
    methods := [.literal, .systematic]
    conclusion := "有效终止后至适格主体实际接管前继续处理物业服务事项；收费期间必须是其中的非空区间。"
    scopeNote := "以有效状态时点表示过渡义务，不推定整日计费、解聘合法性或第948条合同已终止。"
    supporting :=
      [{ source := art948ContinuationSource, role := .relatedProvision
         scopeNote := "原合同继续有效的情形不是终止后的过渡服务。" }]
    assumptions := ["有效终止时点包含在内，接管时点排除；请求区间为非空半开区间。",
      "跨界请求须拆分，不否认合法子期间；分阶段接管仍需按事项认定。"]
    externalFacts := ["合同是否有效终止及终止时点。",
      "适格主体是否实际接管及其时点；未知事实不得当成尚未接管。"] }

@[legal_model] def dutyModel : LegalModel (TransitionCase → Nat → Bool) :=
  { reading := transitionReading, expected := dutyAt }

@[legal_model] def windowModel : LegalModel (TransitionCase → Nat → Nat → Bool) :=
  { reading := transitionReading, expected := periodWithin }

/-- Article 949 bars the claim, not the Article 950 temporal duty. -/
def feeReading : Reading SourceText :=
  { source := art950Source
    methods := [.literal, .systematic]
    conclusion := "过渡物业费须对应实际可计费服务且无适用于该请求的第949条阻却；合格时仅传递外部核定金额。"
    scopeNote := "只核验第950条请求资格及金额传递，不裁判移交违约、一般违规收费抗辩、预收退费或损害赔偿。"
    supporting :=
      [{ source := art949HandoverSource, role := .companionNorm
         scopeNote := "退出移交、配合交接和如实告知义务；违反与否须外部认定。" },
       { source := art949BarSource, role := .companionNorm
         scopeNote := "违反前款规定的终止后物业费请求阻却，与继续服务义务分开。" },
       { source := feeDefenseSource, role := .authoritativeInterpretation
         scopeNote := "违规收费可另行抗辩；本资格模型不替代第2条独立判断。" },
       { source := prepaidRefundSource, role := .authoritativeInterpretation
         scopeNote := "未提供服务期间的预收费用返还；仅辅助区分实际履行，不建模退费。" }]
    assumptions := ["同一非空请求区间对应实际服务及外部核定的非负整数分。",
      "保留整体阻却与分期间阻却的解释分歧；不从迟延或仍占场自动推出违约。",
      "部分服务及瑕疵履行不机械等同完全未履行，金额另行核定。"]
    externalFacts := ["是否提供对应期间可计费的实际服务。",
      "第949条违约是否成立、阻却是否适用于该请求，包括拒绝移交、业主原因及合理期限的认定。",
      "该期间核定金额；金额缺失不同于核定为零。"] }

@[legal_model] def feeModel : LegalModel (TransitionCase → Nat → Nat → Bool) :=
  { reading := feeReading, expected := feeEligible }

@[legal_model] def amountModel : LegalModel (TransitionCase → Nat → Nat → Option Nat) :=
  { reading := feeReading, expected := claimAmountFen }

theorem art950_duty_iff (c : TransitionCase) (t : Nat) :
    dutyAt c t = true ↔
      (∃ e, c.termination = some e ∧ e ≤ t) ∧
      (match c.takeover with
       | .pending => True
       | .newProvider e => t < e
       | .selfManaged e => t < e) := by
  cases ht : c.termination <;> cases hk : c.takeover <;>
    simp [dutyAt, afterTermination, beforeTakeover, ht, hk]

theorem art950_window_iff (c : TransitionCase) (start stop : Nat) :
    periodWithin c start stop = true ↔
      start < stop ∧ (∃ e, c.termination = some e ∧ e ≤ start) ∧
      (match c.takeover with
       | .pending => True
       | .newProvider e => stop ≤ e
       | .selfManaged e => stop ≤ e) := by
  cases ht : c.termination <;> cases hk : c.takeover <;>
    simp [periodWithin, afterTermination, endsByTakeover, ht, hk]

theorem art950_fee_iff (c : TransitionCase) (start stop : Nat) :
    feeEligible c start stop = true ↔
      periodWithin c start stop = true ∧
      c.actualService = true ∧ c.breach949 = false := by
  cases h : c.breach949 <;> simp [feeEligible, h]

theorem art950_no_termination (c : TransitionCase) (t a b : Nat)
    (h : c.termination = none) :
    dutyAt c t = false ∧ feeEligible c a b = false := by
  simp [dutyAt, feeEligible, periodWithin, afterTermination, h]

theorem art950_takeover_boundary (c : TransitionCase) (k : Nat) :
    dutyAt { c with takeover := .newProvider k } k = false ∧
    dutyAt { c with takeover := .selfManaged k } k = false := by
  simp [dutyAt, beforeTakeover]

theorem art950_takeover_kinds_equivalent (c : TransitionCase) (k t a b : Nat) :
    dutyAt { c with takeover := .newProvider k } t =
      dutyAt { c with takeover := .selfManaged k } t ∧
    feeEligible { c with takeover := .newProvider k } a b =
      feeEligible { c with takeover := .selfManaged k } a b := by
  constructor <;> rfl

theorem art950_invalid_slice (c : TransitionCase) (a b : Nat)
    (h : ¬ a < b) : feeEligible c a b = false := by
  simp [feeEligible, periodWithin, h]

theorem art950_breach_blocks_fee (c : TransitionCase) (a b : Nat)
    (h : c.breach949 = true) :
    feeEligible c a b = false ∧ claimAmountFen c a b = none := by
  simp [claimAmountFen, feeEligible, h]

theorem art950_no_service_blocks_fee (c : TransitionCase) (a b : Nat)
    (h : c.actualService = false) :
    feeEligible c a b = false ∧ claimAmountFen c a b = none := by
  simp [claimAmountFen, feeEligible, h]

theorem art950_duty_independent (c : TransitionCase) (t : Nat) (s v : Bool) :
    dutyAt { c with actualService := s, breach949 := v } t = dutyAt c t := by
  rfl

theorem art950_amount_preserved (c : TransitionCase) (a b : Nat)
    (h : feeEligible c a b = true) :
    claimAmountFen c a b = c.assessedFeeFen := by
  simp [claimAmountFen, h]

theorem art950_ineligible_amount (c : TransitionCase) (a b : Nat)
    (h : feeEligible c a b = false) : claimAmountFen c a b = none := by
  simp [claimAmountFen, h]

@[legal_auxiliary "Synthetic regression fixture only; it supplies case data, not a normative rule."]
private def sample : TransitionCase :=
  { termination := some 10, takeover := .newProvider 20,
    actualService := true, breach949 := false,
    assessedFeeFen := some 12345 }

theorem art950_temporal_examples :
    dutyAt sample 9 = false ∧ dutyAt sample 10 = true ∧
    dutyAt sample 19 = true ∧ dutyAt sample 20 = false ∧
    dutyAt sample 21 = false ∧
    feeEligible sample 10 20 = true ∧
    feeEligible sample 9 11 = false ∧
    feeEligible sample 19 21 = false ∧
    feeEligible sample 20 21 = false ∧
    feeEligible { sample with takeover := .selfManaged 20 } 10 20 = true ∧
    dutyAt { sample with takeover := .pending } 21 = true := by
  decide

theorem art950_single_change_examples :
    claimAmountFen sample 10 20 = some 12345 ∧
    dutyAt { sample with breach949 := true } 15 = true ∧
    claimAmountFen { sample with breach949 := true } 10 20 = none ∧
    dutyAt { sample with actualService := false } 15 = true ∧
    claimAmountFen { sample with actualService := false } 10 20 = none := by
  decide

theorem art950_abnormal_examples :
    feeEligible sample 15 15 = false ∧
    feeEligible sample 16 15 = false ∧
    feeEligible { sample with takeover := .newProvider 10 } 10 11 = false ∧
    feeEligible { sample with takeover := .newProvider 9 } 10 11 = false ∧
    feeEligible { sample with termination := none } 10 20 = false := by
  decide

theorem art950_amount_examples :
    feeEligible { sample with assessedFeeFen := none } 10 20 = true ∧
    claimAmountFen { sample with assessedFeeFen := none } 10 20 = none ∧
    claimAmountFen { sample with assessedFeeFen := some 0 } 10 20 = some 0 := by
  decide

/-- Before actual takeover, a found refusal to hand over blocks fees even
when services continue. Only the bar changes between the paired cases. -/
theorem art950_pending_handover_examples :
    dutyAt { sample with takeover := .pending } 21 = true ∧
    claimAmountFen { sample with takeover := .pending } 20 21 = some 12345 ∧
    dutyAt { sample with takeover := .pending, breach949 := true } 21 = true ∧
    feeEligible { sample with takeover := .pending, breach949 := true } 20 21 = false ∧
    claimAmountFen { sample with takeover := .pending, breach949 := true } 20 21 = none := by
  decide

end CnLaw.Semantics.PropertyTransition
