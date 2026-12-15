import Std
import CnLaw.Kernel.LegalModel.Attributes

/-!
# 物业服务合同终止后的过渡服务与物业费（民法典第950条）

**法源与版别**：《中华人民共和国民法典》，全国库版别键 2020-05-28（通过日），
2021-01-01 施行。《最高人民法院关于审理物业服务纠纷案件适用法律若干问题的解释》
（2020-12-23 法释〔2020〕17号修正，2021-01-01 施行）第2、3条只作支持依据；
该解释尚无全国库登记编号，以语料键 `property_service_interp` 待登记。

**已建模条款**：第950条——终止后、适格主体实际接管前继续处理物业服务事项的义务，
以及该期间物业费请求的资格与金额传递。第948、949条仅用于划清边界，不另行建模。

**阅读导航**：
1. 接管主体：第950条明列的两类接管主体；
2. 过渡义务与请求期间：有效终止至实际接管之间的时间界限；
3. 过渡物业费：请求资格、第949条阻却与外部核定金额；
4. 性质定理与回归。

**计量口径**：时点用自然数表示有序的有效时刻，不代表整日；请求期间为非空半开区间
`[start, stop)`，终止时点包含在内、接管时点排除；金额为外部核定的整数分，模型只传递，
不计算费率。

**模型边界**：不认定合同是否有效终止、解聘是否合法、是否构成第949条违约或损害赔偿；
未知的接管事实不得当作“尚未接管”。
-/

namespace CnLaw.Semantics.PropertyTransition

open CnLaw.LawSource CnLaw.Interpretation

/-! ## 一、接管主体（第950条） -/

/-- 民法典第950条（全国库版别键 2020-05-28，2021-01-01 施行）：过渡义务及期间物业费的主条。 -/
@[legal_source] def art950Source : SourceText :=
  { provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 950, "1"⟩
    quotation := "物业服务合同终止后，在业主或者业主大会选聘的新物业服务人或者决定自行管理的业主接管之前，原物业服务人应当继续处理物业服务事项，并可以请求业主支付该期间的物业费。" }

/-- 实际发生的适格接管状态。选聘新物业服务人或签订新合同本身不等于接管；
时间载荷是接管生效的时刻。 -/
@[legal_model, legal_non_action] inductive Takeover where
  | pending
  | newProvider (time : Nat)
  | selfManaged (time : Nat)
  deriving Repr, DecidableEq

-- 尚未实际接管只是事实状态，不是第950条之外的第三类接管主体。
attribute [legal_auxiliary "Non-enumerated absence of actual takeover; not a successor or a legal action. Its temporal effect remains in the bound rules."] Takeover.pending

/-- 第950条明列的两类接管主体。时间载荷0只是覆盖构造子的代表值，
不表示认定了接管时点。 -/
@[legal_model] def takeoverModel : LegalModel (List Takeover) :=
  { reading :=
      { source := art950Source
        methods := [.literal]
        conclusion := "接管主体为业主或者业主大会选聘的新物业服务人、决定自行管理的业主。"
        scopeNote := "这是接管主体及状态的分类，不是法定行为类别；尚未接管不是第三类主体。"
        assumptions := ["时间载荷0仅用于明列构造子的代表值，不是法定时点。"]
        externalFacts := ["适格接管主体、实际接管事实及其有效时点；选聘或签约不等同于接管。"] }
    expected := [.newProvider 0, .selfManaged 0] }

/-- 原文两个接管主体词项逐一对应模型构造子。 -/
@[legal_model] def takeoverMapping : LegalModel.EnumerationMapping takeoverModel :=
  { entries := [("业主或者业主大会选聘的新物业服务人", [.newProvider 0]),
                ("决定自行管理的业主", [.selfManaged 0])]
    termsPresent := by decide +kernel
    distinctTerms := by decide +kernel
    distinctValues := by decide
    complete := by exact List.Perm.refl _ }

/-! ## 二、过渡义务与请求期间（第950条） -/

/-- 过渡案件事实。时点为有序的有效时刻；`actualService` 指该期间是否实际提供可计费服务；
`breach949` 是外部认定的第949条阻却结论，不从迟延推定；`assessedFeeFen` 为外部核定的
整数分，`none` 表示尚未核定，区别于核定为零。 -/
@[legal_model] structure TransitionCase where
  termination : Option Nat
  takeover : Takeover
  actualService : Bool
  breach949 : Bool
  assessedFeeFen : Option Nat
  deriving Repr

/-- 时点 `t` 是否已在有效终止之后（含终止时点）；未终止时恒为假。 -/
@[legal_model] def afterTermination (c : TransitionCase) (t : Nat) : Bool :=
  match c.termination with
  | none => false
  | some e => decide (e ≤ t)

/-- 时点 `t` 是否仍在实际接管之前（不含接管时点）；尚未接管时恒为真。 -/
@[legal_model] def beforeTakeover (k : Takeover) (t : Nat) : Bool :=
  match k with
  | .pending => true
  | .newProvider e => decide (t < e)
  | .selfManaged e => decide (t < e)

/-- 请求期间终点 `stop` 是否不晚于实际接管时点。 -/
@[legal_model] def endsByTakeover (k : Takeover) (stop : Nat) : Bool :=
  match k with
  | .pending => true
  | .newProvider e => decide (stop ≤ e)
  | .selfManaged e => decide (stop ≤ e)

/-- 第950条在时点 `t` 的继续处理义务；实际服务和第949条违约都不是这一时间门槛的条件。 -/
@[legal_model] def dutyAt (c : TransitionCase) (t : Nat) : Bool :=
  afterTermination c t && beforeTakeover c.takeover t

/-- 整个非空半开请求期间 `[start, stop)` 都落在过渡期内。 -/
@[legal_model] def periodWithin (c : TransitionCase) (start stop : Nat) : Bool :=
  decide (start < stop) &&
    (afterTermination c start && endsByTakeover c.takeover stop)

/-- 民法典第948条第1款：期满后继续服务、原合同继续有效的情形，用来区分不属于终止后过渡服务。 -/
@[legal_source] def art948ContinuationSource : SourceText :=
  { provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 948, "1"⟩
    quotation := "物业服务期限届满后，业主没有依法作出续聘或者另聘物业服务人的决定，物业服务人继续提供物业服务的，原物业服务合同继续有效，但是服务期限为不定期。" }

/-- 时间界限采用“终止含、接管不含”的解释约定，不是法定的按日计费规则。 -/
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

/-! ## 三、过渡物业费（第950条，第949条及解释第2、3条为支持依据） -/

/-- 第949条阻却作为外部法律认定输入，不从迟延或仍占场推定。 -/
@[legal_model] def feeEligible (c : TransitionCase) (start stop : Nat) : Bool :=
  periodWithin c start stop && (c.actualService && !c.breach949)

/-- 合格时原样传递该期间的外部核定金额（分），从不计算费率；不合格时为 `none`。 -/
@[legal_model] def claimAmountFen (c : TransitionCase) (start stop : Nat) : Option Nat :=
  if feeEligible c start stop then c.assessedFeeFen else none

/-- 民法典第949条第1款：退出、移交、配合交接与如实告知义务。 -/
@[legal_source] def art949HandoverSource : SourceText :=
  { provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 949, "1"⟩
    quotation := "物业服务合同终止的，原物业服务人应当在约定期限或者合理期限内退出物业服务区域，将物业服务用房、相关设施、物业服务所必需的相关资料等交还给业主委员会、决定自行管理的业主或者其指定的人，配合新物业服务人做好交接工作，并如实告知物业的使用和管理状况。" }

/-- 民法典第949条第2款：违反前款时终止后物业费请求的阻却。 -/
@[legal_source] def art949BarSource : SourceText :=
  { provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 949, "2"⟩
    quotation := "原物业服务人违反前款规定的，不得请求业主支付物业服务合同终止后的物业费；造成业主损失的，应当赔偿损失。" }

/-- 物业服务纠纷解释第2条（语料键 property_service_interp，未声称全国库编号；
2020-12-23 法释〔2020〕17号修正，2021-01-01 施行）：违规收费抗辩。 -/
@[legal_source] def feeDefenseSource : SourceText :=
  { provision := ⟨.pending "property_service_interp" "最高人民法院关于审理物业服务纠纷案件适用法律若干问题的解释",
      "2020-12-23", .ordinary 2, "1"⟩
    quotation := "物业服务人违反物业服务合同约定或者法律、法规、部门规章规定，擅自扩大收费范围、提高收费标准或者重复收费，业主以违规收费为由提出抗辩的，人民法院应予支持。" }

/-- 物业服务纠纷解释第3条：终止后未提供服务期间预收物业费的返还。 -/
@[legal_source] def prepaidRefundSource : SourceText :=
  { provision := ⟨.pending "property_service_interp" "最高人民法院关于审理物业服务纠纷案件适用法律若干问题的解释",
      "2020-12-23", .ordinary 3, "1"⟩
    quotation := "物业服务合同的权利义务终止后，业主请求物业服务人退还已经预收，但尚未提供物业服务期间的物业费的，人民法院应予支持。" }

/-- 第949条阻却的是物业费请求，不阻却第950条的继续处理义务；
解释第2、3条只用于划清相邻请求，不在本模型中裁判。 -/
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

/-! ## 四、性质定理与回归 -/

/-- 义务的完整展开：已有效终止且时点不早于终止，并且尚未到达实际接管时点。 -/
theorem art950_duty_iff (c : TransitionCase) (t : Nat) :
    dutyAt c t = true ↔
      (∃ e, c.termination = some e ∧ e ≤ t) ∧
      (match c.takeover with
       | .pending => True
       | .newProvider e => t < e
       | .selfManaged e => t < e) := by
  cases ht : c.termination <;> cases hk : c.takeover <;>
    simp [dutyAt, afterTermination, beforeTakeover, ht, hk]

/-- 请求期间的完整展开：非空、起点不早于终止、终点不晚于接管。 -/
theorem art950_window_iff (c : TransitionCase) (start stop : Nat) :
    periodWithin c start stop = true ↔
      start < stop ∧ (∃ e, c.termination = some e ∧ e ≤ start) ∧
      (match c.takeover with
       | .pending => True
       | .newProvider e => stop ≤ e
       | .selfManaged e => stop ≤ e) := by
  cases ht : c.termination <;> cases hk : c.takeover <;>
    simp [periodWithin, afterTermination, endsByTakeover, ht, hk]

/-- 收费资格恰为：期间合格、实际服务、且无第949条阻却。 -/
theorem art950_fee_iff (c : TransitionCase) (start stop : Nat) :
    feeEligible c start stop = true ↔
      periodWithin c start stop = true ∧
      c.actualService = true ∧ c.breach949 = false := by
  cases h : c.breach949 <;> simp [feeEligible, h]

/-- 未终止时既无过渡义务，也无过渡物业费请求。 -/
theorem art950_no_termination (c : TransitionCase) (t a b : Nat)
    (h : c.termination = none) :
    dutyAt c t = false ∧ feeEligible c a b = false := by
  simp [dutyAt, feeEligible, periodWithin, afterTermination, h]

/-- 接管时点本身已不在过渡期内，两类接管主体相同。 -/
theorem art950_takeover_boundary (c : TransitionCase) (k : Nat) :
    dutyAt { c with takeover := .newProvider k } k = false ∧
    dutyAt { c with takeover := .selfManaged k } k = false := by
  simp [dutyAt, beforeTakeover]

/-- 两类接管主体对义务和收费资格的效果相同，只有接管时点起作用。 -/
theorem art950_takeover_kinds_equivalent (c : TransitionCase) (k t a b : Nat) :
    dutyAt { c with takeover := .newProvider k } t =
      dutyAt { c with takeover := .selfManaged k } t ∧
    feeEligible { c with takeover := .newProvider k } a b =
      feeEligible { c with takeover := .selfManaged k } a b := by
  constructor <;> rfl

/-- 空期间或倒置期间不产生收费资格。 -/
theorem art950_invalid_slice (c : TransitionCase) (a b : Nat)
    (h : ¬ a < b) : feeEligible c a b = false := by
  simp [feeEligible, periodWithin, h]

/-- 认定第949条阻却时，收费资格与金额均不成立。 -/
theorem art950_breach_blocks_fee (c : TransitionCase) (a b : Nat)
    (h : c.breach949 = true) :
    feeEligible c a b = false ∧ claimAmountFen c a b = none := by
  simp [claimAmountFen, feeEligible, h]

/-- 未实际提供服务时，收费资格与金额均不成立。 -/
theorem art950_no_service_blocks_fee (c : TransitionCase) (a b : Nat)
    (h : c.actualService = false) :
    feeEligible c a b = false ∧ claimAmountFen c a b = none := by
  simp [claimAmountFen, feeEligible, h]

/-- 继续处理义务与是否实际服务、是否违约无关。 -/
theorem art950_duty_independent (c : TransitionCase) (t : Nat) (s v : Bool) :
    dutyAt { c with actualService := s, breach949 := v } t = dutyAt c t := by
  rfl

/-- 合格时金额原样等于外部核定值。 -/
theorem art950_amount_preserved (c : TransitionCase) (a b : Nat)
    (h : feeEligible c a b = true) :
    claimAmountFen c a b = c.assessedFeeFen := by
  simp [claimAmountFen, h]

/-- 不合格时不输出任何金额。 -/
theorem art950_ineligible_amount (c : TransitionCase) (a b : Nat)
    (h : feeEligible c a b = false) : claimAmountFen c a b = none := by
  simp [claimAmountFen, h]

/-- 合成回归夹具：终止于10、新物业服务人于20接管、实际服务、无阻却、核定12345分。 -/
@[legal_auxiliary "Synthetic regression fixture only; it supplies case data, not a normative rule."]
private def sample : TransitionCase :=
  { termination := some 10, takeover := .newProvider 20,
    actualService := true, breach949 := false,
    assessedFeeFen := some 12345 }

/-- 时间边界回归：终止前、终止时、接管前一刻、接管时及之后，以及跨界与自行管理对照。 -/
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

/-- 单变量回归：只改阻却或只改实际服务时，义务不变而金额消失。 -/
theorem art950_single_change_examples :
    claimAmountFen sample 10 20 = some 12345 ∧
    dutyAt { sample with breach949 := true } 15 = true ∧
    claimAmountFen { sample with breach949 := true } 10 20 = none ∧
    dutyAt { sample with actualService := false } 15 = true ∧
    claimAmountFen { sample with actualService := false } 10 20 = none := by
  decide

/-- 异常输入回归：空区间、倒置区间、接管不晚于终止、未终止。 -/
theorem art950_abnormal_examples :
    feeEligible sample 15 15 = false ∧
    feeEligible sample 16 15 = false ∧
    feeEligible { sample with takeover := .newProvider 10 } 10 11 = false ∧
    feeEligible { sample with takeover := .newProvider 9 } 10 11 = false ∧
    feeEligible { sample with termination := none } 10 20 = false := by
  decide

/-- 金额回归：未核定仍可具备资格但不输出金额；核定为零时输出零。 -/
theorem art950_amount_examples :
    feeEligible { sample with assessedFeeFen := none } 10 20 = true ∧
    claimAmountFen { sample with assessedFeeFen := none } 10 20 = none ∧
    claimAmountFen { sample with assessedFeeFen := some 0 } 10 20 = some 0 := by
  decide

/-- 实际接管前，即使继续服务，认定的拒绝移交也阻却收费；成对样例只改变阻却这一项。 -/
theorem art950_pending_handover_examples :
    dutyAt { sample with takeover := .pending } 21 = true ∧
    claimAmountFen { sample with takeover := .pending } 20 21 = some 12345 ∧
    dutyAt { sample with takeover := .pending, breach949 := true } 21 = true ∧
    feeEligible { sample with takeover := .pending, breach949 := true } 20 21 = false ∧
    claimAmountFen { sample with takeover := .pending, breach949 := true } 20 21 = none := by
  decide

end CnLaw.Semantics.PropertyTransition
