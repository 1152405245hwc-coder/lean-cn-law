import CnLaw.Generated.CivilCommercial.CivilCodeSuccession
import CnLaw.Generated.CivilCommercial.CivilCodeSuccessionInterp1

/-!
民法典第1130条及继承编解释（一）第19、22、23条。
仅建模同一顺序法定继承中的份额调整因素。
分别保留一般规则、强制规范与裁量许可，不计算实际份额。
-/

namespace CnLaw.Semantics.HeirShareFactors

/-- 所有布尔值均表示已经核定的事实，不以缺证代替否定。 -/
structure Facts where
  inScope : Bool := false
  specialHardship : Bool := false
  lacksWorkAbility : Bool := false
  otherMainSupport : Bool := false
  mainEconomicSource : Bool := false
  mainLaborAssistance : Bool := false
  cohabits : Bool := false
  canSupport : Bool := false
  hasSupportConditions : Bool := false
  failsSupportDuty : Bool := false
  heirsAgreeUnequal : Bool := false
  willingToSupport : Bool := false
  deceasedFixedIncome : Bool := false
  deceasedWorkAbility : Bool := false
  expresslyDeclinesSupport : Bool := false
  refusalBecauseIncomeAndAbility : Bool := false
  deceasedNeedsSupport : Bool := false
  deriving DecidableEq, Repr

/--
各字段表示独立规范的触发，而非最终分配结果。
false 仅表示该字段对应的规则未触发。
-/
structure Norms where
  ordinarilyEqual : Bool := false
  mustCare : Bool := false
  mustRecognize19 : Bool := false
  mayMore : Bool := false
  mustReduceOrExclude1130 : Bool := false
  mayUnequal : Bool := false
  ordinarilyUnaffected22 : Bool := false
  mayReduceOrExclude23 : Bool := false
  deriving DecidableEq, Repr

/-- 解释第19条规定的充分认定条件。 -/
def evidence19 (c : Facts) : Bool :=
  c.mainEconomicSource || c.mainLaborAssistance

/-- 保留其他依法认定主要扶养义务已履行的路径。 -/
def mainSupport (c : Facts) : Bool :=
  c.otherMainSupport || evidence19 c

/-- 第1130条第4款的独立触发条件。 -/
def neglect (c : Facts) : Bool :=
  c.canSupport &&
    (c.hasSupportConditions && c.failsSupportDuty)

/-- 解释第22条：意愿、明确表示及表示原因均不可省略。 -/
def refusal22 (c : Facts) : Bool :=
  c.canSupport &&
    (c.hasSupportConditions &&
      (c.willingToSupport &&
        (c.deceasedFixedIncome &&
          (c.deceasedWorkAbility &&
            (c.expresslyDeclinesSupport &&
              c.refusalBecauseIncomeAndAbility)))))

/-- 并列输出各法源的规范强度，不设未经核定的优先级。 -/
def evaluate (c : Facts) : Norms :=
  { ordinarilyEqual := c.inScope
    mustCare :=
      c.inScope && (c.specialHardship && c.lacksWorkAbility)
    mustRecognize19 := c.inScope && evidence19 c
    mayMore := c.inScope && (mainSupport c || c.cohabits)
    mustReduceOrExclude1130 := c.inScope && neglect c
    mayUnequal := c.inScope && c.heirsAgreeUnequal
    ordinarilyUnaffected22 := c.inScope && refusal22 c
    mayReduceOrExclude23 :=
      c.inScope &&
        (c.canSupport &&
          (c.hasSupportConditions &&
            (c.failsSupportDuty &&
              (c.cohabits && c.deceasedNeedsSupport)))) }

/-- 第1130条第1款：一般均等原则。 -/
theorem ordinary_equal_iff (c : Facts) :
    (evaluate c).ordinarilyEqual = true ↔
      c.inScope = true := Iff.rfl

/-- 第1130条第2款：特殊困难与缺乏劳动能力须同时成立。 -/
theorem care_iff (c : Facts) :
    (evaluate c).mustCare = true ↔
      c.inScope = true ∧
      c.specialHardship = true ∧
      c.lacksWorkAbility = true := by
  simp [evaluate, Bool.and_eq_true]

/-- 解释第19条：充分条件触发应当认定的规范。 -/
theorem recognize19_iff (c : Facts) :
    (evaluate c).mustRecognize19 = true ↔
      c.inScope = true ∧
      (c.mainEconomicSource = true ∨
       c.mainLaborAssistance = true) := by
  simp [evaluate, evidence19, Bool.and_eq_true, Bool.or_eq_true]

/-- 第1130条第3款：主要扶养或共同生活触发多分许可。 -/
theorem more_iff (c : Facts) :
    (evaluate c).mayMore = true ↔
      c.inScope = true ∧
      (c.otherMainSupport = true ∨
       c.mainEconomicSource = true ∨
       c.mainLaborAssistance = true ∨
       c.cohabits = true) := by
  simp [evaluate, mainSupport, evidence19,
    Bool.and_eq_true, Bool.or_eq_true, or_assoc]

/-- 第1130条第4款：应当不分或者少分。 -/
theorem reduce1130_iff (c : Facts) :
    (evaluate c).mustReduceOrExclude1130 = true ↔
      c.inScope = true ∧
      c.canSupport = true ∧
      c.hasSupportConditions = true ∧
      c.failsSupportDuty = true := by
  simp [evaluate, neglect, Bool.and_eq_true]

/-- 第1130条第5款：协商同意触发不均等许可。 -/
theorem unequal_iff (c : Facts) :
    (evaluate c).mayUnequal = true ↔
      c.inScope = true ∧ c.heirsAgreeUnequal = true := by
  simp [evaluate, Bool.and_eq_true]

/-- 解释第22条：一般不应因此影响继承份额。 -/
theorem unaffected22_iff (c : Facts) :
    (evaluate c).ordinarilyUnaffected22 = true ↔
      c.inScope = true ∧
      c.canSupport = true ∧
      c.hasSupportConditions = true ∧
      c.willingToSupport = true ∧
      c.deceasedFixedIncome = true ∧
      c.deceasedWorkAbility = true ∧
      c.expresslyDeclinesSupport = true ∧
      c.refusalBecauseIncomeAndAbility = true := by
  simp [evaluate, refusal22, Bool.and_eq_true]

/-- 解释第23条：共同生活并不当然排除少分或不分。 -/
theorem reduce23_iff (c : Facts) :
    (evaluate c).mayReduceOrExclude23 = true ↔
      c.inScope = true ∧
      c.canSupport = true ∧
      c.hasSupportConditions = true ∧
      c.failsSupportDuty = true ∧
      c.cohabits = true ∧
      c.deceasedNeedsSupport = true := by
  simp [evaluate, Bool.and_eq_true]

/-- 专题适用域外不触发任何本模块规范。 -/
theorem outside_scope (c : Facts) :
    evaluate { c with inScope := false } = ({} : Norms) := rfl

/--
三项规范同时触发的精确条件。
不将可以多分、应当不分或少分、可以少分或不分
合并为单一裁量结果，也不预断其法学定性。
-/
theorem overlap_iff (c : Facts) :
    ((evaluate c).mayMore = true ∧
     (evaluate c).mustReduceOrExclude1130 = true ∧
     (evaluate c).mayReduceOrExclude23 = true) ↔
      c.inScope = true ∧
      c.canSupport = true ∧
      c.hasSupportConditions = true ∧
      c.failsSupportDuty = true ∧
      c.cohabits = true ∧
      c.deceasedNeedsSupport = true := by
  constructor
  · intro h
    exact (reduce23_iff c).mp h.2.2
  · intro h
    obtain ⟨hs, ha, hc, hf, hb, hn⟩ := h
    exact ⟨
      (more_iff c).mpr
        ⟨hs, Or.inr (Or.inr (Or.inr hb))⟩,
      (reduce1130_iff c).mpr ⟨hs, ha, hc, hf⟩,
      (reduce23_iff c).mpr ⟨hs, ha, hc, hf, hb, hn⟩⟩

private def baseline : Facts :=
  { inScope := true }

private def neglectCase : Facts :=
  { baseline with
    canSupport := true
    hasSupportConditions := true
    failsSupportDuty := true
    cohabits := true
    deceasedNeedsSupport := true }

private def refusalCase : Facts :=
  { baseline with
    canSupport := true
    hasSupportConditions := true
    willingToSupport := true
    deceasedFixedIncome := true
    deceasedWorkAbility := true
    expresslyDeclinesSupport := true
    refusalBecauseIncomeAndAbility := true }

/-- 第19条的两个充分条件均有效，但不能倒推其必要性。 -/
theorem recognition_boundaries :
    (evaluate { baseline with mainEconomicSource := true }).mustRecognize19 = true ∧
    (evaluate { baseline with mainEconomicSource := true }).mayMore = true ∧
    (evaluate { baseline with mainLaborAssistance := true }).mustRecognize19 = true ∧
    (evaluate { baseline with mainLaborAssistance := true }).mayMore = true ∧
    (evaluate { baseline with otherMainSupport := true }).mustRecognize19 = false ∧
    (evaluate { baseline with otherMainSupport := true }).mayMore = true := by
  decide

/-- 仅改变共同生活：解释第23条与多分许可改变，法条第4款不变。 -/
theorem cohabitation_boundary :
    (evaluate neglectCase).mayMore = true ∧
    (evaluate neglectCase).mustReduceOrExclude1130 = true ∧
    (evaluate neglectCase).mayReduceOrExclude23 = true ∧
    (evaluate { neglectCase with cohabits := false }).mayMore = false ∧
    (evaluate { neglectCase with cohabits := false }).mustReduceOrExclude1130 = true ∧
    (evaluate { neglectCase with cohabits := false }).mayReduceOrExclude23 = false := by
  decide

/-- 分别仅改变扶养能力或条件，两项减份规范均不再触发。 -/
theorem support_conditions_boundary :
    (evaluate { neglectCase with canSupport := false }).mustReduceOrExclude1130 = false ∧
    (evaluate { neglectCase with canSupport := false }).mayReduceOrExclude23 = false ∧
    (evaluate { neglectCase with canSupport := false }).mayMore = true ∧
    (evaluate { neglectCase with hasSupportConditions := false }).mustReduceOrExclude1130 = false ∧
    (evaluate { neglectCase with hasSupportConditions := false }).mayReduceOrExclude23 = false ∧
    (evaluate { neglectCase with hasSupportConditions := false }).mayMore = true := by
  decide

/-- 仅改变被继承人需要扶养的事实，保留两法源的触发差异。 -/
theorem need_boundary :
    (evaluate { neglectCase with deceasedNeedsSupport := false }).mayReduceOrExclude23 = false ∧
    (evaluate { neglectCase with deceasedNeedsSupport := false }).mustReduceOrExclude1130 = true ∧
    (evaluate { neglectCase with deceasedNeedsSupport := false }).mayMore = true := by
  decide

/-- 解释第22条任一必要条件缺失均不触发该规则。 -/
theorem refusal_boundary :
    (evaluate refusalCase).ordinarilyUnaffected22 = true ∧
    (evaluate { refusalCase with expresslyDeclinesSupport := false }).ordinarilyUnaffected22 = false ∧
    (evaluate { refusalCase with refusalBecauseIncomeAndAbility := false }).ordinarilyUnaffected22 = false ∧
    (evaluate { refusalCase with deceasedFixedIncome := false }).ordinarilyUnaffected22 = false ∧
    (evaluate { refusalCase with deceasedWorkAbility := false }).ordinarilyUnaffected22 = false ∧
    (evaluate { refusalCase with willingToSupport := false }).ordinarilyUnaffected22 = false ∧
    (evaluate { refusalCase with canSupport := false }).ordinarilyUnaffected22 = false ∧
    (evaluate { refusalCase with hasSupportConditions := false }).ordinarilyUnaffected22 = false := by
  decide

/-- 特殊困难与缺乏劳动能力均不可单独触发应当照顾。 -/
theorem hardship_boundary :
    (evaluate { baseline with specialHardship := true, lacksWorkAbility := true }).mustCare = true ∧
    (evaluate { baseline with specialHardship := true }).mustCare = false ∧
    (evaluate { baseline with lacksWorkAbility := true }).mustCare = false := by
  decide

/-- 协商同意产生不均等许可，不删除一般均等原则。 -/
theorem agreement_boundary :
    (evaluate baseline).mayUnequal = false ∧
    (evaluate { baseline with heirsAgreeUnequal := true }).mayUnequal = true ∧
    (evaluate { baseline with heirsAgreeUnequal := true }).ordinarilyEqual = true := by
  decide

end CnLaw.Semantics.HeirShareFactors
