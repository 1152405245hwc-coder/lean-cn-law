import CnLaw.Kernel.Interpretation

/-!
# 投资者适当性：专业投资者的数值门槛与普通投资者申请转化的条件

《证券期货投资者适当性管理办法》（证监会令第 130 号，经证监会令第 177 号、第 202 号修正）
第八条第（四）、（五）项、第十条、第十一条第 3 款。

金额以人民币万元计，经历以整年计，均为自然数；“不低于”“以上”按含本数处理。
机构类、产品类专业投资者（第八条第（一）至（三）项）、经历的替代情形（第（五）项第 2 目
后两种经历）以及经营机构是否同意转化（第十一条第 3 款“有权自主决定”）作为输入，不由模型认定。
-/

namespace CnLaw.Semantics.InvestorSuitability.Classification

/-- 投资者的主体类型。 -/
inductive Subject where
  | naturalPerson
  | entity
  deriving DecidableEq, Repr

/-- 用于数值门槛判断的投资者事实。 -/
structure Profile where
  subject : Subject
  /-- 第八条第（一）至（三）项：机构、产品或基金类专业投资者。 -/
  institutional : Bool
  /-- 最近 1 年末净资产（万元），仅法人或其他组织使用。 -/
  netAssets : Nat
  /-- 金融资产（万元）；法人或其他组织为最近 1 年末数。 -/
  financialAssets : Nat
  /-- 最近 3 年个人年均收入（万元），仅自然人使用。 -/
  avgIncome : Nat
  /-- 证券、基金、期货、黄金、外汇等投资经历（年）。 -/
  investYears : Nat
  /-- 金融产品设计、投资、风险管理等相关工作经历，或第（五）项第 2 目所列其他身份。 -/
  workYears : Nat
  deriving DecidableEq, Repr

/-- 第八条第（四）项：法人或其他组织。 -/
def entityProfessional (p : Profile) : Bool :=
  decide (2000 ≤ p.netAssets) && decide (1000 ≤ p.financialAssets) && decide (2 ≤ p.investYears)

/-- 第八条第（五）项：自然人。 -/
def naturalProfessional (p : Profile) : Bool :=
  (decide (500 ≤ p.financialAssets) || decide (50 ≤ p.avgIncome)) &&
    (decide (2 ≤ p.investYears) || decide (2 ≤ p.workYears))

/-- 第八条：专业投资者。 -/
def professional (p : Profile) : Bool :=
  p.institutional ||
    match p.subject with
    | .entity => entityProfessional p
    | .naturalPerson => naturalProfessional p

/-- 第十条第 1 款：专业投资者之外的投资者为普通投资者。 -/
def ordinary (p : Profile) : Bool := !professional p

/-- 分类判定可判定，且每个投资者恰属普通、专业两类之一。 -/
theorem classification_exclusive_exhaustive (p : Profile) :
    (professional p = true ∧ ordinary p = false) ∨ (professional p = false ∧ ordinary p = true) := by
  cases h : professional p <;> simp [ordinary, h]

/-- 第十一条第 3 款第（一）项：法人或其他组织申请转化的条件。 -/
def entityMayApply (p : Profile) : Bool :=
  decide (1000 ≤ p.netAssets) && decide (500 ≤ p.financialAssets) && decide (1 ≤ p.investYears)

/-- 第十一条第 3 款第（二）项：自然人申请转化的条件。 -/
def naturalMayApply (p : Profile) : Bool :=
  (decide (300 ≤ p.financialAssets) || decide (30 ≤ p.avgIncome)) &&
    (decide (1 ≤ p.investYears) || decide (1 ≤ p.workYears))

/-- 按主体类型适用的申请转化条件。 -/
def mayApply (p : Profile) : Bool :=
  match p.subject with
  | .entity => entityMayApply p
  | .naturalPerson => naturalMayApply p

/-- 符合第八条第（四）项的法人或其他组织，必然符合第十一条第 3 款第（一）项的申请条件。 -/
theorem entityProfessional_mayApply (p : Profile) (h : entityProfessional p = true) :
    entityMayApply p = true := by
  simp only [entityProfessional, entityMayApply, Bool.and_eq_true, decide_eq_true_eq] at *
  omega

/-- 符合第八条第（五）项的自然人，必然符合第十一条第 3 款第（二）项的申请条件。 -/
theorem naturalProfessional_mayApply (p : Profile) (h : naturalProfessional p = true) :
    naturalMayApply p = true := by
  simp only [naturalProfessional, naturalMayApply, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at *
  omega

/-- 非机构类的专业投资者，必然符合其主体类型对应的申请转化条件。 -/
theorem professional_mayApply (p : Profile) (hi : p.institutional = false)
    (h : professional p = true) : mayApply p = true := by
  cases hs : p.subject with
  | entity =>
    simp only [professional, hi, hs, Bool.false_or] at h
    simp only [mayApply, hs]
    exact entityProfessional_mayApply p h
  | naturalPerson =>
    simp only [professional, hi, hs, Bool.false_or] at h
    simp only [mayApply, hs]
    exact naturalProfessional_mayApply p h

/-- 反例：金融资产 400 万元、年均收入 20 万元、投资经历 1 年的自然人，符合申请转化条件，
但不是专业投资者。因此反向蕴含不成立。 -/
def naturalApplicantOnly : Profile :=
  { subject := .naturalPerson, institutional := false, netAssets := 0,
    financialAssets := 400, avgIncome := 20, investYears := 1, workYears := 0 }

theorem converse_fails_natural :
    mayApply naturalApplicantOnly = true ∧ professional naturalApplicantOnly = false := by
  decide

/-- 反例：净资产 1500 万元、金融资产 800 万元、投资经历 1 年的法人或其他组织，符合申请转化
条件，但不是专业投资者。 -/
def entityApplicantOnly : Profile :=
  { subject := .entity, institutional := false, netAssets := 1500,
    financialAssets := 800, avgIncome := 0, investYears := 1, workYears := 0 }

theorem converse_fails_entity :
    mayApply entityApplicantOnly = true ∧ professional entityApplicantOnly = false := by
  decide

/-! ## 边界：第八条“不低于”含本数 -/

/-- 自然人金融资产恰为 500 万元、投资经历恰为 2 年，属于专业投资者。 -/
def naturalAtBoundary : Profile :=
  { subject := .naturalPerson, institutional := false, netAssets := 0,
    financialAssets := 500, avgIncome := 0, investYears := 2, workYears := 0 }

theorem natural_boundary_inclusive : professional naturalAtBoundary = true := by decide

/-- 金融资产少 1 万元、其余相同，不是专业投资者。 -/
def naturalBelowBoundary : Profile := { naturalAtBoundary with financialAssets := 499 }

theorem natural_boundary_below : professional naturalBelowBoundary = false := by decide

/-- 法人或其他组织三项恰达门槛，属于专业投资者；净资产少 1 万元则不是。 -/
def entityAtBoundary : Profile :=
  { subject := .entity, institutional := false, netAssets := 2000,
    financialAssets := 1000, avgIncome := 0, investYears := 2, workYears := 0 }

theorem entity_boundary_inclusive : professional entityAtBoundary = true := by decide

theorem entity_boundary_below :
    professional { entityAtBoundary with netAssets := 1999 } = false := by decide

#print axioms classification_exclusive_exhaustive
#print axioms professional_mayApply
#print axioms converse_fails_natural

end CnLaw.Semantics.InvestorSuitability.Classification
