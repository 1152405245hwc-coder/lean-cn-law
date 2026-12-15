import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes

/-!
# 投资者适当性：专业投资者的数值门槛与普通投资者申请转化的条件

《证券期货投资者适当性管理办法》（证监会令第 130 号，经证监会令第 177 号、第 202 号修正）
第八条第（四）、（五）项、第十条第 1 款、第十一条第 3 款。

金额以人民币万元计，经历以整年计，均为自然数；“不低于”“以上”按含本数处理。
机构类、产品类专业投资者（第八条第（一）至（三）项）、经历的替代情形（第（五）项第 2 目
后两种经历）以及经营机构是否同意转化（第十一条第 3 款“有权自主决定”）作为输入，不由模型认定。
-/

namespace CnLaw.Semantics.InvestorSuitability.Classification

/-- 投资者的主体类型。 -/
@[legal_model, legal_non_action] inductive Subject where
  | naturalPerson
  | entity
  deriving DecidableEq, Repr

/-- 用于数值门槛判断的投资者事实。 -/
@[legal_model] structure Profile where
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
@[legal_model] def entityProfessional (p : Profile) : Bool :=
  decide (2000 ≤ p.netAssets) && decide (1000 ≤ p.financialAssets) && decide (2 ≤ p.investYears)

/-- 第八条第（五）项：自然人。 -/
@[legal_model] def naturalProfessional (p : Profile) : Bool :=
  (decide (500 ≤ p.financialAssets) || decide (50 ≤ p.avgIncome)) &&
    (decide (2 ≤ p.investYears) || decide (2 ≤ p.workYears))

/-- 第八条：专业投资者。 -/
@[legal_model] def professional (p : Profile) : Bool :=
  p.institutional ||
    match p.subject with
    | .entity => entityProfessional p
    | .naturalPerson => naturalProfessional p

/-- 第十条第 1 款：专业投资者之外的投资者为普通投资者。 -/
@[legal_auxiliary "第十条第1款以“专业投资者之外”界定普通投资者，是 professionalRule 的补，本身不另设判断。"] def ordinary (p : Profile) : Bool := !professional p

/-- 第十一条第 3 款第（一）项：法人或其他组织申请转化的条件。 -/
@[legal_model] def entityMayApply (p : Profile) : Bool :=
  decide (1000 ≤ p.netAssets) && decide (500 ≤ p.financialAssets) && decide (1 ≤ p.investYears)

/-- 第十一条第 3 款第（二）项：自然人申请转化的条件。 -/
@[legal_model] def naturalMayApply (p : Profile) : Bool :=
  (decide (300 ≤ p.financialAssets) || decide (30 ≤ p.avgIncome)) &&
    (decide (1 ≤ p.investYears) || decide (1 ≤ p.workYears))

/-- 按主体类型适用的申请转化条件。 -/
@[legal_model] def mayApply (p : Profile) : Bool :=
  match p.subject with
  | .entity => entityMayApply p
  | .naturalPerson => naturalMayApply p

open CnLaw

/-- 第八条：专业投资者的条件。 -/
@[legal_source] def srcArt8 : LawSource.SourceText where
  provision := ⟨.pending "csrc_investor_suitability_measures" "证券期货投资者适当性管理办法", "2022-08-12", 8, "1"⟩
  quotation := "第八条 符合下列条件之一的是专业投资者：\n（四）同时符合下列条件的法人或者其他组织：\n1.最近1年末净资产不低于2000万元；\n2.最近1年末金融资产不低于1000万元；\n3.具有2年以上证券、基金、期货、黄金、外汇等投资经历。\n（五）同时符合下列条件的自然人：\n1.金融资产不低于500万元，或者最近3年个人年均收入不低于50万元；\n2.具有2年以上证券、基金、期货、黄金、外汇等投资经历，或者具有2年以上金融产品设计、投资、风险管理及相关工作经历，或者属于本条第（一）项规定的专业投资者的高级管理人员、获得职业资格认证的从事金融相关业务的注册会计师和律师。"

/-- 第十条第 1 款：普通投资者的界定。 -/
@[legal_source] def srcArt10 : LawSource.SourceText where
  provision := ⟨.pending "csrc_investor_suitability_measures" "证券期货投资者适当性管理办法", "2022-08-12", 10, "1"⟩
  quotation := "第十条 专业投资者之外的投资者为普通投资者。"

/-- 第十一条第 3 款：普通投资者申请转化成为专业投资者的条件。 -/
@[legal_source] def srcArt11p3 : LawSource.SourceText where
  provision := ⟨.pending "csrc_investor_suitability_measures" "证券期货投资者适当性管理办法", "2022-08-12", 11, "3"⟩
  quotation := "第十一条 符合下列条件之一的普通投资者可以申请转化成为专业投资者，但经营机构有权自主决定是否同意其转化：\n（一）最近1年末净资产不低于1000万元，最近1年末金融资产不低于500万元，且具有1年以上证券、基金、期货、黄金、外汇等投资经历的除专业投资者外的法人或其他组织；\n（二）金融资产不低于300万元或者最近3年个人年均收入不低于30万元，且具有1年以上证券、基金、期货、黄金、外汇等投资经历或者1年以上金融产品设计、投资、风险管理及相关工作经历的自然人投资者。"

/-- 专业投资者判定模型（第八条、第十条第 1 款）。 -/
@[legal_model] def professionalRule : LegalModel (Profile → Bool) :=
  ⟨{ source := srcArt8
     methods := [.literal]
     supporting := [⟨srcArt10, .relatedProvision, "第十条第1款以“专业投资者之外”界定普通投资者，故两类互补。"⟩]
     conclusion := "符合第八条所列条件之一的是专业投资者；专业投资者之外的投资者为普通投资者。"
     assumptions := ["“不低于”含本数。", "机构、产品、基金类专业投资者的身份由外部认定，作为输入。"]
     scopeNote := "只按第八条第（四）、（五）项的数值与经历门槛及机构类输入判定分类，不判定普通投资者内部的风险承受能力分级。"
     externalFacts := ["主体类型、机构类身份、净资产、金融资产、年均收入、投资经历与工作经历。"] },
   professional⟩

/-- 申请转化条件模型（第十一条第 3 款）。 -/
@[legal_model] def mayApplyRule : LegalModel (Profile → Bool) :=
  ⟨{ source := srcArt11p3
     methods := [.literal, .systematic]
     supporting := [⟨srcArt8, .relatedProvision, "第八条第（四）、（五）项规定专业投资者的较高门槛，与本款申请条件对照。"⟩]
     conclusion := "符合本款所列条件之一的普通投资者可以申请转化成为专业投资者，经营机构有权自主决定是否同意其转化。"
     assumptions := ["“不低于”“以上”含本数。", "只判定是否具备申请条件，不判定经营机构是否同意。"]
     scopeNote := "只判定申请转化的条件，不包括第十一条第2款专业投资者转为普通投资者。"
     externalFacts := ["主体类型、净资产、金融资产、年均收入、投资经历与工作经历。"] },
   mayApply⟩

/-- 主体类型的原文词项与构造子映射（第八条第（四）、（五）项）。 -/
@[legal_model] def subjectScope : LegalModel (List Subject) :=
  ⟨professionalRule.reading, [.entity, .naturalPerson]⟩

@[legal_model] def subjectMapping : LegalModel.EnumerationMapping subjectScope :=
  { entries := [("法人或者其他组织", [.entity]), ("自然人", [.naturalPerson])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-! ## 全称性质 -/

/-- 分类判定可判定，且每个投资者恰属普通、专业两类之一。 -/
@[legal_auxiliary "关于分类模型的全称性质，法律判断由 professionalRule 承载。"]
theorem classification_exclusive_exhaustive (p : Profile) :
    (professionalRule.expected p = true ∧ ordinary p = false) ∨
      (professionalRule.expected p = false ∧ ordinary p = true) := by
  cases h : professional p <;> simp [professionalRule, ordinary, h]

/-- 符合第八条第（四）项的法人或其他组织，必然符合第十一条第 3 款第（一）项的申请条件。 -/
@[legal_auxiliary "关于两个门槛模型之间的蕴含关系，法律判断由 professionalRule 与 mayApplyRule 承载。"]
theorem entityProfessional_mayApply (p : Profile) (h : entityProfessional p = true) :
    entityMayApply p = true := by
  simp only [entityProfessional, entityMayApply, Bool.and_eq_true, decide_eq_true_eq] at *
  omega

/-- 符合第八条第（五）项的自然人，必然符合第十一条第 3 款第（二）项的申请条件。 -/
@[legal_auxiliary "关于两个门槛模型之间的蕴含关系，法律判断由 professionalRule 与 mayApplyRule 承载。"]
theorem naturalProfessional_mayApply (p : Profile) (h : naturalProfessional p = true) :
    naturalMayApply p = true := by
  simp only [naturalProfessional, naturalMayApply, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at *
  omega

/-- 非机构类的专业投资者，必然符合其主体类型对应的申请转化条件。 -/
@[legal_auxiliary "关于两个门槛模型之间的蕴含关系，法律判断由 professionalRule 与 mayApplyRule 承载。"]
theorem professional_mayApply (p : Profile) (hi : p.institutional = false)
    (h : professionalRule.expected p = true) : mayApplyRule.expected p = true := by
  simp only [professionalRule, mayApplyRule] at *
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
@[legal_auxiliary "边界算例的输入，无独立规则。"]
def naturalApplicantOnly : Profile :=
  { subject := .naturalPerson, institutional := false, netAssets := 0,
    financialAssets := 400, avgIncome := 20, investYears := 1, workYears := 0 }

@[legal_auxiliary "反例：申请转化条件不蕴含专业投资者身份。"]
theorem converse_fails_natural :
    mayApplyRule.expected naturalApplicantOnly = true ∧
      professionalRule.expected naturalApplicantOnly = false := by
  decide

/-- 反例：净资产 1500 万元、金融资产 800 万元、投资经历 1 年的法人或其他组织，符合申请转化
条件，但不是专业投资者。 -/
@[legal_auxiliary "边界算例的输入，无独立规则。"]
def entityApplicantOnly : Profile :=
  { subject := .entity, institutional := false, netAssets := 1500,
    financialAssets := 800, avgIncome := 0, investYears := 1, workYears := 0 }

@[legal_auxiliary "反例：申请转化条件不蕴含专业投资者身份。"]
theorem converse_fails_entity :
    mayApplyRule.expected entityApplicantOnly = true ∧
      professionalRule.expected entityApplicantOnly = false := by
  decide

/-! ## 边界：第八条“不低于”含本数 -/

/-- 自然人金融资产恰为 500 万元、投资经历恰为 2 年。 -/
@[legal_auxiliary "边界算例的输入，无独立规则。"]
def naturalAtBoundary : Profile :=
  { subject := .naturalPerson, institutional := false, netAssets := 0,
    financialAssets := 500, avgIncome := 0, investYears := 2, workYears := 0 }

@[legal_auxiliary "边界算例：恰达门槛属于专业投资者。"]
theorem natural_boundary_inclusive : professionalRule.expected naturalAtBoundary = true := by decide

/-- 金融资产少 1 万元、其余相同。 -/
@[legal_auxiliary "边界算例的输入，无独立规则。"]
def naturalBelowBoundary : Profile := { naturalAtBoundary with financialAssets := 499 }

@[legal_auxiliary "边界算例：低于门槛不是专业投资者。"]
theorem natural_boundary_below : professionalRule.expected naturalBelowBoundary = false := by decide

/-- 法人或其他组织三项恰达门槛。 -/
@[legal_auxiliary "边界算例的输入，无独立规则。"]
def entityAtBoundary : Profile :=
  { subject := .entity, institutional := false, netAssets := 2000,
    financialAssets := 1000, avgIncome := 0, investYears := 2, workYears := 0 }

@[legal_auxiliary "边界算例：恰达门槛属于专业投资者。"]
theorem entity_boundary_inclusive : professionalRule.expected entityAtBoundary = true := by decide

@[legal_auxiliary "边界算例：低于门槛不是专业投资者。"]
theorem entity_boundary_below :
    professionalRule.expected { entityAtBoundary with netAssets := 1999 } = false := by decide

#print axioms classification_exclusive_exhaustive
#print axioms professional_mayApply
#print axioms converse_fails_natural

end CnLaw.Semantics.InvestorSuitability.Classification
