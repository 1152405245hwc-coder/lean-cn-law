/-!
Market entry and committee composition. Inputs record verified facts at one review date.
Fractions are checked by cross multiplication. Money is in integer fen.
-/
namespace CnLaw.Semantics.MarketDuties

/-! 《招标投标法》第 37 条第 2、4 款。限依法必须招标。两类席位按不重叠口径统计，
专家资历、专业范围、来源另核。已入选者的利害关系触发更换，另行评价调整后的名单。 -/
namespace TenderPanel

def composition (representatives experts : Nat) : Prop :=
  let total := representatives + experts
  0 < representatives ∧ 5 ≤ total ∧ total % 2 = 1 ∧ 2 * total ≤ 3 * experts

def retained (representatives experts : Nat) (interestedMember : Bool) : Prop :=
  composition representatives experts ∧ interestedMember = false

/-- Expert seats must number at least twice the representative seats. -/
theorem representatives_bound (r e : Nat) :
    composition r e ↔ 0 < r ∧ 5 ≤ r + e ∧ (r + e) % 2 = 1 ∧ 2 * r ≤ e := by
  unfold composition
  omega

theorem odd_then_even (r e : Nat) (h : composition r e) :
    ¬ composition r (e + 1) ∧ composition r (e + 2) := by
  unfold composition at *
  omega

theorem conflict_requires_replacement (r e : Nat) (h : composition r e) :
    retained r e false ∧ ¬ retained r e true := by
  simp [retained, h]

theorem five_seats : composition 1 4 ∧ ¬ composition 2 3 := by
  unfold composition
  omega

end TenderPanel

/-! 《资产评估法》第 15 条。合格出资人为具有三年以上从业经历、
最近三年内未受停止从业处罚的评估师。股东或合伙人总数以依法成立的组织形式为准。 -/
namespace Valuation

inductive Form where
  | partnership | company

def staffing (form : Form) (appraisers owners qualified : Nat) : Prop :=
  qualified ≤ owners ∧ qualified ≤ appraisers ∧
  (match form with
   | .partnership => 2 ≤ appraisers
   | .company => 8 ≤ appraisers ∧ 2 ≤ owners) ∧
  2 * owners ≤ 3 * qualified ∧ (owners = 2 → qualified = 2)

/-- With exactly two owners, the statutory special rule agrees with rounding up. -/
theorem two_owners (a q : Nat) :
    (staffing .partnership a 2 q ↔ 2 ≤ a ∧ q = 2) ∧
    (staffing .company a 2 q ↔ 8 ≤ a ∧ q = 2) := by
  simp only [staffing]
  omega

theorem company_to_partnership (a o q : Nat) (h : staffing .company a o q) :
    staffing .partnership a o q := by
  simp only [staffing] at *
  omega

theorem dilution : staffing .company 8 3 2 ∧ ¬ staffing .company 8 4 2 ∧
    staffing .partnership 7 3 2 ∧ ¬ staffing .company 7 3 2 := by
  simp only [staffing]
  omega

end Valuation

/-! 《会计法》第 36、38 条。是否属于会计人员、是否因第 38 条所列会计职务相关
违法行为被依法追究刑事责任均先核定。三年以已满周年计。 -/
namespace Accounting

def mayServe (head competent rank criminalBar : Bool) (years : Nat) : Prop :=
  competent = true ∧ criminalBar = false ∧
    (head = true → rank = true ∨ 3 ≤ years)

theorem promotion_only_barrier (competent rank bar : Bool) (years : Nat) :
    (mayServe false competent rank bar years ∧ ¬ mayServe true competent rank bar years) ↔
    competent = true ∧ bar = false ∧ rank = false ∧ years < 3 := by
  cases competent <;> cases rank <;> cases bar <;> simp [mayServe]

theorem statutory_bar (head competent rank : Bool) (years : Nat) :
    ¬ mayServe head competent rank true years := by simp [mayServe]

theorem alternative_paths :
    mayServe true true false false 3 ∧ mayServe true true true false 0 ∧
    ¬ mayServe true true false false 2 ∧ ¬ mayServe true false true false 10 := by
  simp [mayServe]

end Accounting

/-! 《注册会计师法》2014 年修正第 24 条第 1 款。只核有限责任法人条件。
日期为已确认有效的 YYYYMMDD。2027-01-01 起改用新法，旧条不作结论。 -/
namespace AuditFirm

def oldEdition (day capitalFen fullTimeCPAs : Nat)
    (staffAdequate businessScope otherConditions : Bool) : Option Bool :=
  if 20140831 ≤ day ∧ day < 20270101 then
    some (decide (30000000 ≤ capitalFen ∧ 5 ≤ fullTimeCPAs) &&
      staffAdequate && businessScope && otherConditions)
  else none

theorem old_permission_iff (d c p : Nat) (s b o : Bool) :
    oldEdition d c p s b o = some true ↔
      20140831 ≤ d ∧ d < 20270101 ∧ 30000000 ≤ c ∧ 5 ≤ p ∧ s ∧ b ∧ o := by
  unfold oldEdition
  split
  · simp_all [and_assoc]
  · rename_i h
    simp [← and_assoc, h]

theorem end_of_edition (d c p : Nat) (s b o : Bool) (h : 20270101 ≤ d) :
    oldEdition d c p s b o = none := by
  simp [oldEdition, Nat.not_lt.mpr h]

theorem joint_edges :
    oldEdition 20261231 30000000 5 true true true = some true ∧
    oldEdition 20261231 29999999 5 true true true = some false ∧
    oldEdition 20261231 30000000 4 true true true = some false ∧
    oldEdition 20270101 30000000 5 true true true = none := by decide

end AuditFirm

end CnLaw.Semantics.MarketDuties
