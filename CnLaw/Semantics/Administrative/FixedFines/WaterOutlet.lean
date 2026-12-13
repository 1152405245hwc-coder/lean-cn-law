import CnLaw.Kernel.Interpretation
import CnLaw.Semantics.Administrative.FixedFines.Ecology

/-!
《水法》（2016 年修正）第 67 条第 1 款。仅比较本款罚款条件。
orderedBoth 表示县级以上地方人民政府已责令限期拆除并恢复原状。
两个遗漏标记是查明的事实，二者能否独立发生由复核者给定可行域。
与《生态环境法典》第 1109 条的竞合、强制措施与个案裁量均另核。
-/

namespace CnLaw.Semantics.FixedFine.WaterOutlet

open CnLaw.Interpretation

/-- 逐一核验两项否定条件。 -/
def bothMissing : Candidate (Bool × Bool) where
  id := "water-67-both-missing"
  provisionId := "cn_07_007#art67"
  methods := [.literal]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "第67条第1款并列否定的合取假设"
             scopeNote := "仅比较共同前提满足后两项遗漏的组合，待复核" }
  status := .unverified
  applies := fun _ => True
  holds := fun (a, b) => WaterOutletBothMissing.route true true true true a b = .band false 50000 100000

/-- 以两项义务均完成作为完整履行，其否定是至少有一项尚未完成。 -/
def anyMissing : Candidate (Bool × Bool) where
  id := "water-67-any-missing"
  provisionId := bothMissing.provisionId
  methods := [.systematic, .purposive]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "第67条第1款未完整履行责令事项的假设"
             scopeNote := bothMissing.basis.scopeNote }
  status := .unverified
  applies := fun _ => True
  holds := fun (a, b) => WaterOutletAnyMissing.route true true true true a b = .band false 50000 100000

theorem both_pending : bothMissing.isCurrent = false ∧ anyMissing.isCurrent = false := by
  decide

/-- 仅拆未复原和仅复原未拆均有分歧。限于可行域，避免假定二者必然可以分别履行。 -/
theorem disagreement_iff (feasible : Bool × Bool → Prop) :
    DisagreeOn feasible bothMissing.holds anyMissing.holds ↔
      feasible (true, false) ∨ feasible (false, true) := by
  simp [DisagreeOn, Prod.exists, Bool.exists_bool, bothMissing, anyMissing,
    WaterOutletBothMissing.route, WaterOutletAnyMissing.route, or_comm]

/-- 对全部共通事实、履行组合和拟罚金额（分），恰在逾期部分履行且金额在档内时给出相反结果。 -/
theorem proposal_difference_iff (p i order late a b : Bool) (n : Nat) :
    (¬ (accepts (WaterOutletBothMissing.route p i order late a b) n = true ↔
        accepts (WaterOutletAnyMissing.route p i order late a b) n = true)) ↔
    ((p && i && order && late) = true ∧ a ≠ b ∧ 5000000 ≤ n ∧ n ≤ 10000000) := by
  rw [WaterOutletBothMissing.admissible_iff, WaterOutletAnyMissing.admissible_iff]
  cases a <;> cases b <;> simp [and_assoc]

/-- 对任意共同事实，全履行和全未履行两端都一致。 -/
theorem agreement_at_extremes (p i order late : Bool) :
    WaterOutletBothMissing.route p i order late false false = .outside ∧
    WaterOutletAnyMissing.route p i order late false false = .outside ∧
    WaterOutletBothMissing.route p i order late true true =
      (if p && i && order && late then .band false 50000 100000 else .outside) ∧
    WaterOutletAnyMissing.route p i order late true true =
      WaterOutletBothMissing.route p i order late true true := by
  simp [WaterOutletBothMissing.route, WaterOutletAnyMissing.route]

end CnLaw.Semantics.FixedFine.WaterOutlet
