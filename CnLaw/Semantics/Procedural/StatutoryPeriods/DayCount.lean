import CnLaw.Kernel.TimePeriod

/-!
同一专题内的日序原语。原始日数模型以触发当日为 0，末日含本日。
同日先后、节假日、顺延、工作日制及其他程序的优先适用由具体事项另核。
-/
namespace CnLaw.Semantics.StatutoryPeriods

open CnLaw.TimePeriod

/-- Confirmed day indices. Before the anchor is distinct from day zero. -/
def within (span anchor action : Nat) : Bool :=
  decide (anchor ≤ action ∧ action ≤ anchor + span)

@[simp] theorem within_iff (n a b : Nat) :
    within n a b = true ↔ a ≤ b ∧ b ≤ a + n := by
  simp [within]

theorem window_edges (n a : Nat) :
    within n a a ∧ within n a (a + n) ∧ within n a (a + n + 1) = false ∧
      ∀ prior, prior < a → within n a prior = false := by
  simp only [within, decide_eq_true_eq, decide_eq_false_iff_not]
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro prior h
  omega

/-- A civil date with its validity evidence, for exact calendar arithmetic. -/
abbrev Date := {d : Ymd // d.valid = true}

theorem calendar_boundary (a b : Ymd) (n : Nat) (h : a.addDays? n = some b) :
    within n a.toOrdinal b.toOrdinal ∧
    within n a.toOrdinal (b.toOrdinal + 1) = false := by
  rw [(addDays?_spec h).2.2]
  exact ⟨(window_edges n a.toOrdinal).2.1, (window_edges n a.toOrdinal).2.2.1⟩

end CnLaw.Semantics.StatutoryPeriods
