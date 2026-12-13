import Init

/-!
国务院关于经营者集中申报标准的规定，第 3 条第 1 款第 1、2 项。
2018-09-18 修订本 https://xzfg.moj.gov.cn/mobile/law/detail?LawID=282
2024-01-22 修订本 https://www.samr.gov.cn/fldes/jyzjzsbxbz/art/2024/art_eb4235b9a196486c8df15c7a61d51744.html

只比较两版第 3 条的数值条件。上一会计年度营业额以分计，按核定的参与者逐一输入，
每一参与者一行。排除重复计入、特殊行业计算等交由外部核定。第 4 条另行处理。
-/

namespace CnLaw.Semantics.MergerNotification

structure Turnover where
  worldwide : Nat
  domestic : Nat

structure Thresholds where
  worldwide : Nat
  domestic : Nat
  each : Nat
  deriving DecidableEq

def hundredMillion : Nat := 10000000000

def v2018 : Thresholds := ⟨100 * hundredMillion, 20 * hundredMillion, 4 * hundredMillion⟩
def v2024 : Thresholds := ⟨120 * hundredMillion, 40 * hundredMillion, 8 * hundredMillion⟩

def countAbove (xs : List Turnover) (limit : Nat) : Nat :=
  (xs.filter fun t => decide (limit < t.domestic)).length

def meets (t : Thresholds) (xs : List Turnover) : Bool :=
  decide ((t.worldwide < (xs.map Turnover.worldwide).sum ∨
           t.domestic < (xs.map Turnover.domestic).sum) ∧ 2 ≤ countAbove xs t.each)

def valid (verified : Bool) (xs : List Turnover) : Bool :=
  verified && xs.length ≥ 2 && xs.all (fun t => decide (t.domestic ≤ t.worldwide))

def compareVersions (verified : Bool) (xs : List Turnover) : Option (Bool × Bool) :=
  if valid verified xs then some (meets v2018 xs, meets v2024 xs) else none

theorem rejected_iff (v : Bool) (xs : List Turnover) :
    compareVersions v xs = none ↔
    v = false ∨ xs.length < 2 ∨ ∃ t ∈ xs, t.worldwide < t.domestic := by
  cases v <;> by_cases h : xs.length < 2 <;> simp [compareVersions, valid, h, show (2 ≤ xs.length) ↔ ¬xs.length < 2 by omega]

theorem count_antitone (xs : List Turnover) (a b : Nat) (h : a ≤ b) :
    countAbove xs b ≤ countAbove xs a := by
  unfold countAbove
  induction xs with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    simp only [List.filter_cons, decide_eq_true_eq]
    split <;> split <;> simp only [List.length_cons, *] <;> omega

theorem raising_thresholds (xs : List Turnover) (a b : Thresholds)
    (hw : a.worldwide ≤ b.worldwide) (hd : a.domestic ≤ b.domestic)
    (hc : a.each ≤ b.each) (h : meets b xs = true) : meets a xs = true := by
  simp only [meets, decide_eq_true_eq] at *
  have := count_antitone xs a.each b.each hc
  omega

theorem no_new_trigger (xs : List Turnover) (h : meets v2024 xs = true) :
    meets v2018 xs = true :=
  raising_thresholds xs v2018 v2024 (by decide) (by decide) (by decide) h

/-- Complete description of the cases leaving the Article 3 threshold set. -/
theorem exits_iff (v : Bool) (xs : List Turnover) :
    compareVersions v xs = some (true, false) ↔
      valid v xs = true ∧ meets v2018 xs = true ∧
      (((xs.map Turnover.worldwide).sum ≤ v2024.worldwide ∧
        (xs.map Turnover.domestic).sum ≤ v2024.domestic) ∨ countAbove xs v2024.each < 2) := by
  by_cases h : valid v xs = true
  · simp [compareVersions, h, meets]
    omega
  · simp [compareVersions, h]

/-- At exactly 40 hundred million domestic and 120 worldwide, neither new total is exceeded.
One more fen on either branch is sufficient, with two qualifying undertakings. -/
def boundary (foreignExtra domesticExtra : Nat) : List Turnover :=
  [⟨60 * hundredMillion + foreignExtra + domesticExtra, 20 * hundredMillion + domesticExtra⟩,
   ⟨60 * hundredMillion, 20 * hundredMillion⟩]

theorem boundary_iff (f d : Nat) :
    compareVersions true (boundary f d) = some (true, decide (0 < f ∨ 0 < d)) := by
  simp [compareVersions, valid, boundary, meets, countAbove, v2018, v2024, hundredMillion,
        show 40000000000 < 200000000000 + d by omega,
        show 80000000000 < 200000000000 + d by omega]
  refine ⟨by omega, by omega, ?_⟩
  apply Bool.eq_iff_iff.mpr
  simp
  omega

theorem one_participant_insufficient (t : Thresholds) (xs : List Turnover)
    (h : countAbove xs t.each < 2) : meets t xs = false := by
  simp [meets, Nat.not_le_of_lt h]

end CnLaw.Semantics.MergerNotification
