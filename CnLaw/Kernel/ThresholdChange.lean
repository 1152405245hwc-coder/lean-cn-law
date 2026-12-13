import Init

/-!
Two versions of one comparison in the same discrete unit (e.g. fen).
A row describes one numeric condition, not the applicability of an entire provision.
-/

namespace CnLaw.ThresholdChange

inductive Op where
  | ge | gt | le | lt
  deriving Repr, DecidableEq

def holds (op : Op) (bound x : Nat) : Bool :=
  match op with
  | .ge => decide (bound ≤ x)
  | .gt => decide (bound < x)
  | .le => decide (x ≤ bound)
  | .lt => decide (x < bound)

/-- First input on the other side of this boundary. -/
def cut (op : Op) (n : Nat) : Nat :=
  match op with
  | .ge | .lt => n
  | .gt | .le => n + 1

theorem change_iff (op : Op) (a b x : Nat) :
    holds op a x ≠ holds op b x ↔
      min (cut op a) (cut op b) ≤ x ∧ x < max (cut op a) (cut op b) := by
  cases op <;> simp [holds, cut] <;> omega

theorem same_iff (op : Op) (a b : Nat) :
    (∀ x, holds op a x = holds op b x) ↔ a = b := by
  constructor
  · intro h
    have outside := mt (change_iff op a b (min (cut op a) (cut op b))).mpr
      (not_not_intro (h _))
    cases op <;> simp [cut] at outside <;> omega
  · rintro rfl x
    rfl

structure Row where
  op : Op
  before : Nat
  after : Nat
  first : Nat
  stop : Nat
  oldResult : Bool
  newResult : Bool
  deriving Repr

def Row.valid (r : Row) : Bool :=
  r.first == min (cut r.op r.before) (cut r.op r.after) &&
  r.stop == max (cut r.op r.before) (cut r.op r.after) &&
  r.first < r.stop &&
  holds r.op r.before r.first == r.oldResult &&
  holds r.op r.after r.first == r.newResult

/-- Check both solver outputs and classify every input, including those outside the band. -/
theorem certified (r : Row) (h : r.valid = true) :
    (r.oldResult ≠ r.newResult) ∧
    holds r.op r.before r.first = r.oldResult ∧ holds r.op r.after r.first = r.newResult ∧
    (∀ x, holds r.op r.before x ≠ holds r.op r.after x ↔ r.first ≤ x ∧ x < r.stop) := by
  simp only [Row.valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨lo, hi⟩, nonempty⟩, old⟩, new⟩ := h
  have band (x : Nat) : holds r.op r.before x ≠ holds r.op r.after x ↔
      r.first ≤ x ∧ x < r.stop := by
    rw [change_iff, lo, hi]
  have different := (band r.first).mpr ⟨Nat.le_refl _, nonempty⟩
  rw [old, new] at different
  exact ⟨different, old, new, band⟩

end CnLaw.ThresholdChange
