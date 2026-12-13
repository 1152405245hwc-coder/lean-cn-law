import Init

/-! Shared, typed comparison data. No dependency on generated Norms or parsers. -/
namespace CnLaw.Semantics.ComparisonConditions

inductive Unit where
  | calendarDay | workingDay | calendarMonth | count | yuan
  deriving DecidableEq, BEq, Repr

inductive Comparison where
  | lt | le | gt | ge
  deriving DecidableEq, Repr

/-- A caller-supplied identity for the quantity or the period's clock.
Equal identifiers are an explicit test assumption, not a conclusion of parsing. -/
structure Basis where
  subject : String
  countingConvention : String
  deriving DecidableEq, BEq, Repr

structure Bound where
  op : Comparison
  value : Nat
  unit : Unit
  basis : Basis
  deriving Repr

def Bound.holds (b : Bound) (x : Nat) : Bool :=
  match b.op with
  | .lt => x < b.value
  | .le => x ≤ b.value
  | .gt => b.value < x
  | .ge => b.value ≤ x

/-- No arbitrary identifier or finding is synthesized from a missing calendar. -/
def Bound.disagreesAt (a b : Bound) (x : Nat) : Option Bool :=
  if a.unit != b.unit || a.basis != b.basis then none else some (a.holds x != b.holds x)

end CnLaw.Semantics.ComparisonConditions
