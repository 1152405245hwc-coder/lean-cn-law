import CnLaw.Kernel.LegalModel.Attributes

/-! Shared, typed comparison data. No dependency on generated Norms or parsers. -/
namespace CnLaw.Semantics.ComparisonConditions

@[legal_auxiliary "通用计量单位，不决定具体法条采用何种单位"] inductive Unit where
  | calendarDay | workingDay | calendarMonth | calendarYear | count | yuan
  deriving DecidableEq, BEq, Repr

@[legal_auxiliary "通用大小关系，不决定具体法条的边界"] inductive Comparison where
  | lt | le | gt | ge
  deriving DecidableEq, Repr

/-- A caller-supplied identity for the quantity or the period's clock.
Equal identifiers are an explicit test assumption, not a conclusion of parsing. -/
@[legal_auxiliary "通用计数基准标识，不自动认定法律含义"] structure Basis where
  subject : String
  countingConvention : String
  deriving DecidableEq, BEq, Repr

@[legal_auxiliary "通用数量比较数据，具体法律界值由调用方绑定法源"] structure Bound where
  op : Comparison
  value : Nat
  unit : Unit
  basis : Basis
  deriving Repr

@[legal_auxiliary "纯数值比较，既不决定法定单位也不认定事实"] def Bound.holds (b : Bound) (x : Nat) : Bool :=
  match b.op with
  | .lt => x < b.value
  | .le => x ≤ b.value
  | .gt => b.value < x
  | .ge => b.value ≤ x

/-- No arbitrary identifier or finding is synthesized from a missing calendar. -/
@[legal_auxiliary "纯比较工具，计量基准不一致时拒绝比较"] def Bound.disagreesAt (a b : Bound) (x : Nat) : Option Bool :=
  if a.unit != b.unit || a.basis != b.basis then none else some (a.holds x != b.holds x)

end CnLaw.Semantics.ComparisonConditions
