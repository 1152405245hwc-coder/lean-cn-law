/-!
One already identified addressee and enforcement stage per query. Inputs are findings
of fact. An unestablished fact cannot be encoded as false. Only the ordinary fine
component is evaluated. Amounts are integer fen, including the two endpoints.
-/
namespace CnLaw.Semantics.FixedFine

inductive Route where
  | outside
  | band (optional : Bool) (floorYuan ceilingYuan : Nat)
  deriving DecidableEq, Repr

inductive Result where
  | outside | discretionaryOmission | requiredButOmitted | below | within | above
  deriving DecidableEq, Repr

/-- Zero encodes a proposal to omit a fine, never an imposed zero-valued fine. -/
def inspect (route : Route) (proposalFen : Nat) : Result :=
  match route with
  | .outside => .outside
  | .band optional lo hi =>
    if proposalFen = 0 then
      if optional then .discretionaryOmission else .requiredButOmitted
    else if proposalFen < lo * 100 then .below
    else if hi * 100 < proposalFen then .above
    else .within

def accepts (r : Route) (n : Nat) : Bool :=
  decide (inspect r n = .within ∨ inspect r n = .discretionaryOmission)

theorem outside_unresolved (n : Nat) : inspect .outside n = .outside := rfl

theorem omission_iff (r : Route) (n : Nat) :
    inspect r n = .discretionaryOmission ↔
    n = 0 ∧ ∃ lo hi, r = .band true lo hi := by
  cases r with
  | outside => simp [inspect]
  | band opt lo hi => cases opt <;> simp [inspect] <;> (repeat' split) <;> simp_all

theorem accepts_band (opt : Bool) (lo hi n : Nat) :
    accepts (.band opt lo hi) n = true ↔
    (n = 0 ∧ opt = true) ∨ (max 1 (lo * 100) ≤ n ∧ n ≤ hi * 100) := by
  cases opt <;> simp [accepts, inspect] <;> (repeat' split) <;> simp_all <;> omega

theorem accepts_outside (n : Nat) : accepts .outside n = true ↔ False := by
  simp [accepts, inspect]

theorem accepts_gate (g : Bool) (r : Route) (n : Nat) :
    accepts (if g then r else .outside) n = true ↔ g = true ∧ accepts r n = true := by
  cases g <;> simp [accepts_outside]

theorem accepts_select (g : Bool) (a b : Route) (n : Nat) :
    accepts (if g then b else a) n = true ↔
      (g = false ∧ accepts a n = true) ∨ (g = true ∧ accepts b n = true) := by
  cases g <;> simp

/-- The positive candidates for both routes intersect exactly on their common band. -/
theorem overlap_iff (a b : Bool) (l h l' h' : Nat) :
    (∃ n, 0 < n ∧ accepts (.band a l h) n ∧ accepts (.band b l' h') n) ↔
    max 1 (max (l * 100) (l' * 100)) ≤ min (h * 100) (h' * 100) := by
  simp only [accepts_band]
  constructor
  · rintro ⟨n, hn, ha, hb⟩
    omega
  · intro he
    exact ⟨max 1 (max (l * 100) (l' * 100)), by omega, by omega, by omega⟩

end CnLaw.Semantics.FixedFine
