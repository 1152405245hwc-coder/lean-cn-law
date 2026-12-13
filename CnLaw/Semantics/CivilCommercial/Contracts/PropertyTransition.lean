import Std

namespace CnLaw.Semantics.PropertyTransition

/-- Actual qualifying takeover, not a selection or contract-signing event. -/
inductive Takeover where
  | pending
  | newProvider (time : Nat)
  | selfManaged (time : Nat)
  deriving Repr, DecidableEq

/-- Times are ordered effective instants; amounts are externally assessed fen. -/
structure TransitionCase where
  termination : Option Nat
  takeover : Takeover
  actualService : Bool
  breach949 : Bool
  assessedFeeFen : Option Nat
  deriving Repr

def afterTermination (c : TransitionCase) (t : Nat) : Bool :=
  match c.termination with
  | none => false
  | some e => decide (e ≤ t)

def beforeTakeover (k : Takeover) (t : Nat) : Bool :=
  match k with
  | .pending => true
  | .newProvider e => decide (t < e)
  | .selfManaged e => decide (t < e)

def endsByTakeover (k : Takeover) (stop : Nat) : Bool :=
  match k with
  | .pending => true
  | .newProvider e => decide (stop ≤ e)
  | .selfManaged e => decide (stop ≤ e)

/-- Art. 950 duty at an instant; neither service nor breach is a time gate. -/
def dutyAt (c : TransitionCase) (t : Nat) : Bool :=
  afterTermination c t && beforeTakeover c.takeover t

/-- Entire nonempty half-open claim slice [start, stop). -/
def periodWithin (c : TransitionCase) (start stop : Nat) : Bool :=
  decide (start < stop) &&
    (afterTermination c start && endsByTakeover c.takeover stop)

/-- Article 949 bar is supplied as a legal finding, not inferred from delay. -/
def feeEligible (c : TransitionCase) (start stop : Nat) : Bool :=
  periodWithin c start stop && (c.actualService && !c.breach949)

/-- Forward an assessed amount for this slice, never calculate a rate. -/
def claimAmountFen (c : TransitionCase) (start stop : Nat) : Option Nat :=
  if feeEligible c start stop then c.assessedFeeFen else none

theorem art950_duty_iff (c : TransitionCase) (t : Nat) :
    dutyAt c t = true ↔
      (∃ e, c.termination = some e ∧ e ≤ t) ∧
      (match c.takeover with
       | .pending => True
       | .newProvider e => t < e
       | .selfManaged e => t < e) := by
  cases ht : c.termination <;> cases hk : c.takeover <;>
    simp [dutyAt, afterTermination, beforeTakeover, ht, hk]

theorem art950_window_iff (c : TransitionCase) (start stop : Nat) :
    periodWithin c start stop = true ↔
      start < stop ∧ (∃ e, c.termination = some e ∧ e ≤ start) ∧
      (match c.takeover with
       | .pending => True
       | .newProvider e => stop ≤ e
       | .selfManaged e => stop ≤ e) := by
  cases ht : c.termination <;> cases hk : c.takeover <;>
    simp [periodWithin, afterTermination, endsByTakeover, ht, hk]

theorem art950_fee_iff (c : TransitionCase) (start stop : Nat) :
    feeEligible c start stop = true ↔
      periodWithin c start stop = true ∧
      c.actualService = true ∧ c.breach949 = false := by
  cases h : c.breach949 <;> simp [feeEligible, h]

theorem art950_no_termination (c : TransitionCase) (t a b : Nat)
    (h : c.termination = none) :
    dutyAt c t = false ∧ feeEligible c a b = false := by
  simp [dutyAt, feeEligible, periodWithin, afterTermination, h]

theorem art950_takeover_boundary (c : TransitionCase) (k : Nat) :
    dutyAt { c with takeover := .newProvider k } k = false ∧
    dutyAt { c with takeover := .selfManaged k } k = false := by
  simp [dutyAt, beforeTakeover]

theorem art950_takeover_kinds_equivalent (c : TransitionCase) (k t a b : Nat) :
    dutyAt { c with takeover := .newProvider k } t =
      dutyAt { c with takeover := .selfManaged k } t ∧
    feeEligible { c with takeover := .newProvider k } a b =
      feeEligible { c with takeover := .selfManaged k } a b := by
  constructor <;> rfl

theorem art950_invalid_slice (c : TransitionCase) (a b : Nat)
    (h : ¬ a < b) : feeEligible c a b = false := by
  simp [feeEligible, periodWithin, h]

theorem art950_breach_blocks_fee (c : TransitionCase) (a b : Nat)
    (h : c.breach949 = true) :
    feeEligible c a b = false ∧ claimAmountFen c a b = none := by
  simp [claimAmountFen, feeEligible, h]

theorem art950_no_service_blocks_fee (c : TransitionCase) (a b : Nat)
    (h : c.actualService = false) :
    feeEligible c a b = false ∧ claimAmountFen c a b = none := by
  simp [claimAmountFen, feeEligible, h]

theorem art950_duty_independent (c : TransitionCase) (t : Nat) (s v : Bool) :
    dutyAt { c with actualService := s, breach949 := v } t = dutyAt c t := by
  rfl

theorem art950_amount_preserved (c : TransitionCase) (a b : Nat)
    (h : feeEligible c a b = true) :
    claimAmountFen c a b = c.assessedFeeFen := by
  simp [claimAmountFen, h]

theorem art950_ineligible_amount (c : TransitionCase) (a b : Nat)
    (h : feeEligible c a b = false) : claimAmountFen c a b = none := by
  simp [claimAmountFen, h]

private def sample : TransitionCase :=
  { termination := some 10, takeover := .newProvider 20,
    actualService := true, breach949 := false,
    assessedFeeFen := some 12345 }

theorem art950_temporal_examples :
    dutyAt sample 9 = false ∧ dutyAt sample 10 = true ∧
    dutyAt sample 19 = true ∧ dutyAt sample 20 = false ∧
    dutyAt sample 21 = false ∧
    feeEligible sample 10 20 = true ∧
    feeEligible sample 9 11 = false ∧
    feeEligible sample 19 21 = false ∧
    feeEligible sample 20 21 = false ∧
    feeEligible { sample with takeover := .selfManaged 20 } 10 20 = true ∧
    dutyAt { sample with takeover := .pending } 21 = true := by
  decide

theorem art950_single_change_examples :
    claimAmountFen sample 10 20 = some 12345 ∧
    dutyAt { sample with breach949 := true } 15 = true ∧
    claimAmountFen { sample with breach949 := true } 10 20 = none ∧
    dutyAt { sample with actualService := false } 15 = true ∧
    claimAmountFen { sample with actualService := false } 10 20 = none := by
  decide

theorem art950_abnormal_examples :
    feeEligible sample 15 15 = false ∧
    feeEligible sample 16 15 = false ∧
    feeEligible { sample with takeover := .newProvider 10 } 10 11 = false ∧
    feeEligible { sample with takeover := .newProvider 9 } 10 11 = false ∧
    feeEligible { sample with termination := none } 10 20 = false := by
  decide

theorem art950_amount_examples :
    feeEligible { sample with assessedFeeFen := none } 10 20 = true ∧
    claimAmountFen { sample with assessedFeeFen := none } 10 20 = none ∧
    claimAmountFen { sample with assessedFeeFen := some 0 } 10 20 = some 0 := by
  decide

end CnLaw.Semantics.PropertyTransition
