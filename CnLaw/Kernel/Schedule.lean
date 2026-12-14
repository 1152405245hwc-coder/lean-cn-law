import Init

/-!
# CnLaw.Kernel.Schedule — Generic Piecewise Schedule, Bracket & Cliff-Verification Kernel

Law-agnostic exact-integer kernel (`Nat` arithmetic, zero floats, zero external dependencies)
for the four recurring quantitative schedule structures in PRC statutory law:

1. **Progressive Marginal Bracket Schedules (`ProgressiveSchedule`)**:
   - Models arbitrary-length progressive marginal rate tables (`超额累进税率/费率表`) with exact
     rational rates `rateNum / den` (`0 < den`).
   - Proves universally by induction on bracket lists that:
     * derived quick-deduction evaluation (`quickEval`) coincides identically with marginal
       slice summation (`marginalSum`) for every `x : Nat` under exact boundary divisibility;
     * marginal tax/fee is globally monotone non-decreasing (`marginalSum_monotone`);
     * whenever all marginal rates satisfy `rateNum ≤ den` (`≤ 100%`), net take-home
       `x - marginalSum x` is **globally monotone non-decreasing** (`netAfterMarginal_monotone`),
       universally ruling out "earn more, take home less" cliffs.
2. **Arbitrary Quick-Deduction / Flat-Bracket Schedules (`QuickSchedule`)**:
   - Models schedules with caller-supplied quick deductions (including under-deducted tables such
     as annual one-time bonus separate taxation).
   - Proves universal sufficient conditions (`quickSchedule_underdeducted_cliff`) forcing an
     adjacent-unit net-income cliff `net (u + 1) < net u` at an under-deducted bracket boundary.
3. **Two-Regime Fixed-to-Multiple Fine Schedules (`FixedToMultipleFine`)**:
   - Models statutory penalty formulas of the form "below threshold `T`: fixed `[F_min, F_max]`;
     at/above `T`: `[m_min * x / D, m_max * x / D]`" (supporting both inclusive "以上" and strict
     "超过" thresholds).
   - Proves exact `↔` characterizations of monotonicity (`evalMin_monotone_iff`,
     `evalMax_monotone_iff`), exact inversion bands (`evalMax_inversion_band_iff`), boundary jump
     magnitudes, and bounded step growth under continuous threshold stitching
     (`evalMin_step_bounded_of_continuous`).
4. **Threshold-Coupled Dual-Cap Schedules (`CoupledDualCap`)**:
   - Models the coupled double-cap pattern where crossing a base threshold simultaneously clamps
     both the base and a multiplier/duration factor (e.g., Labor Contract Law Art. 47(2)).
   - Proves universal cliff occurrence at `baseCap → baseCap + 1` (`evalCoupled_cliff_at_cap`)
     and global two-variable monotonicity of both uncoupled-cap and total-cap patches.
5. **Interval Tier Partitions (`IntervalTier`)**:
   - Decidable open/closed interval membership with universal boundary-vacuum (`open_open_boundary_gap`),
     boundary-overlap (`closed_closed_boundary_overlap`), and unique-tier coverage
     (`complementary_tiers_unique_match`) theorems.
-/

namespace CnLaw.Schedule

/-! ## 1. Progressive Marginal Bracket Schedules (`超额累进分档表`) -/

/-- One bounded progressive bracket `(prev, upper]` with marginal rate `rateNum / den`. -/
structure BracketStep where
  upper : Nat
  rateNum : Nat
  deriving DecidableEq, Repr

/-- Arbitrary-length progressive marginal schedule with common positive denominator `den`,
ordered finite steps `steps`, and unbounded top bracket marginal rate `topRateNum / den`. -/
structure ProgressiveSchedule where
  den : Nat
  steps : List BracketStep
  topRateNum : Nat
  deriving DecidableEq, Repr

/-- Derived quick-deduction row for auditing against published statutory rate tables. -/
structure DerivedQuickRow where
  upper : Option Nat
  rateNum : Nat
  quickDeduction : Nat
  deriving DecidableEq, Repr

/-- Structural validity helper: strictly increasing upper bounds and non-decreasing rates. -/
def validSteps (prev prevRate : Nat) : List BracketStep → Nat → Bool
  | [], topRate => decide (prevRate ≤ topRate)
  | s :: rest, topRate =>
      decide (prev < s.upper) &&
      decide (prevRate ≤ s.rateNum) &&
      validSteps s.upper s.rateNum rest topRate

/-- A progressive schedule is structurally valid iff `0 < den`, upper bounds are strictly
increasing above `0`, and marginal rates are non-decreasing across all tiers. -/
def ProgressiveSchedule.valid (s : ProgressiveSchedule) : Bool :=
  decide (0 < s.den) && validSteps 0 0 s.steps s.topRateNum

/-- All marginal rates are bounded by `100%` (`rateNum ≤ den`), so marginal take-home is non-negative. -/
def ProgressiveSchedule.ratesBounded (s : ProgressiveSchedule) : Bool :=
  s.steps.all (fun st => decide (st.rateNum ≤ s.den)) && decide (s.topRateNum ≤ s.den)

/-- Marginal rate numerator active immediately above the current boundary. -/
def headRate (steps : List BracketStep) (topRate : Nat) : Nat :=
  match steps with
  | [] => topRate
  | s :: _ => s.rateNum

/-- Exact boundary divisibility helper: at every bracket cutoff `s.upper`, both the outgoing rate
and incoming rate divide evenly by `den` (holding automatically for yuan-denominated boundaries
in fen with `den = 100`). -/
def exactBoundariesAux (den : Nat) : List BracketStep → Nat → Bool
  | [], _ => true
  | s :: rest, topRate =>
      let nextRate := headRate rest topRate
      decide ((s.upper * s.rateNum) % den = 0) &&
      decide ((s.upper * nextRate) % den = 0) &&
      exactBoundariesAux den rest topRate

/-- Every bracket boundary produces an exact integer tax/fee at both adjacent marginal rates. -/
def ProgressiveSchedule.exactBoundaries (s : ProgressiveSchedule) : Bool :=
  exactBoundariesAux s.den s.steps s.topRateNum

/-- Recursive marginal slice summation starting from cumulative lower bound `prev`. -/
def marginalSumAux (den prev x : Nat) : List BracketStep → Nat → Nat
  | [], topRate => ((x - prev) * topRate) / den
  | s :: rest, topRate =>
      ((min x s.upper - prev) * s.rateNum) / den +
      marginalSumAux den s.upper x rest topRate

/-- Statutory marginal slice-sum evaluation of a progressive bracket schedule. -/
def ProgressiveSchedule.marginalSum (s : ProgressiveSchedule) (x : Nat) : Nat :=
  marginalSumAux s.den 0 x s.steps s.topRateNum

/-- Recursive quick-deduction evaluation tracking cumulative quick deduction `qd`. -/
def quickEvalAux (den qd x : Nat) : List BracketStep → Nat → Nat
  | [], topRate => (x * topRate) / den - qd
  | s :: rest, topRate =>
      if x ≤ s.upper then
        (x * s.rateNum) / den - qd
      else
        let nextRate := headRate rest topRate
        let nextQd := qd + (s.upper * (nextRate - s.rateNum)) / den
        quickEvalAux den nextQd x rest topRate

/-- Quick-deduction evaluation (`速算扣除法`) derived directly from bracket definitions. -/
def ProgressiveSchedule.quickEval (s : ProgressiveSchedule) (x : Nat) : Nat :=
  quickEvalAux s.den 0 x s.steps s.topRateNum

/-- Net take-home amount after applying a progressive marginal schedule. -/
def ProgressiveSchedule.netAfterMarginal (s : ProgressiveSchedule) (x : Nat) : Nat :=
  x - s.marginalSum x

/-- Net take-home amount after applying the derived quick-deduction formula. -/
def ProgressiveSchedule.netAfterQuick (s : ProgressiveSchedule) (x : Nat) : Nat :=
  x - s.quickEval x

/-- Derive the complete statutory quick-deduction table for inspection and regression checks. -/
def deriveQuickRowsAux (den qd : Nat) : List BracketStep → Nat → List DerivedQuickRow
  | [], topRate => [{ upper := none, rateNum := topRate, quickDeduction := qd }]
  | s :: rest, topRate =>
      let nextRate := match rest with
        | [] => topRate
        | n :: _ => n.rateNum
      let nextQd := qd + (s.upper * (nextRate - s.rateNum)) / den
      { upper := some s.upper, rateNum := s.rateNum, quickDeduction := qd } ::
        deriveQuickRowsAux den nextQd rest topRate

/-- Complete list of derived `(upper, rateNum, quickDeduction)` rows for `s`. -/
def ProgressiveSchedule.deriveQuickRows (s : ProgressiveSchedule) : List DerivedQuickRow :=
  deriveQuickRowsAux s.den 0 s.steps s.topRateNum

private theorem div_exact_add {a b d : Nat} (hd : 0 < d) (ha : a % d = 0) :
    (a + b) / d = a / d + b / d := by
  have hmul : d * (a / d) = a := by
    have h := Nat.div_add_mod a d
    rw [ha, Nat.add_zero] at h
    exact h
  have h := Nat.mul_add_div hd (a / d) b
  rwa [hmul] at h

private theorem div_mul_split {x p r d : Nat} (hd : 0 < d) (hpx : p ≤ x) (hdiv : (p * r) % d = 0) :
    (x * r) / d = (p * r) / d + ((x - p) * r) / d := by
  have hx : x * r = p * r + (x - p) * r := by
    have hsum : p + (x - p) = x := Nat.add_sub_of_le hpx
    have hmul := Nat.add_mul p (x - p) r
    rwa [hsum] at hmul
  rw [hx]
  exact div_exact_add hd hdiv

private theorem div_mul_rate_step {u r1 r2 d : Nat}
    (hd : 0 < d) (hr : r1 ≤ r2) (h1 : (u * r1) % d = 0) :
    (u * r1) / d + (u * (r2 - r1)) / d = (u * r2) / d := by
  have hsum : u * r1 + u * (r2 - r1) = u * r2 := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hr]
  rw [← div_exact_add hd h1, hsum]

private theorem marginalSumAux_zero_of_le (den prev x : Nat) (steps : List BracketStep) (topRate : Nat)
    (hvalid : validSteps prev 0 steps topRate = true) (hle : x ≤ prev) :
    marginalSumAux den prev x steps topRate = 0 := by
  induction steps generalizing prev with
  | nil =>
    simp only [marginalSumAux]
    have hsub : x - prev = 0 := Nat.sub_eq_zero_of_le hle
    simp [hsub]
  | cons s rest ih =>
    simp only [validSteps, Bool.and_eq_true, decide_eq_true_eq] at hvalid
    obtain ⟨⟨hpu, _⟩, hrest⟩ := hvalid
    have hvalid0 : validSteps s.upper 0 rest topRate = true := by
      cases rest with
      | nil => simp [validSteps]
      | cons n ns =>
        simp only [validSteps, Bool.and_eq_true, decide_eq_true_eq] at hrest ⊢
        exact ⟨⟨hrest.1.1, Nat.zero_le _⟩, hrest.2⟩
    have hmin : min x s.upper - prev = 0 := by omega
    simp only [marginalSumAux, hmin, Nat.zero_mul, Nat.zero_div, Nat.zero_add]
    exact ih s.upper hvalid0 (by omega)

private theorem validSteps_weaken_rate (prev r1 r2 : Nat) (steps : List BracketStep) (topRate : Nat)
    (hle : r1 ≤ r2) (h : validSteps prev r2 steps topRate = true) :
    validSteps prev r1 steps topRate = true := by
  cases steps with
  | nil =>
    simp only [validSteps, decide_eq_true_eq] at h ⊢
    omega
  | cons s rest =>
    simp only [validSteps, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨⟨h.1.1, Nat.le_trans hle h.1.2⟩, h.2⟩

private theorem quickEvalAux_eq_marginalSumAux
    (den prev qd cumTax x : Nat) (steps : List BracketStep) (topRate : Nat)
    (hden : 0 < den)
    (hpx : prev ≤ x)
    (hvalid : validSteps prev 0 steps topRate = true)
    (hexact : exactBoundariesAux den steps topRate = true)
    (hprevDiv : (prev * headRate steps topRate) % den = 0)
    (hinv : cumTax + qd = (prev * headRate steps topRate) / den) :
    quickEvalAux den qd x steps topRate = cumTax + marginalSumAux den prev x steps topRate := by
  induction steps generalizing prev qd cumTax with
  | nil =>
    simp only [quickEvalAux, marginalSumAux, headRate] at hprevDiv hinv ⊢
    rw [div_mul_split hden hpx hprevDiv, ← hinv, Nat.add_right_comm, Nat.add_sub_cancel]
  | cons s rest ih =>
    simp only [validSteps, Bool.and_eq_true, decide_eq_true_eq] at hvalid
    obtain ⟨⟨hpu, _⟩, hrestValid⟩ := hvalid
    simp only [exactBoundariesAux, Bool.and_eq_true, decide_eq_true_eq] at hexact
    obtain ⟨⟨hsDiv, hnextDiv⟩, hrestExact⟩ := hexact
    simp only [headRate] at hprevDiv hinv
    simp only [quickEvalAux, marginalSumAux]
    by_cases hxu : x ≤ s.upper
    · simp only [hxu, ↓reduceIte]
      have hrestValid0 := validSteps_weaken_rate s.upper 0 s.rateNum rest topRate (Nat.zero_le _) hrestValid
      have htail := marginalSumAux_zero_of_le den s.upper x rest topRate hrestValid0 hxu
      have hmin : min x s.upper = x := Nat.min_eq_left hxu
      rw [htail, hmin, Nat.add_zero, div_mul_split hden hpx hprevDiv, ← hinv,
        Nat.add_right_comm, Nat.add_sub_cancel]
    · simp only [hxu, ↓reduceIte]
      have hmin : min x s.upper = s.upper := Nat.min_eq_right (Nat.le_of_not_ge hxu)
      rw [hmin]
      have hrateLe : s.rateNum ≤ headRate rest topRate := by
        cases rest with
        | nil =>
          simp only [validSteps, decide_eq_true_eq] at hrestValid
          exact hrestValid
        | cons n ns =>
          simp only [validSteps, Bool.and_eq_true, decide_eq_true_eq] at hrestValid
          exact hrestValid.1.2
      have hrestValid0 := validSteps_weaken_rate s.upper 0 s.rateNum rest topRate (Nat.zero_le _) hrestValid
      have hsplitU := div_mul_split hden (Nat.le_of_lt hpu) hprevDiv
      have hstep := div_mul_rate_step hden hrateLe hsDiv
      have hinvNext :
          (cumTax + ((s.upper - prev) * s.rateNum) / den) +
            (qd + (s.upper * (headRate rest topRate - s.rateNum)) / den) =
          (s.upper * headRate rest topRate) / den := by
        omega
      have hrec := ih s.upper
        (qd + (s.upper * (headRate rest topRate - s.rateNum)) / den)
        (cumTax + ((s.upper - prev) * s.rateNum) / den)
        (by omega) hrestValid0 hrestExact hnextDiv hinvNext
      rw [hrec]
      omega

/-- **Universal Quick-Deduction Equivalence Theorem**: For ANY structurally valid progressive
bracket schedule with exact boundary divisibility, the derived quick-deduction formula
(`quickEval`) coincides identically with statutory marginal slice summation (`marginalSum`)
for every input `x : Nat`. -/
theorem ProgressiveSchedule.quickEval_eq_marginalSum (s : ProgressiveSchedule)
    (hv : s.valid = true) (he : s.exactBoundaries = true) (x : Nat) :
    s.quickEval x = s.marginalSum x := by
  unfold ProgressiveSchedule.valid at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨hden, hsteps⟩ := hv
  unfold ProgressiveSchedule.exactBoundaries at he
  unfold ProgressiveSchedule.quickEval ProgressiveSchedule.marginalSum
  have h := quickEvalAux_eq_marginalSumAux s.den 0 0 0 x s.steps s.topRateNum
    hden (Nat.zero_le x) hsteps he (by simp) (by simp)
  simpa using h

private theorem div_mul_le_diff {a b r d : Nat} (hd : 0 < d) (hab : a ≤ b) (hr : r ≤ d) :
    (b * r) / d ≤ (a * r) / d + (b - a) := by
  have hba : a + (b - a) = b := Nat.add_sub_of_le hab
  have hmul : b * r = a * r + (b - a) * r := by
    have h1 := Nat.add_mul a (b - a) r
    rwa [hba] at h1
  have hle : (b - a) * r ≤ (b - a) * d := Nat.mul_le_mul_left (b - a) hr
  have hdiv1 : (a * r + (b - a) * r) / d ≤ (a * r + (b - a) * d) / d :=
    Nat.div_le_div_right (Nat.add_le_add_left hle (a * r))
  have hdiv2 : (a * r + (b - a) * d) / d = (a * r) / d + (b - a) :=
    Nat.add_mul_div_right (a * r) (b - a) hd
  rw [hmul]
  omega

private theorem marginalSumAux_monotone (den prev x y : Nat)
    (steps : List BracketStep) (topRate : Nat) (hxy : x ≤ y) :
    marginalSumAux den prev x steps topRate ≤ marginalSumAux den prev y steps topRate := by
  induction steps generalizing prev with
  | nil =>
    simp only [marginalSumAux]
    exact Nat.div_le_div_right (Nat.mul_le_mul_right topRate (by omega))
  | cons s rest ih =>
    simp only [marginalSumAux]
    have hhead :
        ((min x s.upper - prev) * s.rateNum) / den ≤ ((min y s.upper - prev) * s.rateNum) / den :=
      Nat.div_le_div_right (Nat.mul_le_mul_right s.rateNum (by omega))
    exact Nat.add_le_add hhead (ih s.upper)

/-- **Universal Monotonicity of Progressive Tax/Fee**: For every progressive schedule and `x ≤ y`,
`s.marginalSum x ≤ s.marginalSum y`. -/
theorem ProgressiveSchedule.marginalSum_monotone (s : ProgressiveSchedule)
    {x y : Nat} (hxy : x ≤ y) :
    s.marginalSum x ≤ s.marginalSum y :=
  marginalSumAux_monotone s.den 0 x y s.steps s.topRateNum hxy

private theorem marginalSumAux_le_excess (den prev x : Nat)
    (steps : List BracketStep) (topRate : Nat)
    (hden : 0 < den)
    (hvalid : validSteps prev 0 steps topRate = true)
    (hbound : steps.all (fun st => decide (st.rateNum ≤ den)) = true ∧ topRate ≤ den) :
    marginalSumAux den prev x steps topRate ≤ x - prev := by
  induction steps generalizing prev with
  | nil =>
    simp only [marginalSumAux]
    have h := div_mul_le_diff hden (Nat.zero_le (x - prev)) hbound.2
    simpa using h
  | cons s rest ih =>
    simp only [validSteps, Bool.and_eq_true, decide_eq_true_eq] at hvalid
    obtain ⟨⟨hpu, _⟩, hrestValid⟩ := hvalid
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hbound
    obtain ⟨⟨hsBound, hrestBound⟩, htopBound⟩ := hbound
    have hrestValid0 := validSteps_weaken_rate s.upper 0 s.rateNum rest topRate (Nat.zero_le _) hrestValid
    have hhead : ((min x s.upper - prev) * s.rateNum) / den ≤ min x s.upper - prev := by
      have h := div_mul_le_diff hden (Nat.zero_le (min x s.upper - prev)) hsBound
      simpa using h
    have htail := ih s.upper hrestValid0 ⟨hrestBound, htopBound⟩
    simp only [marginalSumAux]
    omega

/-- When all marginal rates are `≤ 100%`, progressive tax/fee never exceeds the input `x`. -/
theorem ProgressiveSchedule.marginalSum_le_self (s : ProgressiveSchedule)
    (hv : s.valid = true) (hb : s.ratesBounded = true) (x : Nat) :
    s.marginalSum x ≤ x := by
  unfold ProgressiveSchedule.valid at hv
  unfold ProgressiveSchedule.ratesBounded at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv hb
  have h := marginalSumAux_le_excess s.den 0 x s.steps s.topRateNum hv.1 hv.2 hb
  simpa [ProgressiveSchedule.marginalSum] using h

private theorem marginalSumAux_diff_le (den prev x y : Nat)
    (steps : List BracketStep) (topRate : Nat)
    (hden : 0 < den)
    (hxy : x ≤ y)
    (hvalid : validSteps prev 0 steps topRate = true)
    (hbound : steps.all (fun st => decide (st.rateNum ≤ den)) = true ∧ topRate ≤ den) :
    marginalSumAux den prev y steps topRate ≤
      marginalSumAux den prev x steps topRate + ((y - prev) - (x - prev)) := by
  induction steps generalizing prev with
  | nil =>
    simp only [marginalSumAux]
    exact div_mul_le_diff hden (by omega) hbound.2
  | cons s rest ih =>
    simp only [validSteps, Bool.and_eq_true, decide_eq_true_eq] at hvalid
    obtain ⟨⟨hpu, _⟩, hrestValid⟩ := hvalid
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hbound
    obtain ⟨⟨hsBound, hrestBound⟩, htopBound⟩ := hbound
    have hrestValid0 := validSteps_weaken_rate s.upper 0 s.rateNum rest topRate (Nat.zero_le _) hrestValid
    have hhead := div_mul_le_diff hden (a := min x s.upper - prev) (b := min y s.upper - prev)
      (by omega) hsBound
    have htail := ih s.upper hrestValid0 ⟨hrestBound, htopBound⟩
    simp only [marginalSumAux]
    omega

/-- **Universal Zero-Cliff Theorem (Progressive Marginal Schedules)**:
For ANY valid progressive bracket schedule whose marginal rates do not exceed `100%`
(`ratesBounded = true`), net take-home `x - marginalSum x` is globally monotone non-decreasing:
earning more never reduces take-home pay. -/
theorem ProgressiveSchedule.netAfterMarginal_monotone (s : ProgressiveSchedule)
    (hv : s.valid = true) (hb : s.ratesBounded = true) {x y : Nat} (hxy : x ≤ y) :
    s.netAfterMarginal x ≤ s.netAfterMarginal y := by
  have hleX := s.marginalSum_le_self hv hb x
  have hleY := s.marginalSum_le_self hv hb y
  unfold ProgressiveSchedule.valid at hv
  unfold ProgressiveSchedule.ratesBounded at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv hb
  have hdiff := marginalSumAux_diff_le s.den 0 x y s.steps s.topRateNum hv.1 hxy hv.2 hb
  simp only [Nat.sub_zero] at hdiff
  unfold ProgressiveSchedule.netAfterMarginal ProgressiveSchedule.marginalSum at *
  omega

/-- Corollary: Under exact boundary divisibility, net take-home under the derived quick-deduction
formula is also globally cliff-free. -/
theorem ProgressiveSchedule.netAfterQuick_monotone (s : ProgressiveSchedule)
    (hv : s.valid = true) (hb : s.ratesBounded = true) (he : s.exactBoundaries = true)
    {x y : Nat} (hxy : x ≤ y) :
    s.netAfterQuick x ≤ s.netAfterQuick y := by
  unfold ProgressiveSchedule.netAfterQuick
  rw [s.quickEval_eq_marginalSum hv he x, s.quickEval_eq_marginalSum hv he y]
  exact s.netAfterMarginal_monotone hv hb hxy

/-! ## 2. Arbitrary Quick-Deduction / Flat-Bracket Schedules & Cliff Detection -/

/-- One finite tier of an arbitrary quick-deduction schedule (`≤ upper` pays `x * rateNum / den - quickDeduction`). -/
structure QuickTier where
  upper : Nat
  rateNum : Nat
  quickDeduction : Nat
  deriving DecidableEq, Repr

/-- Arbitrary quick-deduction schedule (may have mismatched/under-deducted quick deductions,
as in annual one-time bonus separate taxation). -/
structure QuickSchedule where
  den : Nat
  tiers : List QuickTier
  topRateNum : Nat
  topQuickDeduction : Nat
  deriving DecidableEq, Repr

/-- Evaluate tax/fee under an arbitrary quick-deduction schedule. -/
def QuickSchedule.evalAux (den x : Nat) : List QuickTier → Nat → Nat → Nat
  | [], topRate, topQd => (x * topRate) / den - topQd
  | t :: rest, topRate, topQd =>
      if x ≤ t.upper then (x * t.rateNum) / den - t.quickDeduction
      else evalAux den x rest topRate topQd

/-- Evaluate tax/fee under `s`. -/
def QuickSchedule.eval (s : QuickSchedule) (x : Nat) : Nat :=
  QuickSchedule.evalAux s.den x s.tiers s.topRateNum s.topQuickDeduction

/-- Net take-home amount after applying `s`. -/
def QuickSchedule.net (s : QuickSchedule) (x : Nat) : Nat :=
  x - s.eval x

/-- Generic non-monotonicity / cliff witness predicate for any scalar schedule `f`. -/
def HasCliff (f : Nat → Nat) (x y : Nat) : Prop :=
  x < y ∧ f y < f x

/-- Adjacent-unit cliff witness (`x → x + 1` strictly drops output). -/
def HasAdjacentCliff (f : Nat → Nat) (x : Nat) : Prop :=
  f (x + 1) < f x

theorem HasAdjacentCliff.toHasCliff {f : Nat → Nat} {x : Nat} (h : HasAdjacentCliff f x) :
    HasCliff f x (x + 1) :=
  ⟨Nat.lt_succ_self x, h⟩

/-- **Universal Under-Deduction Cliff Theorem**: Whenever crossing a tier boundary `u → u + 1`
jumps the tax/fee by strictly more than `1` unit (while tax does not exceed gross on either side),
net take-home `x - tax x` MUST drop strictly at `u + 1`. -/
theorem net_adjacent_cliff_of_tax_jump {tax : Nat → Nat} {u : Nat}
    (hle0 : tax u ≤ u) (hle1 : tax (u + 1) ≤ u + 1)
    (hjump : tax u + 1 < tax (u + 1)) :
    HasAdjacentCliff (fun x => x - tax x) u := by
  unfold HasAdjacentCliff
  dsimp only
  omega

/-- **Universal Formula for Under-Deducted Quick-Deduction Boundaries**:
If a schedule evaluates to `(u * r1) / d - q1` at boundary `u` and `((u + 1) * r2) / d - q2` at
`u + 1`, with exact boundary divisibility (`d ∣ u * r1`, `d ∣ u * r2`), `r1 ≤ r2`, and the
quick-deduction increment `q2 - q1` falls short of the continuous bracket step
`(u * (r2 - r1)) / d` by more than `1` unit, then a strict adjacent-unit net-income cliff
is mathematically unavoidable at `u → u + 1`. -/
theorem quick_underdeducted_boundary_cliff
    {d u r1 r2 q1 q2 : Nat}
    (hd : 0 < d) (hr : r1 ≤ r2)
    (hd1 : (u * r1) % d = 0)
    (hq1 : q1 ≤ (u * r1) / d)
    (hle0 : (u * r1) / d - q1 ≤ u)
    (hle1 : ((u + 1) * r2) / d - q2 ≤ u + 1)
    (hshort : q2 + 1 < q1 + (u * (r2 - r1)) / d) :
    (u + 1) - (((u + 1) * r2) / d - q2) < u - ((u * r1) / d - q1) := by
  have hstep : (u * r1) / d + (u * (r2 - r1)) / d = (u * r2) / d :=
    div_mul_rate_step hd hr hd1
  have hmono : (u * r2) / d ≤ ((u + 1) * r2) / d :=
    Nat.div_le_div_right (Nat.mul_le_mul_right r2 (Nat.le_succ u))
  omega

/-! ## 3. Two-Regime Fixed-to-Multiple Fine Schedules (`定额档 → 倍数档罚则`) -/

/-- Statutory two-regime penalty schedule:
- Below `cutoff`: fixed fine band `[fixedMin, fixedMax]`;
- At or above `cutoff`: proportional/multiple band `[multMinNum * x / multDen, multMaxNum * x / multDen]`.
`thresholdInclusive = true` corresponds to statutory "X 以上" (cutoff = `threshold`);
`thresholdInclusive = false` corresponds to statutory "超过 X" (cutoff = `threshold + 1`). -/
structure FixedToMultipleFine where
  threshold : Nat
  thresholdInclusive : Bool
  fixedMin : Nat
  fixedMax : Nat
  multMinNum : Nat
  multMaxNum : Nat
  multDen : Nat := 1
  deriving DecidableEq, Repr

/-- Exact first input governed by the multiple/proportional regime. -/
def FixedToMultipleFine.cutoff (f : FixedToMultipleFine) : Nat :=
  if f.thresholdInclusive then f.threshold else f.threshold + 1

/-- Statutory minimum fine at base amount `x`. -/
def FixedToMultipleFine.evalMin (f : FixedToMultipleFine) (x : Nat) : Nat :=
  if x < f.cutoff then f.fixedMin else (f.multMinNum * x) / f.multDen

/-- Statutory maximum fine at base amount `x`. -/
def FixedToMultipleFine.evalMax (f : FixedToMultipleFine) (x : Nat) : Nat :=
  if x < f.cutoff then f.fixedMax else (f.multMaxNum * x) / f.multDen

/-- Statutory fine range `(minFine, maxFine)` at base amount `x`. -/
def FixedToMultipleFine.evalRange (f : FixedToMultipleFine) (x : Nat) : Nat × Nat :=
  (f.evalMin x, f.evalMax x)

/-- Whenever `fixedMin ≤ fixedMax` and `multMinNum ≤ multMaxNum`, the fine band is non-empty
for every input `x`. -/
theorem FixedToMultipleFine.evalRange_nonempty (f : FixedToMultipleFine)
    (hfixed : f.fixedMin ≤ f.fixedMax) (hmult : f.multMinNum ≤ f.multMaxNum) (x : Nat) :
    f.evalMin x ≤ f.evalMax x := by
  unfold FixedToMultipleFine.evalMin FixedToMultipleFine.evalMax
  split
  · exact hfixed
  · exact Nat.div_le_div_right (Nat.mul_le_mul_right x hmult)

/-- **Exact Monotonicity Criterion for Fine Floors**:
When `0 < f.cutoff`, `evalMin` is globally monotone non-decreasing iff the fixed floor does not
exceed the multiple floor at `f.cutoff`. -/
theorem FixedToMultipleFine.evalMin_monotone_iff (f : FixedToMultipleFine) (hc : 0 < f.cutoff) :
    (∀ a b, a ≤ b → f.evalMin a ≤ f.evalMin b) ↔
      f.fixedMin ≤ (f.multMinNum * f.cutoff) / f.multDen := by
  constructor
  · intro hmono
    have h := hmono (f.cutoff - 1) f.cutoff (by omega)
    unfold FixedToMultipleFine.evalMin at h
    have hlt : f.cutoff - 1 < f.cutoff := by omega
    have hge : ¬ f.cutoff < f.cutoff := Nat.lt_irrefl _
    simp only [hlt, ↓reduceIte, hge] at h
    exact h
  · intro hstitch a b hab
    unfold FixedToMultipleFine.evalMin
    by_cases ha : a < f.cutoff <;> by_cases hb : b < f.cutoff
    · simp [ha, hb]
    · simp only [ha, hb, ↓reduceIte]
      have hcb : f.cutoff ≤ b := Nat.le_of_not_lt hb
      exact Nat.le_trans hstitch (Nat.div_le_div_right (Nat.mul_le_mul_left f.multMinNum hcb))
    · omega
    · simp only [ha, hb, ↓reduceIte]
      exact Nat.div_le_div_right (Nat.mul_le_mul_left f.multMinNum hab)

/-- **Exact Monotonicity Criterion for Fine Ceilings**:
When `0 < f.cutoff`, `evalMax` is globally monotone non-decreasing iff the fixed ceiling does not
exceed the multiple ceiling at `f.cutoff`. -/
theorem FixedToMultipleFine.evalMax_monotone_iff (f : FixedToMultipleFine) (hc : 0 < f.cutoff) :
    (∀ a b, a ≤ b → f.evalMax a ≤ f.evalMax b) ↔
      f.fixedMax ≤ (f.multMaxNum * f.cutoff) / f.multDen := by
  constructor
  · intro hmono
    have h := hmono (f.cutoff - 1) f.cutoff (by omega)
    unfold FixedToMultipleFine.evalMax at h
    have hlt : f.cutoff - 1 < f.cutoff := by omega
    have hge : ¬ f.cutoff < f.cutoff := Nat.lt_irrefl _
    simp only [hlt, ↓reduceIte, hge] at h
    exact h
  · intro hstitch a b hab
    unfold FixedToMultipleFine.evalMax
    by_cases ha : a < f.cutoff <;> by_cases hb : b < f.cutoff
    · simp [ha, hb]
    · simp only [ha, hb, ↓reduceIte]
      have hcb : f.cutoff ≤ b := Nat.le_of_not_lt hb
      exact Nat.le_trans hstitch (Nat.div_le_div_right (Nat.mul_le_mul_left f.multMaxNum hcb))
    · omega
    · simp only [ha, hb, ↓reduceIte]
      exact Nat.div_le_div_right (Nat.mul_le_mul_left f.multMaxNum hab)

/-- **Exact Inversion-Band Characterization (Fine Ceilings)**:
For any ordered pair `a ≤ b`, the maximum fine strictly drops (`evalMax b < evalMax a`) if and
only if `a` lies in the fixed band (`a < cutoff`) and `b` lies in the multiple band
(`cutoff ≤ b`) with `(multMaxNum * b) / multDen < fixedMax`. -/
theorem FixedToMultipleFine.evalMax_inversion_band_iff (f : FixedToMultipleFine)
    {a b : Nat} (hab : a ≤ b) :
    f.evalMax b < f.evalMax a ↔
      a < f.cutoff ∧ f.cutoff ≤ b ∧ (f.multMaxNum * b) / f.multDen < f.fixedMax := by
  unfold FixedToMultipleFine.evalMax
  by_cases ha : a < f.cutoff <;> by_cases hb : b < f.cutoff
  · simp only [ha, hb, ↓reduceIte, Nat.lt_irrefl, false_iff, not_and]
    intro _ hcb
    omega
  · have hcb : f.cutoff ≤ b := Nat.le_of_not_lt hb
    simp [ha, hb, hcb]
  · omega
  · have hmono : (f.multMaxNum * a) / f.multDen ≤ (f.multMaxNum * b) / f.multDen :=
      Nat.div_le_div_right (Nat.mul_le_mul_left f.multMaxNum hab)
    simp only [ha, hb, ↓reduceIte, false_and, iff_false]
    omega

/-- **Exact Inversion-Band Characterization (Fine Floors)**:
Symmetric characterization for minimum-fine inversions. -/
theorem FixedToMultipleFine.evalMin_inversion_band_iff (f : FixedToMultipleFine)
    {a b : Nat} (hab : a ≤ b) :
    f.evalMin b < f.evalMin a ↔
      a < f.cutoff ∧ f.cutoff ≤ b ∧ (f.multMinNum * b) / f.multDen < f.fixedMin := by
  unfold FixedToMultipleFine.evalMin
  by_cases ha : a < f.cutoff <;> by_cases hb : b < f.cutoff
  · simp only [ha, hb, ↓reduceIte, Nat.lt_irrefl, false_iff, not_and]
    intro _ hcb
    omega
  · have hcb : f.cutoff ≤ b := Nat.le_of_not_lt hb
    simp [ha, hb, hcb]
  · omega
  · have hmono : (f.multMinNum * a) / f.multDen ≤ (f.multMinNum * b) / f.multDen :=
      Nat.div_le_div_right (Nat.mul_le_mul_left f.multMinNum hab)
    simp only [ha, hb, ↓reduceIte, false_and, iff_false]
    omega

/-- Exact single-unit floor jump at the regime boundary `cutoff - 1 → cutoff`. -/
theorem FixedToMultipleFine.evalMin_jump_at_cutoff (f : FixedToMultipleFine) (hc : 0 < f.cutoff) :
    f.evalMin f.cutoff - f.evalMin (f.cutoff - 1) =
      (f.multMinNum * f.cutoff) / f.multDen - f.fixedMin := by
  unfold FixedToMultipleFine.evalMin
  have hlt : f.cutoff - 1 < f.cutoff := by omega
  have hge : ¬ f.cutoff < f.cutoff := Nat.lt_irrefl _
  simp [hlt, hge]

/-- **Continuous Stitching Theorem (No-Jump Patch)**:
When `multDen = 1` and the fixed floor equals `multMinNum * cutoff` at the boundary, `evalMin`
is globally monotone AND every single-unit increment `x → x + 1` increases the minimum fine by
at most `multMinNum` (completely eliminating boundary jump cliffs). -/
theorem FixedToMultipleFine.evalMin_step_bounded_of_continuous (f : FixedToMultipleFine)
    (hden : f.multDen = 1) (hstitch : f.fixedMin = f.multMinNum * f.cutoff) (x : Nat) :
    f.evalMin x ≤ f.evalMin (x + 1) ∧ f.evalMin (x + 1) ≤ f.evalMin x + f.multMinNum := by
  unfold FixedToMultipleFine.evalMin
  rw [hden]
  simp only [Nat.div_one]
  by_cases hx : x < f.cutoff <;> by_cases hx1 : x + 1 < f.cutoff
  · simp only [hx, hx1, ↓reduceIte]
    exact ⟨Nat.le_refl _, Nat.le_add_right _ _⟩
  · simp only [hx, hx1, ↓reduceIte]
    have heq : x + 1 = f.cutoff := by omega
    rw [heq, hstitch]
    exact ⟨Nat.le_refl _, Nat.le_add_right _ _⟩
  · omega
  · simp only [hx, hx1, ↓reduceIte]
    rw [Nat.mul_add, Nat.mul_one]
    exact ⟨Nat.le_add_right _ _, Nat.le_refl _⟩

/-- Symmetric continuous-stitching theorem for `evalMax` (`multDen = 1`, `fixedMax = multMaxNum * cutoff`). -/
theorem FixedToMultipleFine.evalMax_step_bounded_of_continuous (f : FixedToMultipleFine)
    (hden : f.multDen = 1) (hstitch : f.fixedMax = f.multMaxNum * f.cutoff) (x : Nat) :
    f.evalMax x ≤ f.evalMax (x + 1) ∧ f.evalMax (x + 1) ≤ f.evalMax x + f.multMaxNum := by
  unfold FixedToMultipleFine.evalMax
  rw [hden]
  simp only [Nat.div_one]
  by_cases hx : x < f.cutoff <;> by_cases hx1 : x + 1 < f.cutoff
  · simp only [hx, hx1, ↓reduceIte]
    exact ⟨Nat.le_refl _, Nat.le_add_right _ _⟩
  · simp only [hx, hx1, ↓reduceIte]
    have heq : x + 1 = f.cutoff := by omega
    rw [heq, hstitch]
    exact ⟨Nat.le_refl _, Nat.le_add_right _ _⟩
  · omega
  · simp only [hx, hx1, ↓reduceIte]
    rw [Nat.mul_add, Nat.mul_one]
    exact ⟨Nat.le_add_right _ _, Nat.le_refl _⟩

/-! ## 4. Threshold-Coupled Dual-Cap Schedules (`双封顶耦合触发`) -/

/-- Threshold-coupled double-cap formula:
- When `base ≤ baseCap`: pays `(factor * base) / scaleDen` (uncapped `factor`);
- When `base > baseCap`: simultaneously caps `base` at `baseCap` AND caps `factor` at `factorCap`. -/
structure CoupledDualCap where
  baseCap : Nat
  factorCap : Nat
  scaleDen : Nat := 1
  deriving DecidableEq, Repr

/-- Coupled dual-cap evaluation (cliff-prone when `factor > factorCap`). -/
def CoupledDualCap.evalCoupled (c : CoupledDualCap) (factor base : Nat) : Nat :=
  if base ≤ c.baseCap then
    (factor * base) / c.scaleDen
  else
    (min factor c.factorCap * c.baseCap) / c.scaleDen

/-- Uncoupled base-cap patch: caps `base` at `baseCap` continuously without truncating `factor`. -/
def CoupledDualCap.evalUncoupled (c : CoupledDualCap) (factor base : Nat) : Nat :=
  (factor * min base c.baseCap) / c.scaleDen

/-- Total-cap patch: applies both the continuous base cap and a continuous total ceiling
`(factorCap * baseCap) / scaleDen`, preserving fiscal ceiling without any downward cliff. -/
def CoupledDualCap.evalTotalCap (c : CoupledDualCap) (factor base : Nat) : Nat :=
  min (c.evalUncoupled factor base) ((c.factorCap * c.baseCap) / c.scaleDen)

/-- When `factor ≤ factorCap`, the coupled formula is monotone non-decreasing in `base`. -/
theorem CoupledDualCap.evalCoupled_monotone_of_factor_le (c : CoupledDualCap)
    {factor b1 b2 : Nat} (hf : factor ≤ c.factorCap) (hb : b1 ≤ b2) :
    c.evalCoupled factor b1 ≤ c.evalCoupled factor b2 := by
  unfold CoupledDualCap.evalCoupled
  have hmin : min factor c.factorCap = factor := Nat.min_eq_left hf
  split
  · split
    · exact Nat.div_le_div_right (Nat.mul_le_mul_left factor hb)
    · next h1 _ =>
      rw [hmin]
      exact Nat.div_le_div_right (Nat.mul_le_mul_left factor h1)
  · split
    · omega
    · exact Nat.le_refl _

/-- **Universal Coupled Dual-Cap Cliff Theorem**:
Whenever `factor > factorCap` and the unscaled drop `(factor - factorCap) * baseCap` is at least
`scaleDen`, stepping `baseCap → baseCap + 1` strictly decreases the payout. -/
theorem CoupledDualCap.evalCoupled_cliff_at_cap (c : CoupledDualCap)
    {factor : Nat} (hd : 0 < c.scaleDen) (hf : c.factorCap < factor)
    (hdrop : c.scaleDen ≤ (factor - c.factorCap) * c.baseCap) :
    HasAdjacentCliff (c.evalCoupled factor) c.baseCap := by
  unfold HasAdjacentCliff CoupledDualCap.evalCoupled
  have h1 : c.baseCap ≤ c.baseCap := Nat.le_refl _
  have h2 : ¬ c.baseCap + 1 ≤ c.baseCap := by omega
  have hmin : min factor c.factorCap = c.factorCap := Nat.min_eq_right (Nat.le_of_lt hf)
  simp only [h1, ↓reduceIte, h2, hmin]
  have hmul : c.factorCap * c.baseCap + c.scaleDen ≤ factor * c.baseCap := by
    have hsplit : c.factorCap * c.baseCap + (factor - c.factorCap) * c.baseCap = factor * c.baseCap := by
      rw [← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt hf)]
    omega
  have hdiv :
      (c.factorCap * c.baseCap + c.scaleDen) / c.scaleDen ≤ (factor * c.baseCap) / c.scaleDen :=
    Nat.div_le_div_right hmul
  have hsucc :
      (c.factorCap * c.baseCap + c.scaleDen) / c.scaleDen =
        (c.factorCap * c.baseCap) / c.scaleDen + 1 := by
    simpa [Nat.one_mul] using Nat.add_mul_div_right (c.factorCap * c.baseCap) 1 hd
  omega

/-- Uncoupled base-cap patch is globally monotone in `base`. -/
theorem CoupledDualCap.evalUncoupled_monotone_base (c : CoupledDualCap)
    (factor : Nat) {b1 b2 : Nat} (hb : b1 ≤ b2) :
    c.evalUncoupled factor b1 ≤ c.evalUncoupled factor b2 := by
  unfold CoupledDualCap.evalUncoupled
  exact Nat.div_le_div_right (Nat.mul_le_mul_left factor (by omega))

/-- Uncoupled base-cap patch is globally monotone in `factor`. -/
theorem CoupledDualCap.evalUncoupled_monotone_factor (c : CoupledDualCap)
    {f1 f2 : Nat} (base : Nat) (hf : f1 ≤ f2) :
    c.evalUncoupled f1 base ≤ c.evalUncoupled f2 base := by
  unfold CoupledDualCap.evalUncoupled
  exact Nat.div_le_div_right (Nat.mul_le_mul_right (min base c.baseCap) hf)

/-- Total-cap patch is globally monotone in both `base` and `factor`, and never exceeds the
statutory total ceiling `(factorCap * baseCap) / scaleDen`. -/
theorem CoupledDualCap.evalTotalCap_monotone_and_bounded (c : CoupledDualCap)
    {f1 f2 b1 b2 : Nat} (hf : f1 ≤ f2) (hb : b1 ≤ b2) :
    c.evalTotalCap f1 b1 ≤ c.evalTotalCap f2 b2 ∧
    c.evalTotalCap f2 b2 ≤ (c.factorCap * c.baseCap) / c.scaleDen := by
  have h1 := c.evalUncoupled_monotone_factor b1 hf
  have h2 := c.evalUncoupled_monotone_base f2 hb
  unfold CoupledDualCap.evalTotalCap
  omega

/-! ## 5. Interval Tier Partitions — Vacuum (Gap) & Overlap Verification -/

/-- A numeric tier interval with explicit lower/upper endpoint inclusivity (`以上`/`超过`/`以下`/`不满`). -/
structure IntervalTier where
  lo : Nat
  loInclusive : Bool
  hi : Option Nat
  hiInclusive : Bool
  deriving DecidableEq, Repr

/-- Exact decidable membership of `x : Nat` in `t`. -/
def IntervalTier.contains (t : IntervalTier) (x : Nat) : Bool :=
  let loOk := if t.loInclusive then decide (t.lo ≤ x) else decide (t.lo < x)
  let hiOk := match t.hi with
    | none => true
    | some u => if t.hiInclusive then decide (x ≤ u) else decide (x < u)
  loOk && hiOk

/-- Adjacent open/open boundary (`< b` followed by `> b`) leaves an exact vacuum at `b`. -/
theorem open_open_boundary_gap (t1 t2 : IntervalTier) (b : Nat)
    (h1 : t1.hi = some b) (hi1 : t1.hiInclusive = false)
    (h2 : t2.lo = b) (lo2 : t2.loInclusive = false) :
    t1.contains b = false ∧ t2.contains b = false := by
  unfold IntervalTier.contains
  simp [h1, hi1, h2, lo2]

/-- Adjacent closed/closed boundary (`≤ b` followed by `≥ b`) creates an exact overlap at `b`. -/
theorem closed_closed_boundary_overlap (t1 t2 : IntervalTier) (b : Nat)
    (hlo1 : if t1.loInclusive then t1.lo ≤ b else t1.lo < b)
    (h1 : t1.hi = some b) (hi1 : t1.hiInclusive = true)
    (h2 : t2.lo = b) (lo2 : t2.loInclusive = true)
    (hhi2 : (match t2.hi with | none => true | some u => if t2.hiInclusive then decide (b ≤ u) else decide (b < u)) = true) :
    t1.contains b = true ∧ t2.contains b = true := by
  unfold IntervalTier.contains
  constructor
  · simp only [h1, hi1, ↓reduceIte, Nat.le_refl, decide_true, Bool.and_true]
    cases hinc : t1.loInclusive <;> simp [hinc] at hlo1 ⊢ <;> omega
  · simp only [h2, lo2, ↓reduceIte, Nat.le_refl, decide_true, Bool.true_and]
    exact hhi2

/-- Predicate checking that a list of interval tiers forms a complementary, non-empty, exhaustive
partition of `[start, ∞)` (with `startIncl` indicating whether `start` itself is included). -/
def isComplementaryPartitionFrom (start : Nat) (startIncl : Bool) : List IntervalTier → Bool
  | [] => false
  | [t] =>
      decide (t.lo = start) &&
      decide (t.loInclusive = startIncl) &&
      t.hi.isNone
  | t :: rest =>
      match t.hi with
      | none => false
      | some u =>
          decide (t.lo = start) &&
          decide (t.loInclusive = startIncl) &&
          decide (start < u || (start == u && startIncl && t.hiInclusive)) &&
          isComplementaryPartitionFrom u (!t.hiInclusive) rest

private theorem filter_cons_length {α : Type} (p : α → Bool) (a : α) (xs : List α) :
    ((a :: xs).filter p).length = (if p a then 1 else 0) + (xs.filter p).length := by
  cases h : p a <;> simp [List.filter, h, Nat.add_comm]

private theorem complementaryPartition_count (start : Nat) (startIncl : Bool)
    (tiers : List IntervalTier) (x : Nat)
    (hp : isComplementaryPartitionFrom start startIncl tiers = true) :
    (tiers.filter (fun t => t.contains x)).length =
      if (if startIncl then decide (start ≤ x) else decide (start < x)) then 1 else 0 := by
  induction tiers generalizing start startIncl with
  | nil => simp [isComplementaryPartitionFrom] at hp
  | cons t rest ih =>
    cases rest with
    | nil =>
      simp only [isComplementaryPartitionFrom, Bool.and_eq_true, decide_eq_true_eq] at hp
      obtain ⟨⟨hlo, hinc⟩, hhi⟩ := hp
      cases hth : t.hi with
      | some _ => simp [hth] at hhi
      | none =>
        rw [filter_cons_length]
        simp only [List.filter, List.length_nil, Nat.add_zero, IntervalTier.contains,
          hlo, hinc, hth, Bool.and_true]
    | cons t2 rest2 =>
      simp only [isComplementaryPartitionFrom] at hp
      cases hth : t.hi with
      | none => simp [hth] at hp
      | some u =>
        simp only [hth, Bool.and_eq_true, decide_eq_true_eq] at hp
        obtain ⟨⟨⟨hlo, hinc⟩, hord⟩, hrest⟩ := hp
        have hih := ih u (!t.hiInclusive) hrest
        rw [filter_cons_length, hih]
        have hhead : t.contains x =
            ((if startIncl then decide (start ≤ x) else decide (start < x)) &&
             (if t.hiInclusive then decide (x ≤ u) else decide (x < u))) := by
          unfold IntervalTier.contains
          simp [hlo, hinc, hth]
        rw [hhead]
        cases hti : t.hiInclusive <;> cases hsi : startIncl
        · simp only [hti, hsi, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hord ⊢
          have hlt : start < u := by simpa using hord
          by_cases h1 : start < x <;> by_cases h2 : x < u <;>
            by_cases h3 : u ≤ x <;> simp [h1, h2, h3] <;> omega
        · simp only [hti, hsi, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hord ⊢
          have hlt : start < u := by simpa using hord
          by_cases h1 : start ≤ x <;> by_cases h2 : x < u <;>
            by_cases h3 : u ≤ x <;> simp [h1, h2, h3] <;> omega
        · simp only [hti, hsi, Bool.false_eq_true, ↓reduceIte, Bool.not_true] at hord ⊢
          have hlt : start < u := by simpa using hord
          by_cases h1 : start < x <;> by_cases h2 : x ≤ u <;>
            by_cases h3 : u < x <;> simp [h1, h2, h3] <;> omega
        · simp only [hti, hsi, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at hord ⊢
          have hle : start ≤ u := by
            simp only [Bool.and_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hord
            omega
          by_cases h1 : start ≤ x <;> by_cases h2 : x ≤ u <;>
            by_cases h3 : u < x <;> simp [h1, h2, h3] <;> omega

/-- **Universal Exact-Partition Theorem**:
If `tiers` satisfies `isComplementaryPartitionFrom 0 true tiers = true`, then every `x : Nat`
belongs to **exactly one** tier (zero gaps and zero overlaps across all of `Nat`). -/
theorem complementary_tiers_unique_match (tiers : List IntervalTier)
    (hp : isComplementaryPartitionFrom 0 true tiers = true) (x : Nat) :
    (tiers.filter (fun t => t.contains x)).length = 1 := by
  have h := complementaryPartition_count 0 true tiers x hp
  simpa using h

end CnLaw.Schedule
