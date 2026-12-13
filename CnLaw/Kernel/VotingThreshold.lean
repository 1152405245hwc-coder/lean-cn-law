import Init.Omega

/-!
# CnLaw.Kernel.VotingThreshold

Law-agnostic pure-Lean-4.36.0 kernel for statutory quorum checks, majority/supermajority
voting thresholds, denominator exclusions (recusal/forfeiture), dual-metric and multi-class
collective consensus, and integer solvability of differential-election candidate excess ratios.

Design invariants (matching `CnLaw/Kernel/TimePeriod.lean` and `CnLaw/Kernel/Allocation.lean`):
1. **Zero integer-division truncation**: every ratio threshold (`> a/b` or `≥ a/b`) is evaluated
   by exact cross-multiplication (`a * base < b * count` or `a * base ≤ b * count`), with proven
   exact equivalence to integer ceiling thresholds `minRequired`;
2. **Fail-closed validation**: zero denominators, out-of-range counts (`yes > present`,
   `present > eligibleTotal`, `excluded > total`), or invalid threshold fractions (`den = 0`,
   `num > den`, or `.strictlyMore` with `num ≥ den`) return `none` rather than silently
   passing or defaulting to `false`;
3. **Explicit denominator relativity**: distinguishes total-eligible base (全体基数),
   present-eligible base (出席基数), and statutory exclusions (回避/失权扣减), proving exact
   dominance, monotonicity, and total-vs-present divergence windows;
4. **Universal differential-election ratio solvability**: proves exact necessary and sufficient
   integer solvability (`minExcess ≤ maxExcess`) for any candidate-excess ratio band
   `[loNum/loDen, hiNum/hiDen]`, including the universal unsolvability theorem when the upper
   ratio yields `< 1` candidate (`hiNum * seats < hiDen`).

All proofs compile in pure Lean 4.36.0 with zero Mathlib, zero `sorry`, zero `admit`,
zero `native_decide`, zero custom axioms, and zero `set_option maxRecDepth`.
-/

namespace CnLaw.VotingThreshold

/-! ## 1. Exact Cross-Multiplied Ratio Thresholds -/

/-- Strict (`>`, 不含本数: "过半数"/"超过") vs. inclusive (`≥`, 含本数: "以上"/"不少于"/"达到"). -/
inductive ThresholdKind where
  | atLeast
  | strictlyMore
  deriving DecidableEq, Repr, Inhabited

/-- Exact rational threshold `num / den` with strict or inclusive boundary. -/
structure RatioThreshold where
  num : Nat
  den : Nat
  kind : ThresholdKind
  deriving DecidableEq, Repr

/-- A ratio threshold is well-formed when `den > 0` and `num ≤ den`
(and if `.strictlyMore`, `num < den` so that achieving `count ≤ base` is possible). -/
def RatioThreshold.valid (t : RatioThreshold) : Bool :=
  match t.kind with
  | .atLeast => decide (0 < t.den ∧ t.num ≤ t.den)
  | .strictlyMore => decide (0 < t.den ∧ t.num < t.den)

/-- Exact cross-multiplication test: whether `count / base` satisfies `t`.
- `.atLeast`: `num * base ≤ den * count`
- `.strictlyMore`: `num * base < den * count` -/
def RatioThreshold.meets (t : RatioThreshold) (count base : Nat) : Bool :=
  match t.kind with
  | .atLeast => decide (t.num * base ≤ t.den * count)
  | .strictlyMore => decide (t.num * base < t.den * count)

/-- Exact minimum integer `count` required to satisfy `t` against `base` (for `0 < t.den`):
- `.atLeast`: `⌈(num * base) / den⌉ = (num * base + den - 1) / den`
- `.strictlyMore`: `⌊(num * base) / den⌋ + 1 = (num * base) / den + 1` -/
def RatioThreshold.minRequired (t : RatioThreshold) (base : Nat) : Nat :=
  match t.kind with
  | .atLeast => (t.num * base + t.den - 1) / t.den
  | .strictlyMore => (t.num * base) / t.den + 1

/-! ### Canonical Law-Agnostic Statutory Ratio Presets -/

/-- Strict majority `> 1/2` ("过半数": `base < 2 * count`). -/
def strictHalf : RatioThreshold := ⟨1, 2, .strictlyMore⟩

/-- Inclusive half `≥ 1/2` ("二分之一以上": `base ≤ 2 * count`). -/
def atLeastHalf : RatioThreshold := ⟨1, 2, .atLeast⟩

/-- Inclusive quarter `≥ 1/4` ("四分之一以上": `base ≤ 4 * count`). -/
def atLeastQuarter : RatioThreshold := ⟨1, 4, .atLeast⟩

/-- Inclusive third `≥ 1/3` ("三分之一以上": `base ≤ 3 * count`). -/
def atLeastThird : RatioThreshold := ⟨1, 3, .atLeast⟩

/-- Inclusive tenth `≥ 1/10` ("十分之一以上": `base ≤ 10 * count`). -/
def atLeastTenth : RatioThreshold := ⟨1, 10, .atLeast⟩

/-- Inclusive two-thirds `≥ 2/3` ("三分之二以上": `2 * base ≤ 3 * count`). -/
def atLeastTwoThirds : RatioThreshold := ⟨2, 3, .atLeast⟩

/-- Inclusive three-quarters `≥ 3/4` ("四分之三以上": `3 * base ≤ 4 * count`). -/
def atLeastThreeQuarters : RatioThreshold := ⟨3, 4, .atLeast⟩

/-- Unanimity `≥ 1/1` ("一致同意": `base ≤ count`). -/
def unanimity : RatioThreshold := ⟨1, 1, .atLeast⟩

/-! ### Universal Ratio Threshold Theorems -/

private theorem ceil_div_le_iff {a b c : Nat} (hb : 0 < b) :
    (a + b - 1) / b ≤ c ↔ a ≤ b * c := by
  have hq := Nat.div_add_mod (a + b - 1) b
  have hm := Nat.mod_lt (a + b - 1) hb
  constructor
  · intro h
    have hmul : b * ((a + b - 1) / b) ≤ b * c := Nat.mul_le_mul_left b h
    omega
  · intro h
    by_cases hle : (a + b - 1) / b ≤ c
    · exact hle
    · have hge : c + 1 ≤ (a + b - 1) / b := by omega
      have hmul : b * (c + 1) ≤ b * ((a + b - 1) / b) := Nat.mul_le_mul_left b hge
      have hsucc : b * (c + 1) = b * c + b := Nat.mul_succ b c
      omega

private theorem floor_div_succ_le_iff {a b c : Nat} (hb : 0 < b) :
    a / b + 1 ≤ c ↔ a < b * c := by
  have hq := Nat.div_add_mod a b
  have hm := Nat.mod_lt a hb
  constructor
  · intro h
    have hmul : b * (a / b + 1) ≤ b * c := Nat.mul_le_mul_left b h
    have hsucc : b * (a / b + 1) = b * (a / b) + b := Nat.mul_succ b (a / b)
    omega
  · intro h
    by_cases hle : a / b + 1 ≤ c
    · exact hle
    · have hge : c ≤ a / b := by omega
      have hmul : b * c ≤ b * (a / b) := Nat.mul_le_mul_left b hge
      omega

/-- Exact equivalence between cross-multiplication `t.meets count base` and
integer minimum-count requirement `t.minRequired base ≤ count`. -/
theorem meets_iff_ge_minRequired (t : RatioThreshold) (count base : Nat)
    (hden : 0 < t.den) :
    t.meets count base = true ↔ t.minRequired base ≤ count := by
  cases hk : t.kind with
  | atLeast =>
    simp only [RatioThreshold.meets, RatioThreshold.minRequired, hk, decide_eq_true_eq]
    exact (ceil_div_le_iff hden).symm
  | strictlyMore =>
    simp only [RatioThreshold.meets, RatioThreshold.minRequired, hk, decide_eq_true_eq]
    exact (floor_div_succ_le_iff hden).symm

/-- Increasing the approving/participating count never breaks a satisfied threshold. -/
theorem meets_monotone_count (t : RatioThreshold) {c₁ c₂ base : Nat}
    (hle : c₁ ≤ c₂) (hm : t.meets c₁ base = true) :
    t.meets c₂ base = true := by
  have hmul : t.den * c₁ ≤ t.den * c₂ := Nat.mul_le_mul_left t.den hle
  cases hk : t.kind with
  | atLeast =>
    simp only [RatioThreshold.meets, hk, decide_eq_true_eq] at hm ⊢
    omega
  | strictlyMore =>
    simp only [RatioThreshold.meets, hk, decide_eq_true_eq] at hm ⊢
    omega

/-- Shrinking the denominator base (e.g. via recusal or forfeiture exclusion) never breaks
a satisfied threshold when `count` is held fixed. -/
theorem meets_antitone_base (t : RatioThreshold) {count b₁ b₂ : Nat}
    (hle : b₁ ≤ b₂) (hm : t.meets count b₂ = true) :
    t.meets count b₁ = true := by
  have hmul : t.num * b₁ ≤ t.num * b₂ := Nat.mul_le_mul_left t.num hle
  cases hk : t.kind with
  | atLeast =>
    simp only [RatioThreshold.meets, hk, decide_eq_true_eq] at hm ⊢
    omega
  | strictlyMore =>
    simp only [RatioThreshold.meets, hk, decide_eq_true_eq] at hm ⊢
    omega

/-- Any positive numerator against a positive base requires at least one supporting vote. -/
theorem meets_requires_positive_count (t : RatioThreshold) {count base : Nat}
    (hnum : 0 < t.num) (hbase : 0 < base) (hm : t.meets count base = true) :
    0 < count := by
  have hpos : 0 < t.num * base := Nat.mul_pos hnum hbase
  cases count with
  | zero =>
    cases hk : t.kind with
    | atLeast =>
      simp only [RatioThreshold.meets, hk, decide_eq_true_eq, Nat.mul_zero] at hm
      omega
    | strictlyMore =>
      simp only [RatioThreshold.meets, hk, decide_eq_true_eq, Nat.mul_zero] at hm
      omega
  | succ _ => exact Nat.succ_pos _

/-- Universal even-split deadlock for strict majority (`> 1/2`): an exact `k : k` tie
never satisfies `strictHalf`, whereas it always satisfies `atLeastHalf` (`≥ 1/2`). -/
theorem even_split_deadlock_vs_inclusive_half (k : Nat) :
    strictHalf.meets k (2 * k) = false ∧
    atLeastHalf.meets k (2 * k) = true := by
  unfold strictHalf atLeastHalf RatioThreshold.meets
  dsimp only
  constructor
  · rw [decide_eq_false_iff_not]; omega
  · rw [decide_eq_true_eq]; omega

/-- Universal threshold dominance for inclusive fractions: if `t₁.num * t₂.den ≤ t₂.num * t₁.den`
(i.e. `t₁ ≤ t₂` as rational numbers), then meeting `t₂` implies meeting `t₁` (for `0 < t₂.den`). -/
theorem atLeast_dominates_atLeast {t₁ t₂ : RatioThreshold} {count base : Nat}
    (hk₁ : t₁.kind = .atLeast) (hk₂ : t₂.kind = .atLeast)
    (hd₂ : 0 < t₂.den)
    (hdom : t₁.num * t₂.den ≤ t₂.num * t₁.den)
    (hm : t₂.meets count base = true) :
    t₁.meets count base = true := by
  simp only [RatioThreshold.meets, hk₁, hk₂, decide_eq_true_eq] at hm ⊢
  have h1 : t₁.num * base * t₂.den ≤ t₂.num * base * t₁.den := by
    calc t₁.num * base * t₂.den = (t₁.num * t₂.den) * base := by
          rw [Nat.mul_right_comm]
      _ ≤ (t₂.num * t₁.den) * base := Nat.mul_le_mul_right base hdom
      _ = t₂.num * base * t₁.den := by rw [Nat.mul_right_comm]
  have h2 : t₂.num * base * t₁.den ≤ (t₂.den * count) * t₁.den :=
    Nat.mul_le_mul_right t₁.den hm
  have h3 : t₁.num * base * t₂.den ≤ (t₁.den * count) * t₂.den := by
    have heq : (t₂.den * count) * t₁.den = (t₁.den * count) * t₂.den := by
      rw [Nat.mul_right_comm, Nat.mul_comm t₂.den t₁.den, Nat.mul_right_comm]
    omega
  exact Nat.le_of_mul_le_mul_right h3 hd₂

/-- Strictly larger inclusive threshold implies strict lower threshold for any positive `base`:
e.g. `≥ 2/3` or `≥ 3/4` implies `> 1/2` whenever `0 < base`. -/
theorem strictly_higher_atLeast_implies_strictlyMore {t₁ t₂ : RatioThreshold} {count base : Nat}
    (hk₁ : t₁.kind = .strictlyMore) (hk₂ : t₂.kind = .atLeast)
    (hbase : 0 < base)
    (hdom : t₁.num * t₂.den < t₂.num * t₁.den)
    (hm : t₂.meets count base = true) :
    t₁.meets count base = true := by
  simp only [RatioThreshold.meets, hk₁, hk₂, decide_eq_true_eq] at hm ⊢
  have h1 : t₁.num * base * t₂.den < t₂.num * base * t₁.den := by
    have hlt := Nat.mul_lt_mul_of_pos_right hdom hbase
    rw [Nat.mul_right_comm t₁.num base t₂.den, Nat.mul_right_comm t₂.num base t₁.den]
    exact hlt
  have h2 : t₂.num * base * t₁.den ≤ (t₂.den * count) * t₁.den :=
    Nat.mul_le_mul_right t₁.den hm
  have h3 : t₁.num * base * t₂.den < (t₁.den * count) * t₂.den := by
    have heq : (t₂.den * count) * t₁.den = (t₁.den * count) * t₂.den := by
      rw [Nat.mul_right_comm, Nat.mul_comm t₂.den t₁.den, Nat.mul_right_comm]
    omega
  exact Nat.lt_of_mul_lt_mul_right h3

/-- Canonical hierarchy corollaries for any positive base:
`≥ 3/4 → ≥ 2/3 → > 1/2 → ≥ 1/2`. -/
theorem canonical_threshold_hierarchy {count base : Nat} (hbase : 0 < base) :
    (atLeastThreeQuarters.meets count base = true → atLeastTwoThirds.meets count base = true) ∧
    (atLeastTwoThirds.meets count base = true → strictHalf.meets count base = true) ∧
    (strictHalf.meets count base = true → atLeastHalf.meets count base = true) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact atLeast_dominates_atLeast (t₁ := atLeastTwoThirds) (t₂ := atLeastThreeQuarters)
      rfl rfl (by decide) (by decide) h
  · intro h
    exact strictly_higher_atLeast_implies_strictlyMore (t₁ := strictHalf) (t₂ := atLeastTwoThirds)
      rfl rfl hbase (by decide) h
  · intro h
    unfold strictHalf RatioThreshold.meets at h
    unfold atLeastHalf RatioThreshold.meets
    dsimp only at h ⊢
    rw [decide_eq_true_eq] at h ⊢
    omega

/-! ## 2. Tally, Denominator Base & Two-Stage Quorum/Approval Engine -/

/-- Whether the approval threshold is measured against all eligible voters or only
present eligible voters. -/
inductive DenominatorBase where
  | totalEligible
  | presentEligible
  deriving DecidableEq, Repr, Inhabited

/-- Single-dimension voting tally with explicit statutory exclusion count (e.g. related directors,
forfeited shares, or disqualified interested voters). -/
structure Tally where
  total : Nat
  excluded : Nat := 0
  present : Nat
  yes : Nat
  deriving DecidableEq, Repr

/-- Number of eligible voters/units after statutory exclusions. -/
def Tally.eligibleTotal (t : Tally) : Nat :=
  t.total - t.excluded

/-- Fail-closed structural validity of a tally given a statutory minimum total headcount/units
(`minTotal ≥ 1` ensures a strictly positive denominator whenever `excluded < total`). -/
def Tally.valid (t : Tally) (minTotal : Nat := 1) : Bool :=
  decide (minTotal ≤ t.total ∧ t.excluded ≤ t.total ∧
    0 < t.eligibleTotal ∧ t.present ≤ t.eligibleTotal ∧ t.yes ≤ t.present)

/-- Denominator selected by `base` for approval threshold evaluation. -/
def Tally.denominator (t : Tally) : DenominatorBase → Nat
  | .totalEligible => t.eligibleTotal
  | .presentEligible => t.present

/-- Statutory voting rule specification:
- `quorum`: optional ratio of `eligibleTotal` required to convene/participate;
- `approval`: ratio required to pass;
- `approvalBase`: whether `approval` is tested against `eligibleTotal` or `present`;
- `minTotal`: minimum gross body size (e.g. `3` for Company Law ordinary boards);
- `minPresent`: optional absolute minimum attending eligible voters (e.g. `3` unrelated directors
  under Company Law Art. 139 before escalating to the shareholders' meeting). -/
structure VoteRule where
  quorum : Option RatioThreshold
  approval : RatioThreshold
  approvalBase : DenominatorBase
  minTotal : Nat := 1
  minPresent : Nat := 0
  deriving DecidableEq, Repr

/-- Well-formedness of a `VoteRule`: `minTotal ≥ 1` and all thresholds valid. -/
def VoteRule.valid (r : VoteRule) : Bool :=
  decide (1 ≤ r.minTotal) && r.approval.valid &&
    match r.quorum with
    | none => true
    | some q => q.valid

/-- Result of a valid single-dimension vote. -/
inductive VoteOutcome where
  | quorumNotMet
  | approved
  | rejected
  deriving DecidableEq, Repr

/-- Evaluate whether quorum (both absolute `minPresent` and optional ratio `quorum`) is satisfied. -/
def VoteRule.hasQuorum (r : VoteRule) (t : Tally) : Bool :=
  decide (r.minPresent ≤ t.present) &&
    match r.quorum with
    | none => true
    | some q => q.meets t.present t.eligibleTotal

/-- Evaluate whether the approval threshold is satisfied against the rule's denominator base.
When `approvalBase = .presentEligible`, zero attendance cannot approve (`0 < t.present`). -/
def VoteRule.hasApproval (r : VoteRule) (t : Tally) : Bool :=
  match r.approvalBase with
  | .totalEligible => r.approval.meets t.yes t.eligibleTotal
  | .presentEligible => decide (0 < t.present) && r.approval.meets t.yes t.present

/-- Fail-closed single-dimension vote evaluator:
returns `none` if `r` or `t` is invalid; otherwise `.quorumNotMet`, `.approved`, or `.rejected`. -/
def evaluateVote (r : VoteRule) (t : Tally) : Option VoteOutcome :=
  if !r.valid || !t.valid r.minTotal then none
  else if !r.hasQuorum t then some .quorumNotMet
  else if r.hasApproval t then some .approved
  else some .rejected

/-- Exact specification of `.approved` in `evaluateVote`. -/
theorem evaluateVote_approved_iff (r : VoteRule) (t : Tally) :
    evaluateVote r t = some .approved ↔
      r.valid = true ∧ t.valid r.minTotal = true ∧
        r.hasQuorum t = true ∧ r.hasApproval t = true := by
  unfold evaluateVote
  cases hr : r.valid <;> cases ht : t.valid r.minTotal <;>
  cases hq : r.hasQuorum t <;> cases ha : r.hasApproval t <;> simp

/-- Exact specification of `.quorumNotMet` in `evaluateVote`. -/
theorem evaluateVote_quorumNotMet_iff (r : VoteRule) (t : Tally) :
    evaluateVote r t = some .quorumNotMet ↔
      r.valid = true ∧ t.valid r.minTotal = true ∧ r.hasQuorum t = false := by
  unfold evaluateVote
  cases hr : r.valid <;> cases ht : t.valid r.minTotal <;>
  cases hq : r.hasQuorum t <;> cases ha : r.hasApproval t <;> simp

/-- Exact specification of `.rejected` in `evaluateVote`. -/
theorem evaluateVote_rejected_iff (r : VoteRule) (t : Tally) :
    evaluateVote r t = some .rejected ↔
      r.valid = true ∧ t.valid r.minTotal = true ∧
        r.hasQuorum t = true ∧ r.hasApproval t = false := by
  unfold evaluateVote
  cases hr : r.valid <;> cases ht : t.valid r.minTotal <;>
  cases hq : r.hasQuorum t <;> cases ha : r.hasApproval t <;> simp

/-- Exact specification of `none` (invalid rule or tally) in `evaluateVote`. -/
theorem evaluateVote_none_iff (r : VoteRule) (t : Tally) :
    evaluateVote r t = none ↔ r.valid = false ∨ t.valid r.minTotal = false := by
  unfold evaluateVote
  cases hr : r.valid <;> cases ht : t.valid r.minTotal <;>
  cases hq : r.hasQuorum t <;> cases ha : r.hasApproval t <;> simp

/-- Universal total-vs-present dominance: whenever a valid tally with `0 < present` meets
an approval threshold against `.totalEligible`, it automatically satisfies `hasApproval`
under `.presentEligible` (including the positive-attendance guard `0 < t.present`). -/
theorem totalBase_approval_implies_presentBase (r : VoteRule) (t : Tally)
    (ht : t.valid r.minTotal = true) (hpos : 0 < t.present)
    (htot : r.approval.meets t.yes t.eligibleTotal = true) :
    ({ r with approvalBase := .presentEligible } : VoteRule).hasApproval t = true := by
  unfold Tally.valid at ht
  simp only [decide_eq_true_eq] at ht
  have hle : t.present ≤ t.eligibleTotal := ht.2.2.2.1
  unfold VoteRule.hasApproval
  dsimp only
  simp only [hpos, decide_true, Bool.true_and]
  exact meets_antitone_base r.approval hle htot

/-- Universal self-implying quorum theorem: when `quorum = some q`, `approval = q`,
`approvalBase = .totalEligible`, and `minPresent = 0`, any valid tally satisfying `approval`
automatically satisfies `quorum` (generalizing `BoardRecusal.ordinary_approval_implies_quorum`). -/
theorem sameThreshold_totalApproval_implies_quorum (r : VoteRule) (q : RatioThreshold) (t : Tally)
    (hq : r.quorum = some q) (ha : r.approval = q) (hb : r.approvalBase = .totalEligible)
    (hmp : r.minPresent = 0) (ht : t.valid r.minTotal = true)
    (happ : r.hasApproval t = true) :
    r.hasQuorum t = true := by
  unfold Tally.valid at ht
  simp only [decide_eq_true_eq] at ht
  unfold VoteRule.hasApproval at happ
  rw [hb, ha] at happ
  unfold VoteRule.hasQuorum
  rw [hq, hmp]
  simp only [Nat.zero_le, decide_true, Bool.true_and]
  exact meets_monotone_count q ht.2.2.2.2 happ

/-- Monotonicity in approving votes: increasing `yes` (while keeping `yes ≤ present`)
preserves `.approved`. -/
theorem evaluateVote_monotone_yes (r : VoteRule) (t : Tally) (yes' : Nat)
    (hle : t.yes ≤ yes') (hbound : yes' ≤ t.present)
    (happ : evaluateVote r t = some .approved) :
    evaluateVote r { t with yes := yes' } = some .approved := by
  rw [evaluateVote_approved_iff] at happ ⊢
  rcases happ with ⟨hr, ht, hq, ha⟩
  refine ⟨hr, ?_, ?_, ?_⟩
  · unfold Tally.valid at ht ⊢
    rw [decide_eq_true_eq] at ht ⊢
    exact ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, hbound⟩
  · unfold VoteRule.hasQuorum at hq ⊢
    simpa [Tally.eligibleTotal] using hq
  · unfold VoteRule.hasApproval at ha ⊢
    cases hb : r.approvalBase with
    | totalEligible =>
      rw [hb] at ha
      exact meets_monotone_count r.approval hle ha
    | presentEligible =>
      rw [hb] at ha
      simp only [Bool.and_eq_true] at ha ⊢
      exact ⟨ha.1, meets_monotone_count r.approval hle ha.2⟩

/-- Denominator-exclusion monotonicity (formalizing recusal / forfeited-share deduction):
increasing `excluded` (while keeping the tally valid and `present`/`yes` unchanged)
never turns an `.approved` vote under `.totalEligible` into `.rejected` or `.quorumNotMet`. -/
theorem evaluateVote_monotone_exclusion (r : VoteRule) (t : Tally) (excl' : Nat)
    (hb : r.approvalBase = .totalEligible)
    (hexcl : t.excluded ≤ excl')
    (ht' : ({ t with excluded := excl' } : Tally).valid r.minTotal = true)
    (happ : evaluateVote r t = some .approved) :
    evaluateVote r { t with excluded := excl' } = some .approved := by
  rw [evaluateVote_approved_iff] at happ ⊢
  rcases happ with ⟨hr, _ht, hq, ha⟩
  have hleBase : ({ t with excluded := excl' } : Tally).eligibleTotal ≤ t.eligibleTotal := by
    unfold Tally.eligibleTotal; dsimp only; omega
  refine ⟨hr, ht', ?_, ?_⟩
  · unfold VoteRule.hasQuorum at hq ⊢
    simp only [Bool.and_eq_true] at hq ⊢
    refine ⟨hq.1, ?_⟩
    cases hqr : r.quorum with
    | none => rfl
    | some q =>
      rw [hqr] at hq
      exact meets_antitone_base q hleBase hq.2
  · unfold VoteRule.hasApproval at ha ⊢
    rw [hb] at ha ⊢
    exact meets_antitone_base r.approval hleBase ha

/-! ## 3. Dual-Metric & Multi-Class Collective Consensus -/

/-- Dual-metric voting (e.g. Civil Code Art. 278 area + headcount, Bankruptcy Arts. 64 & 84
headcount + claim amount):
- fails closed (`none`) if either rule or tally is invalid;
- returns `.quorumNotMet` if either metric fails quorum;
- returns `.approved` iff BOTH metrics pass quorum and approval;
- returns `.rejected` otherwise. -/
def evaluateDualVote (r₁ r₂ : VoteRule) (t₁ t₂ : Tally) : Option VoteOutcome :=
  match evaluateVote r₁ t₁, evaluateVote r₂ t₂ with
  | none, _ | _, none => none
  | some .quorumNotMet, _ | _, some .quorumNotMet => some .quorumNotMet
  | some .approved, some .approved => some .approved
  | _, _ => some .rejected

/-- Exact specification of `.approved` in `evaluateDualVote`. -/
theorem evaluateDualVote_approved_iff (r₁ r₂ : VoteRule) (t₁ t₂ : Tally) :
    evaluateDualVote r₁ r₂ t₁ t₂ = some .approved ↔
      evaluateVote r₁ t₁ = some .approved ∧ evaluateVote r₂ t₂ = some .approved := by
  unfold evaluateDualVote
  cases evaluateVote r₁ t₁ with
  | none => simp
  | some o₁ =>
    cases o₁ <;> cases evaluateVote r₂ t₂ with
    | none => simp
    | some o₂ => cases o₂ <;> simp

/-- Multi-class / multi-group unanimous consensus (e.g. Company Law Art. 146 affected share
classes or Enterprise Bankruptcy Law Art. 84 voting groups):
- fails closed (`none`) on empty list or if any class returns `none`;
- returns `.quorumNotMet` if all classes are valid and at least one fails quorum;
- returns `.approved` iff ALL classes return `.approved`;
- returns `.rejected` otherwise. -/
def evaluateAllClasses (classes : List (VoteRule × Tally)) : Option VoteOutcome :=
  match classes with
  | [] => none
  | xs =>
    let outcomes := xs.map (fun p => evaluateVote p.1 p.2)
    if outcomes.any (·.isNone) then none
    else if outcomes.any (· == some .quorumNotMet) then some .quorumNotMet
    else if outcomes.all (· == some .approved) then some .approved
    else some .rejected

/-- Exact specification of `.approved` in `evaluateAllClasses`. -/
theorem evaluateAllClasses_approved_iff (classes : List (VoteRule × Tally)) :
    evaluateAllClasses classes = some .approved ↔
      classes ≠ [] ∧ ∀ p ∈ classes, evaluateVote p.1 p.2 = some .approved := by
  cases classes with
  | nil => simp [evaluateAllClasses]
  | cons c cs =>
    unfold evaluateAllClasses
    dsimp only
    constructor
    · intro h
      refine ⟨by simp, ?_⟩
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · rename_i _ _ hall
            intro p hp
            have hmem : evaluateVote p.1 p.2 ∈ (c :: cs).map (fun x => evaluateVote x.1 x.2) :=
              List.mem_map.mpr ⟨p, hp, rfl⟩
            have hbeq := List.all_eq_true.mp hall _ hmem
            exact beq_iff_eq.mp hbeq
          · cases h
    · rintro ⟨_, hall⟩
      have hnone : ((c :: cs).map (fun x => evaluateVote x.1 x.2)).any (·.isNone) = false := by
        cases ha : ((c :: cs).map (fun x => evaluateVote x.1 x.2)).any (·.isNone)
        · rfl
        · rcases List.any_eq_true.mp ha with ⟨o, ho, his⟩
          rcases List.mem_map.mp ho with ⟨p, hp, rfl⟩
          rw [hall p hp] at his
          cases his
      have hq : ((c :: cs).map (fun x => evaluateVote x.1 x.2)).any (· == some .quorumNotMet) = false := by
        cases ha : ((c :: cs).map (fun x => evaluateVote x.1 x.2)).any (· == some .quorumNotMet)
        · rfl
        · rcases List.any_eq_true.mp ha with ⟨o, ho, hbeq⟩
          rcases List.mem_map.mp ho with ⟨p, hp, rfl⟩
          rw [hall p hp] at hbeq
          cases hbeq
      have hok : ((c :: cs).map (fun x => evaluateVote x.1 x.2)).all (· == some .approved) = true := by
        apply List.all_eq_true.mpr
        intro o ho
        rcases List.mem_map.mp ho with ⟨p, hp, rfl⟩
        rw [hall p hp]
        rfl
      simp only [hnone, hq, hok, Bool.false_eq_true, ↓reduceIte]

/-! ## 4. Differential-Election Candidate Excess Ratio Solvability -/

/-- Closed rational interval `[loNum/loDen, hiNum/hiDen]` governing the required number of
excess candidates `excess = candidates - seats` in a PRC multi-candidate ("差额选举") election. -/
structure ExcessRatioBand where
  loNum : Nat
  loDen : Nat
  hiNum : Nat
  hiDen : Nat
  deriving DecidableEq, Repr

/-- Well-formedness of a differential-election excess ratio band. -/
def ExcessRatioBand.valid (b : ExcessRatioBand) : Bool :=
  decide (0 < b.loDen ∧ 0 < b.hiDen ∧ b.loNum * b.hiDen ≤ b.hiNum * b.loDen)

/-- Exact cross-multiplied membership: `loNum/loDen ≤ excess/seats ≤ hiNum/hiDen`. -/
def ExcessRatioBand.satisfiedBy (b : ExcessRatioBand) (seats excess : Nat) : Prop :=
  b.loNum * seats ≤ b.loDen * excess ∧ b.hiDen * excess ≤ b.hiNum * seats

/-- Exact minimum integer excess candidates satisfying the lower bound: `⌈loNum * seats / loDen⌉`. -/
def ExcessRatioBand.minExcess (b : ExcessRatioBand) (seats : Nat) : Nat :=
  (b.loNum * seats + b.loDen - 1) / b.loDen

/-- Exact maximum integer excess candidates satisfying the upper bound: `⌊hiNum * seats / hiDen⌋`. -/
def ExcessRatioBand.maxExcess (b : ExcessRatioBand) (seats : Nat) : Nat :=
  (b.hiNum * seats) / b.hiDen

private theorem le_floor_div_iff {a b c : Nat} (hb : 0 < b) :
    c ≤ a / b ↔ b * c ≤ a := by
  have hq := Nat.div_add_mod a b
  have hm := Nat.mod_lt a hb
  constructor
  · intro h
    have hmul : b * c ≤ b * (a / b) := Nat.mul_le_mul_left b h
    omega
  · intro h
    by_cases hle : c ≤ a / b
    · exact hle
    · have hge : a / b + 1 ≤ c := by omega
      have hmul : b * (a / b + 1) ≤ b * c := Nat.mul_le_mul_left b hge
      have hsucc : b * (a / b + 1) = b * (a / b) + b := Nat.mul_succ b (a / b)
      omega

/-- Exact integer interval characterization of `ExcessRatioBand.satisfiedBy`. -/
theorem excess_satisfiedBy_iff_in_bounds (b : ExcessRatioBand) (seats excess : Nat)
    (hlo : 0 < b.loDen) (hhi : 0 < b.hiDen) :
    b.satisfiedBy seats excess ↔ b.minExcess seats ≤ excess ∧ excess ≤ b.maxExcess seats := by
  unfold ExcessRatioBand.satisfiedBy ExcessRatioBand.minExcess ExcessRatioBand.maxExcess
  rw [ceil_div_le_iff hlo, le_floor_div_iff hhi]

/-- Necessary and sufficient integer solvability of a differential-election excess ratio band:
an integer excess candidate count exists if and only if `minExcess seats ≤ maxExcess seats`. -/
theorem excess_solvable_iff (b : ExcessRatioBand) (seats : Nat)
    (hlo : 0 < b.loDen) (hhi : 0 < b.hiDen) :
    (∃ excess : Nat, b.satisfiedBy seats excess) ↔ b.minExcess seats ≤ b.maxExcess seats := by
  constructor
  · rintro ⟨e, he⟩
    have hb := (excess_satisfiedBy_iff_in_bounds b seats e hlo hhi).mp he
    omega
  · intro hle
    refine ⟨b.minExcess seats, ?_⟩
    exact (excess_satisfiedBy_iff_in_bounds b seats (b.minExcess seats) hlo hhi).mpr ⟨Nat.le_refl _, hle⟩

/-- **Universal small-seat unsolvability theorem** (explaining both *Local Organic Law* Art. 27
`[1/10, 1/5]` for `1..4` seats and *PLA Election Measures* Art. 19 `[1/5, 1/2]` for `1` seat):
whenever `loNum > 0`, `seats > 0`, and `hiNum * seats < hiDen`, **no** natural number `excess`
can satisfy the band (since the lower bound forces `excess ≥ 1` while the upper bound forces
`excess = 0`). -/
theorem excess_unsat_when_upper_below_one (b : ExcessRatioBand) (seats : Nat)
    (hloNum : 0 < b.loNum) (hseats : 0 < seats)
    (hupper : b.hiNum * seats < b.hiDen) :
    ∀ excess : Nat, ¬ b.satisfiedBy seats excess := by
  intro e ⟨h1, h2⟩
  have hpos : 0 < b.loNum * seats := Nat.mul_pos hloNum hseats
  cases e with
  | zero =>
    simp at h1
    omega
  | succ k =>
    have hmul : b.hiDen * 1 ≤ b.hiDen * (k + 1) := Nat.mul_le_mul_left b.hiDen (by omega)
    omega

/-- Uniqueness theorem: when `minExcess seats = maxExcess seats`, `minExcess seats` is the
unique integer excess candidate count satisfying the statutory band. -/
theorem excess_unique_when_bounds_equal (b : ExcessRatioBand) (seats : Nat)
    (hlo : 0 < b.loDen) (hhi : 0 < b.hiDen)
    (heq : b.minExcess seats = b.maxExcess seats) :
    ∀ excess : Nat, b.satisfiedBy seats excess ↔ excess = b.minExcess seats := by
  intro e
  rw [excess_satisfiedBy_iff_in_bounds b seats e hlo hhi, heq]
  omega

/-- Standard statutory small-seat patch: when the upper ratio yields `< 1` excess candidate
(`hiNum * seats < hiDen`), require `excess = 1`; otherwise apply `b.satisfiedBy`. -/
def ExcessRatioBand.satisfiedByPatched (b : ExcessRatioBand) (seats excess : Nat) : Prop :=
  if b.hiNum * seats < b.hiDen then excess = 1 else b.satisfiedBy seats excess

/-- Universal solvability of the small-seat patch whenever `minExcess seats ≤ maxExcess seats`
holds for all `seats` reaching the `hiDen ≤ hiNum * seats` regime. -/
theorem excess_patched_solvable (b : ExcessRatioBand) (seats : Nat)
    (hlo : 0 < b.loDen) (hhi : 0 < b.hiDen)
    (hlarge : b.hiDen ≤ b.hiNum * seats → b.minExcess seats ≤ b.maxExcess seats) :
    ∃ excess : Nat, b.satisfiedByPatched seats excess := by
  by_cases hsmall : b.hiNum * seats < b.hiDen
  · exact ⟨1, by simp [ExcessRatioBand.satisfiedByPatched, hsmall]⟩
  · have hge : b.hiDen ≤ b.hiNum * seats := Nat.le_of_not_lt hsmall
    have ⟨e, he⟩ := (excess_solvable_iff b seats hlo hhi).mpr (hlarge hge)
    exact ⟨e, by simp [ExcessRatioBand.satisfiedByPatched, hsmall, he]⟩

end CnLaw.VotingThreshold
