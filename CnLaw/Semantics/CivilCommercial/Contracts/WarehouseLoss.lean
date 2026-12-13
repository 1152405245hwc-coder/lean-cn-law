import Std

/-!
# Warehouse loss — Civil Code Article 917

Source:
PRC Civil Code, adopted 2020-05-28,
effective 2021-01-01, Article 917.

https://www.court.gov.cn/zixun/xiangqing/233181.html

Related provisions:
Articles 584, 591, 592, 904, 906, 907,
912–918.

Related judicial interpretation:
SPC Interpretation on the General Provisions
of the Contract Book, Fa Shi [2023] No. 13,
effective 2023-12-05, Articles 63 and 69.

https://www.court.gov.cn/zixun/xiangqing/419382.html

The two statutory grounds are evaluated independently.
Concurrent grounds require review rather than automatic
priority or a predetermined compensation ratio.

All causal facts are externally established.
Monetary inputs are integer cents, not adjudicated awards.
-/

namespace CnLaw.Semantics.WarehouseLoss

/-- Status of the legally relevant storage period. -/
inductive PeriodStatus where
  | inside
  | outside
  | unresolved
  | invalid
  deriving DecidableEq, Repr

/--
A resolved interval expressed in integer time ticks.

`last` is the last included tick, not an automatically
interpreted contractual or statutory deadline.
-/
def periodAt (first last event : Int) : PeriodStatus :=
  if last < first then
    .invalid
  else if first ≤ event ∧ event ≤ last then
    .inside
  else
    .outside

/--
Whether the event is strictly beyond the last included
tick of the effective storage period.
-/
def expiredAt (effectiveLast event : Int) : Bool :=
  decide (effectiveLast < event)

/--
Deterioration is separately represented but is treated
as physical damage for the first sentence.

`loss` represents disappearance or total loss classified
as 灭失, not mere deterioration or physical damage.
-/
inductive DamageKind where
  | none
  | deterioration
  | damage
  | loss
  deriving DecidableEq, Repr

structure Facts where
  period : PeriodStatus
  kind : DamageKind
  improperCare : Bool
  careCaused : Bool
  naturalCaused : Bool
  packagingNonconforming : Bool
  packagingCaused : Bool
  effectivePeriodExceeded : Bool
  expiryCaused : Bool
  claimedLossCents : Int
  deriving DecidableEq, Repr

/-- Physical damage or loss under sentence one. -/
def liabilityKind : DamageKind → Bool
  | .none => false
  | .deterioration => true
  | .damage => true
  | .loss => true

/-- Deterioration or damage under sentence two. -/
def exemptionKind : DamageKind → Bool
  | .deterioration => true
  | .damage => true
  | .none => false
  | .loss => false

/-- Article 917, sentence one: independent liability ground. -/
def liabilityGround (f : Facts) : Bool :=
  decide (f.period = .inside) &&
    (f.improperCare &&
      (f.careCaused && liabilityKind f.kind))

/-- Packaging nonconformity must cause the relevant harm. -/
def packagingGround (f : Facts) : Bool :=
  f.packagingNonconforming && f.packagingCaused

/-- Expiry must cause the relevant harm. -/
def expiryGround (f : Facts) : Bool :=
  f.effectivePeriodExceeded && f.expiryCaused

/-- Article 917, sentence two: independent exemption ground. -/
def exemptionGround (f : Facts) : Bool :=
  exemptionKind f.kind &&
    (f.naturalCaused ||
      (packagingGround f || expiryGround f))

/--
Screening results, not final judgments or monetary awards.

`neither` means neither modeled ground is established.
It does not establish the absence of all legal liability.
-/
inductive Assessment where
  | liabilityOnly
  | exemptionOnly
  | mixedReview
  | neither
  | unresolvedPeriod
  | invalidInput
  deriving DecidableEq, Repr

def classifyGrounds (liability exemption : Bool) : Assessment :=
  match liability, exemption with
  | true, true => .mixedReview
  | true, false => .liabilityOnly
  | false, true => .exemptionOnly
  | false, false => .neither

/--
Input validation is separate from the statutory grounds.
A negative monetary input is rejected without changing
the underlying legal predicates.
-/
def assess (f : Facts) : Assessment :=
  if f.claimedLossCents < 0 ∨ f.period = .invalid then
    .invalidInput
  else if f.period = .unresolved then
    .unresolvedPeriod
  else
    classifyGrounds (liabilityGround f) (exemptionGround f)

/-! ## Universal properties -/

/-- Exact characterization of membership in a resolved period. -/
theorem period_inside_iff (first last event : Int) :
    periodAt first last event = .inside ↔
      first ≤ event ∧ event ≤ last := by
  by_cases h : last < first
  · simp [periodAt, h] <;> omega
  · by_cases hm : first ≤ event ∧ event ≤ last
    · simp [periodAt, h, hm]
    · simp [periodAt, h, hm]

/-- Both included endpoints and their adjacent outside ticks. -/
theorem period_edges (first last : Int) (h : first ≤ last) :
    periodAt first last (first - 1) = .outside ∧
    periodAt first last first = .inside ∧
    periodAt first last last = .inside ∧
    periodAt first last (last + 1) = .outside := by
  have hn : ¬ last < first := by omega
  have hb : ¬ (first ≤ first - 1 ∧ first - 1 ≤ last) := by
    omega
  have ha : ¬ (first ≤ last + 1 ∧ last + 1 ≤ last) := by
    omega
  have hs : first ≤ first ∧ first ≤ last := ⟨Int.le_refl _, h⟩
  simp [periodAt, hn, hb, ha, hs]

/-- Reversed intervals are invalid, not silently empty. -/
theorem reversed_period_invalid (first last event : Int)
    (h : last < first) :
    periodAt first last event = .invalid := by
  simp [periodAt, h]

/-- The effective storage period uses a strict expiry boundary. -/
theorem expiry_edges (last : Int) :
    expiredAt last (last - 1) = false ∧
    expiredAt last last = false ∧
    expiredAt last (last + 1) = true := by
  simp [expiredAt] <;> omega

/--
Representative theorem for Article 917.

Both statutory sentences are characterized over every
input, without assuming that their grounds are disjoint.
-/
theorem art917_grounds (f : Facts) :
    (liabilityGround f = true ↔
      f.period = .inside ∧
      f.improperCare = true ∧
      f.careCaused = true ∧
      (f.kind = .deterioration ∨
       f.kind = .damage ∨
       f.kind = .loss)) ∧
    (exemptionGround f = true ↔
      (f.kind = .deterioration ∨ f.kind = .damage) ∧
      (f.naturalCaused = true ∨
       (f.packagingNonconforming = true ∧
        f.packagingCaused = true) ∨
       (f.effectivePeriodExceeded = true ∧
        f.expiryCaused = true))) := by
  cases h : f.kind <;>
    simp [liabilityGround, exemptionGround,
      liabilityKind, exemptionKind, packagingGround,
      expiryGround, h, Bool.and_eq_true,
      Bool.or_eq_true]

/-- Improper care without a causal link is insufficient. -/
theorem no_care_causation (f : Facts)
    (h : f.careCaused = false) :
    liabilityGround f = false := by
  simp [liabilityGround, h]

/-- Storage-period membership is required by sentence one. -/
theorem outside_no_liability_ground (f : Facts)
    (h : f.period = .outside) :
    liabilityGround f = false := by
  simp [liabilityGround, h]

/-- No relevant physical harm establishes neither ground. -/
theorem no_damage_no_grounds (f : Facts)
    (h : f.kind = .none) :
    liabilityGround f = false ∧
    exemptionGround f = false := by
  simp [liabilityGround, exemptionGround,
    liabilityKind, exemptionKind, h]

/-- Sentence two is not automatically extended to total loss. -/
theorem total_loss_no_exemption_ground (f : Facts)
    (h : f.kind = .loss) :
    exemptionGround f = false := by
  simp [exemptionGround, exemptionKind, h]

/-- A packaging mismatch without causation is insufficient. -/
theorem packaging_without_cause (f : Facts)
    (h : f.packagingCaused = false) :
    packagingGround f = false := by
  simp [packagingGround, h]

/-- Expiry without causation is insufficient. -/
theorem expiry_without_cause (f : Facts)
    (h : f.expiryCaused = false) :
    expiryGround f = false := by
  simp [expiryGround, h]

/-- The exemption ground has no added storage-period gate. -/
theorem exemption_period_independent
    (f : Facts) (p : PeriodStatus) :
    exemptionGround { f with period := p } =
      exemptionGround f := by
  rfl

/-- Every combination of the two grounds is retained. -/
theorem ground_classification (l e : Bool) :
    (classifyGrounds l e = .mixedReview ↔
      l = true ∧ e = true) ∧
    (classifyGrounds l e = .liabilityOnly ↔
      l = true ∧ e = false) ∧
    (classifyGrounds l e = .exemptionOnly ↔
      l = false ∧ e = true) ∧
    (classifyGrounds l e = .neither ↔
      l = false ∧ e = false) := by
  cases l <;> cases e <;> decide

/-- Complete classification for resolved, valid inputs. -/
theorem assessment_table (f : Facts)
    (hm : 0 ≤ f.claimedLossCents)
    (hp : f.period = .inside ∨ f.period = .outside) :
    (assess f = .mixedReview ↔
      liabilityGround f = true ∧
      exemptionGround f = true) ∧
    (assess f = .liabilityOnly ↔
      liabilityGround f = true ∧
      exemptionGround f = false) ∧
    (assess f = .exemptionOnly ↔
      liabilityGround f = false ∧
      exemptionGround f = true) ∧
    (assess f = .neither ↔
      liabilityGround f = false ∧
      exemptionGround f = false) := by
  have hn : ¬ f.claimedLossCents < 0 := by omega
  have hi : f.period ≠ .invalid := by
    rcases hp with h | h <;> simp [h]
  have hu : f.period ≠ .unresolved := by
    rcases hp with h | h <;> simp [h]
  simpa [assess, hn, hi, hu] using
    ground_classification
      (liabilityGround f) (exemptionGround f)

/-- Invalid amounts or intervals are rejected. -/
theorem invalid_input (f : Facts)
    (h : f.claimedLossCents < 0 ∨ f.period = .invalid) :
    assess f = .invalidInput := by
  simp [assess, h]

/-- An unresolved period is not treated as an outside period. -/
theorem unresolved_period_review (f : Facts)
    (hm : 0 ≤ f.claimedLossCents)
    (hp : f.period = .unresolved) :
    assess f = .unresolvedPeriod := by
  have hn : ¬ f.claimedLossCents < 0 := by omega
  simp [assess, hn, hp]

/--
Nonnegative claimed amounts cannot determine or change
the statutory classification.
-/
theorem nonnegative_amount_invariant
    (f : Facts) (amount : Int)
    (hf : 0 ≤ f.claimedLossCents)
    (ha : 0 ≤ amount) :
    assess { f with claimedLossCents := amount } =
      assess f := by
  have hf' : ¬ f.claimedLossCents < 0 := by omega
  have ha' : ¬ amount < 0 := by omega
  simp [assess, liabilityGround, exemptionGround,
    packagingGround, expiryGround, hf', ha']

/-! ## Concrete witnesses and regression boundaries -/

def baseline : Facts :=
  { period := .inside
    kind := .damage
    improperCare := true
    careCaused := true
    naturalCaused := false
    packagingNonconforming := false
    packagingCaused := false
    effectivePeriodExceeded := false
    expiryCaused := false
    claimedLossCents := 1 }

def naturalOnly : Facts :=
  { baseline with
    improperCare := false
    careCaused := false
    naturalCaused := true }

def packagingOnly : Facts :=
  { naturalOnly with
    naturalCaused := false
    packagingNonconforming := true
    packagingCaused := true }

def expiryOnly : Facts :=
  { naturalOnly with
    naturalCaused := false
    effectivePeriodExceeded := true
    expiryCaused := true }

def mixedCase : Facts :=
  { baseline with naturalCaused := true }

/-- Liability and all three exemption grounds are reachable. -/
theorem ordinary_witnesses :
    assess baseline = .liabilityOnly ∧
    assess naturalOnly = .exemptionOnly ∧
    assess packagingOnly = .exemptionOnly ∧
    assess expiryOnly = .exemptionOnly := by
  decide

/-- A single change in natural causation creates concurrent grounds. -/
theorem mixed_witness :
    liabilityGround mixedCase = true ∧
    exemptionGround mixedCase = true ∧
    assess mixedCase = .mixedReview ∧
    assess mixedCase ≠ .liabilityOnly ∧
    assess mixedCase ≠ .exemptionOnly := by
  decide

/--
The two grounds cannot be treated as logical complements
or assumed to be mutually exclusive.
-/
theorem grounds_not_mutually_exclusive :
    ¬ (∀ f : Facts,
      liabilityGround f = true →
      exemptionGround f = false) := by
  intro h
  have he := h mixedCase mixed_witness.1
  rw [mixed_witness.2.1] at he
  cases he

/-- Single-variable changes in causation and exemption facts. -/
theorem causal_single_variable_edges :
    assess { baseline with careCaused := false } = .neither ∧
    assess { baseline with improperCare := false } = .neither ∧
    assess { packagingOnly with packagingCaused := false } =
      .neither ∧
    assess { packagingOnly with packagingNonconforming := false } =
      .neither ∧
    assess { expiryOnly with expiryCaused := false } = .neither ∧
    assess { expiryOnly with effectivePeriodExceeded := false } =
      .neither := by
  decide

/-- A change in harm classification can change the legal ground. -/
theorem damage_kind_edges :
    assess { naturalOnly with kind := .loss } = .neither ∧
    assess { mixedCase with kind := .loss } = .liabilityOnly ∧
    assess { mixedCase with kind := .deterioration } =
      .mixedReview ∧
    assess { baseline with kind := .none } = .neither := by
  decide

/-- Period status and integer-cent validation boundaries. -/
theorem period_amount_witnesses :
    assess { baseline with period := .outside } = .neither ∧
    assess { naturalOnly with period := .outside } =
      .exemptionOnly ∧
    assess { mixedCase with period := .unresolved } =
      .unresolvedPeriod ∧
    assess { baseline with period := .invalid } = .invalidInput ∧
    assess { baseline with claimedLossCents := -1 } =
      .invalidInput ∧
    assess { baseline with claimedLossCents := 0 } =
      .liabilityOnly ∧
    assess baseline = .liabilityOnly := by
  decide

end CnLaw.Semantics.WarehouseLoss
