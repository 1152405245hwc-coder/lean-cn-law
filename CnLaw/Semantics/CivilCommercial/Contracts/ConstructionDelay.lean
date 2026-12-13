import Std

/-!
# Construction delay and resulting losses

PRC Civil Code, Articles 798, 803, 804 and ancillary Article 591.
Civil Code effective 2021-01-01.
Construction Contract Interpretation I, Article 10,
effective 2021-01-01.

All amounts are integer cents. Durations are integer days.
Missing evidence does not establish either a positive fact
or its negation.

Article 804 does not itself establish an extension entitlement.
Loss identity, causation, reasonable expenses and attribution
remain externally determined facts.
-/

namespace CnLaw.Semantics.ConstructionDelay

inductive SupplyKind where
  | materials
  | equipment
  | site
  | funds
  | technicalData
  deriving DecidableEq, Repr

inductive ConstructionStage where
  | normal
  | stopped
  | slowed
  deriving DecidableEq, Repr

inductive Basis where
  | art798
  | art803
  | art804
  deriving DecidableEq, Repr

structure Facts where
  hiddenWork : Option Bool := none
  noticeBeforeCovering : Option Bool := none
  timelyInspection : Option Bool := none
  supply : Option SupplyKind := none
  supplyObligation : Option Bool := none
  supplyOnTime : Option Bool := none
  supplyConforming : Option Bool := none
  midway : Option Bool := none
  stage : Option ConstructionStage := none
  ownerCause : Option Bool := none
  ownerMitigationPerformed : Option Bool := none
  ownerBreachFor591 : Option Bool := none
  delay798 : Option Int := none
  delay803 : Option Int := none
  deriving Repr

/-- Article 798: the contractor's prior notification duty. -/
def NoticeDuty (c : Facts) : Prop :=
  c.hiddenWork = some true

def NoticePerformed (c : Facts) : Prop :=
  NoticeDuty c ∧
  c.noticeBeforeCovering = some true

/-- Established positive basis under Article 798. -/
def Trigger798 (c : Facts) : Prop :=
  c.hiddenWork = some true ∧
  c.noticeBeforeCovering = some true ∧
  c.timelyInspection = some false

/-- Either temporal or substantive nonconformity suffices. -/
def Trigger803 (c : Facts) : Prop :=
  (∃ k : SupplyKind, c.supply = some k) ∧
  c.supplyObligation = some true ∧
  (c.supplyOnTime = some false ∨
   c.supplyConforming = some false)

/-- Article 804 requires an actual mid-project interruption. -/
def Trigger804 (c : Facts) : Prop :=
  c.midway = some true ∧
  (c.stage = some .stopped ∨
   c.stage = some .slowed) ∧
  c.ownerCause = some true

def OwnerMitigationDuty (c : Facts) : Prop :=
  Trigger804 c

def OwnerMitigationFailure (c : Facts) : Prop :=
  OwnerMitigationDuty c ∧
  c.ownerMitigationPerformed = some false

/--
Article 591 applies to the non-breaching party.
Article 804 attribution alone does not establish every
additional element of contractual breach.
-/
def ContractorMitigationDuty (c : Facts) : Prop :=
  Trigger798 c ∨ Trigger803 c ∨
  (Trigger804 c ∧ c.ownerBreachFor591 = some true)

/-! ## Extension procedure -/

structure Procedure where
  confirmationRequired : Option Bool := none
  confirmed : Option Bool := none
  timeBarAgreed : Option Bool := none
  timelyApplication : Option Bool := none
  contractualGround : Option Bool := none
  lateConsent : Option Bool := none
  reasonableDefense : Option Bool := none
  deriving Repr

/--
Compare already determined dates on a common day scale.
The deadline is inclusive. Absence of either date is unknown.
This function does not calculate the legal deadline itself.
-/
def applicationBy
    (applied deadline : Option Int) : Option Bool :=
  match applied, deadline with
  | some a, some d => some (decide (a ≤ d))
  | _, _ => none

def ConfirmationClear (p : Procedure) : Prop :=
  p.confirmationRequired = some false ∨
  p.confirmed = some true ∨
  (p.timelyApplication = some true ∧
   p.contractualGround = some true)

def TimeBarClear (p : Procedure) : Prop :=
  p.timeBarAgreed = some false ∨
  p.timelyApplication = some true ∨
  p.lateConsent = some true ∨
  p.reasonableDefense = some true

/--
Positive procedural clearance, not an exhaustive judicial
determination of every disputed contractual arrangement.
-/
def ProcedureClear (p : Procedure) : Prop :=
  ConfirmationClear p ∧ TimeBarClear p

def Extension798
    (c : Facts) (p : Procedure) (days : Int) : Prop :=
  Trigger798 c ∧
  ProcedureClear p ∧
  c.delay798 = some days ∧
  0 < days

def Extension803
    (c : Facts) (p : Procedure) (days : Int) : Prop :=
  Trigger803 c ∧
  ProcedureClear p ∧
  c.delay803 = some days ∧
  0 < days

/-- Only the direct statutory extension bases in this module. -/
def DirectExtension
    (b : Basis) (c : Facts) (p : Procedure)
    (days : Int) : Prop :=
  match b with
  | .art798 => Extension798 c p days
  | .art803 => Extension803 c p days
  | .art804 => False

/-! ## Loss assessment -/

inductive LossKind where
  | stoppage
  | idleLabor
  | additionalHandling
  | equipmentRelocation
  | materialAccumulation
  | other
  | mitigationExpense
  deriving DecidableEq, Repr

/--
Externally determined Article 591 assessment.

`causedExpansion` means failure to take appropriate measures
actually caused an identifiable increase in loss.
-/
inductive Expansion where
  | notApplicable
  | noExpansion
  | causedExpansion
  | unknown
  deriving DecidableEq, Repr

structure Money where
  gross : Int
  excluded : Int
  paid : Int
  expansion : Expansion
  deriving Repr

def Money.expansionOK (m : Money) : Bool :=
  match m.expansion with
  | .notApplicable => decide (m.excluded = 0)
  | .noExpansion => decide (m.excluded = 0)
  | .causedExpansion => decide (0 < m.excluded)
  | .unknown => false

def Money.valid (m : Money) : Prop :=
  0 ≤ m.gross ∧
  0 ≤ m.paid ∧
  0 ≤ m.excluded ∧
  m.excluded ≤ m.gross ∧
  m.expansionOK = true

instance (m : Money) : Decidable m.valid := by
  unfold Money.valid
  infer_instance

/--
Outstanding recovery cannot become negative.
Excess prior payment is not adjudicated by this function.
-/
def Money.remaining (m : Money) : Int :=
  if m.paid < m.gross - m.excluded then
    m.gross - m.excluded - m.paid
  else
    0

def Money.net (m : Money) : Option Int :=
  if m.valid then some m.remaining else none

structure Loss where
  id : Nat
  kind : LossKind
  cause798 : Option Bool := none
  cause803 : Option Bool := none
  cause804 : Option Bool := none
  otherRecognized798 : Option Bool := none
  otherRecognized803 : Option Bool := none
  otherRecognized804 : Option Bool := none
  reasonableMitigationExpense : Option Bool := none
  money : Option Money := none
  deriving Repr

/--
Articles 798 and 803 enumerate stoppage and idle-work losses.
Other direct loss categories require external recognition.
Mitigation expenses have their own Article 591 route.
-/
def EarlyScope
    (kind : LossKind) (otherRecognized : Option Bool) : Prop :=
  match kind with
  | .stoppage => True
  | .idleLabor => True
  | .mitigationExpense => False
  | _ => otherRecognized = some true

/-- Unlisted Article 804 losses and actual expenses require external recognition. -/
def Scope804 (l : Loss) : Prop :=
  match l.kind with
  | .stoppage => True
  | .idleLabor => True
  | .additionalHandling => True
  | .equipmentRelocation => True
  | .materialAccumulation => True
  | .other | .mitigationExpense => l.otherRecognized804 = some true

def Direct798 (c : Facts) (l : Loss) : Prop :=
  Trigger798 c ∧
  l.cause798 = some true ∧
  EarlyScope l.kind l.otherRecognized798

def Direct803 (c : Facts) (l : Loss) : Prop :=
  Trigger803 c ∧
  l.cause803 = some true ∧
  EarlyScope l.kind l.otherRecognized803

def Direct804 (c : Facts) (l : Loss) : Prop :=
  Trigger804 c ∧
  l.cause804 = some true ∧
  Scope804 l

/-- Separate recovery of reasonable mitigation expenditure. -/
def MitigationFee (c : Facts) (l : Loss) : Prop :=
  l.kind = .mitigationExpense ∧
  l.reasonableMitigationExpense = some true ∧
  ((Trigger798 c ∧ l.cause798 = some true) ∨
   (Trigger803 c ∧ l.cause803 = some true) ∨
   (Trigger804 c ∧
    c.ownerBreachFor591 = some true ∧
    l.cause804 = some true))

/-- Multiple qualifying bases do not create multiple losses. -/
def Eligible (c : Facts) (l : Loss) : Prop :=
  Direct798 c l ∨
  Direct803 c l ∨
  Direct804 c l ∨
  MitigationFee c l

def Settlement
    (c : Facts) (l : Loss) (n : Int) : Prop :=
  Eligible c l ∧
  ∃ m : Money, l.money = some m ∧ m.net = some n

/--
Each id identifies one externally reconciled economic loss.
Multiple legal bases belong to that same loss record.
-/
def LedgerOK (ls : List Loss) : Prop :=
  (ls.map (fun l => l.id)).Nodup

def LinesSettled (c : Facts) : List Loss → Int → Prop
  | [], total => total = 0
  | l :: ls, total =>
      ∃ amount rest : Int,
        Settlement c l amount ∧
        LinesSettled c ls rest ∧
        total = amount + rest

def LedgerTotal
    (c : Facts) (ls : List Loss) (total : Int) : Prop :=
  LedgerOK ls ∧ LinesSettled c ls total

/-! ## Representative statutory theorems -/

theorem art798_rule
    (c : Facts) (p : Procedure) (l : Loss)
    (days n : Int) (m : Money)
    (hh : c.hiddenWork = some true)
    (hn : c.noticeBeforeCovering = some true)
    (hi : c.timelyInspection = some false)
    (hp : ProcedureClear p)
    (hd : c.delay798 = some days)
    (hpos : 0 < days)
    (hc : l.cause798 = some true)
    (hs : EarlyScope l.kind l.otherRecognized798)
    (hm : l.money = some m)
    (ha : m.net = some n) :
    Extension798 c p days ∧
    Direct798 c l ∧
    Settlement c l n := by
  have ht : Trigger798 c := ⟨hh, hn, hi⟩
  have hl : Direct798 c l := ⟨ht, hc, hs⟩
  exact
    ⟨⟨ht, hp, hd, hpos⟩,
     hl,
     ⟨Or.inl hl, ⟨m, hm, ha⟩⟩⟩

theorem art803_rule
    (c : Facts) (p : Procedure) (l : Loss)
    (k : SupplyKind) (days n : Int) (m : Money)
    (hk : c.supply = some k)
    (ho : c.supplyObligation = some true)
    (hb : c.supplyOnTime = some false ∨
          c.supplyConforming = some false)
    (hp : ProcedureClear p)
    (hd : c.delay803 = some days)
    (hpos : 0 < days)
    (hc : l.cause803 = some true)
    (hs : EarlyScope l.kind l.otherRecognized803)
    (hm : l.money = some m)
    (ha : m.net = some n) :
    Extension803 c p days ∧
    Direct803 c l ∧
    Settlement c l n := by
  have ht : Trigger803 c := ⟨⟨k, hk⟩, ho, hb⟩
  have hl : Direct803 c l := ⟨ht, hc, hs⟩
  exact
    ⟨⟨ht, hp, hd, hpos⟩,
     hl,
     ⟨Or.inr (Or.inl hl), ⟨m, hm, ha⟩⟩⟩

theorem art804_rule
    (c : Facts) (l : Loss) (n : Int) (m : Money)
    (hw : c.midway = some true)
    (ht : c.stage = some .stopped ∨
          c.stage = some .slowed)
    (ho : c.ownerCause = some true)
    (hc : l.cause804 = some true)
    (hs : Scope804 l)
    (hm : l.money = some m)
    (ha : m.net = some n) :
    OwnerMitigationDuty c ∧
    Direct804 c l ∧
    Settlement c l n := by
  have hb : Trigger804 c := ⟨hw, ht, ho⟩
  have hl : Direct804 c l := ⟨hb, hc, hs⟩
  exact
    ⟨hb, hl,
     ⟨Or.inr (Or.inr (Or.inl hl)), ⟨m, hm, ha⟩⟩⟩

/-! ## Missing facts and counterfactual boundaries -/

theorem hidden_notice_duty
    (c : Facts) (h : c.hiddenWork = some true) :
    NoticeDuty c := h

theorem no_notice_blocks_798
    (c : Facts) (h : c.noticeBeforeCovering = some false) :
    ¬ Trigger798 c := by
  simp [Trigger798, h]

theorem unknown_notice_not_established
    (c : Facts) (h : c.noticeBeforeCovering = none) :
    ¬ Trigger798 c := by
  simp [Trigger798, h]

theorem timely_inspection_blocks_798
    (c : Facts) (h : c.timelyInspection = some true) :
    ¬ Trigger798 c := by
  simp [Trigger798, h]

theorem compliant_supply_blocks_803
    (c : Facts)
    (ht : c.supplyOnTime = some true)
    (hq : c.supplyConforming = some true) :
    ¬ Trigger803 c := by
  simp [Trigger803, ht, hq]

theorem no_supply_obligation_blocks_803
    (c : Facts) (h : c.supplyObligation = some false) :
    ¬ Trigger803 c := by
  simp [Trigger803, h]

theorem unknown_supply_not_established
    (c : Facts) (h : c.supply = none) :
    ¬ Trigger803 c := by
  simp [Trigger803, h]

theorem not_midway_blocks_804
    (c : Facts) (h : c.midway = some false) :
    ¬ Trigger804 c := by
  simp [Trigger804, h]

theorem no_owner_cause_blocks_804
    (c : Facts) (h : c.ownerCause = some false) :
    ¬ Trigger804 c := by
  simp [Trigger804, h]

theorem unknown_owner_cause_not_established
    (c : Facts) (h : c.ownerCause = none) :
    ¬ Trigger804 c := by
  simp [Trigger804, h]

theorem no_causal_loss798
    (c : Facts) (l : Loss)
    (h : l.cause798 = some false) :
    ¬ Direct798 c l := by
  simp [Direct798, h]

theorem no_causal_loss803
    (c : Facts) (l : Loss)
    (h : l.cause803 = some false) :
    ¬ Direct803 c l := by
  simp [Direct803, h]

theorem no_causal_loss804
    (c : Facts) (l : Loss)
    (h : l.cause804 = some false) :
    ¬ Direct804 c l := by
  simp [Direct804, h]

theorem unknown_loss_cause804
    (c : Facts) (l : Loss)
    (h : l.cause804 = none) :
    ¬ Direct804 c l := by
  simp [Direct804, h]

theorem unrecognized_other_not_804
    (c : Facts) (l : Loss)
    (hk : l.kind = .other)
    (hr : l.otherRecognized804 ≠ some true) :
    ¬ Direct804 c l := by
  simp [Direct804, Scope804, hk, hr]

/-! ## Judicial interpretation and duration boundaries -/

theorem timely_without_signature
    (p : Procedure)
    (ht : p.timelyApplication = some true)
    (hg : p.contractualGround = some true) :
    ProcedureClear p := by
  exact
    ⟨Or.inr (Or.inr ⟨ht, hg⟩),
     Or.inr (Or.inl ht)⟩

theorem late_bar_exception
    (p : Procedure)
    (h : p.lateConsent = some true ∨
         p.reasonableDefense = some true) :
    TimeBarClear p := by
  exact Or.inr (Or.inr h)

theorem late_bar_blocks
    (p : Procedure)
    (hb : p.timeBarAgreed = some true)
    (ht : p.timelyApplication = some false)
    (hc : p.lateConsent = some false)
    (hr : p.reasonableDefense = some false) :
    ¬ TimeBarClear p := by
  simp [TimeBarClear, hb, ht, hc, hr]

theorem application_deadline_boundary (d : Int) :
    applicationBy (some (d - 1)) (some d) = some true ∧
    applicationBy (some d) (some d) = some true ∧
    applicationBy (some (d + 1)) (some d) = some false := by
  have h₁ : d - 1 ≤ d := by omega
  have h₂ : ¬ (d + 1 ≤ d) := by omega
  simp [applicationBy, h₁, h₂]

theorem missing_application_date (d : Option Int) :
    applicationBy none d = none := by
  cases d <;> rfl

theorem nonpositive_extension798
    (c : Facts) (p : Procedure) (d : Int)
    (h : d ≤ 0) :
    ¬ Extension798 c p d := by
  intro he
  have hp := he.2.2.2
  omega

theorem nonpositive_extension803
    (c : Facts) (p : Procedure) (d : Int)
    (h : d ≤ 0) :
    ¬ Extension803 c p d := by
  intro he
  have hp := he.2.2.2
  omega

theorem unknown_delay798
    (c : Facts) (p : Procedure) (d : Int)
    (h : c.delay798 = none) :
    ¬ Extension798 c p d := by
  simp [Extension798, h]

theorem unknown_delay803
    (c : Facts) (p : Procedure) (d : Int)
    (h : c.delay803 = none) :
    ¬ Extension803 c p d := by
  simp [Extension803, h]

theorem no_direct_804_extension
    (c : Facts) (p : Procedure) (d : Int) :
    ¬ DirectExtension .art804 c p d := by
  simp [DirectExtension]

theorem extension_independent_of_loss798
    (c : Facts) (p : Procedure) (l : Loss) (d : Int)
    (he : Extension798 c p d)
    (hc : l.cause798 = some false) :
    Extension798 c p d ∧ ¬ Direct798 c l :=
  ⟨he, no_causal_loss798 c l hc⟩

theorem loss_independent_of_extension803
    (c : Facts) (p : Procedure) (l : Loss) (d : Int)
    (hl : Direct803 c l)
    (hd : d ≤ 0) :
    Direct803 c l ∧ ¬ Extension803 c p d :=
  ⟨hl, nonpositive_extension803 c p d hd⟩

/-! ## Mitigation and monetary boundaries -/

theorem mitigation_expense_scope804
    (l : Loss) (hk : l.kind = .mitigationExpense) :
    Scope804 l ↔ l.otherRecognized804 = some true := by
  simp [Scope804, hk]

theorem owner_duty_independent_of_performance
    (c : Facts)
    (ht : Trigger804 c)
    (hp : c.ownerMitigationPerformed = some true) :
    OwnerMitigationDuty c ∧
    ¬ OwnerMitigationFailure c := by
  refine ⟨ht, ?_⟩
  simp [OwnerMitigationFailure, hp]

theorem owner_failure_established
    (c : Facts)
    (ht : Trigger804 c)
    (hp : c.ownerMitigationPerformed = some false) :
    OwnerMitigationFailure c :=
  ⟨ht, hp⟩

theorem contractor_duty798
    (c : Facts) (h : Trigger798 c) :
    ContractorMitigationDuty c :=
  Or.inl h

theorem contractor_duty803
    (c : Facts) (h : Trigger803 c) :
    ContractorMitigationDuty c :=
  Or.inr (Or.inl h)

theorem contractor_duty804_with_breach
    (c : Facts)
    (ht : Trigger804 c)
    (hb : c.ownerBreachFor591 = some true) :
    ContractorMitigationDuty c :=
  Or.inr (Or.inr ⟨ht, hb⟩)

theorem mitigation_expense_recoverable798
    (c : Facts) (l : Loss)
    (hk : l.kind = .mitigationExpense)
    (hr : l.reasonableMitigationExpense = some true)
    (ht : Trigger798 c)
    (hc : l.cause798 = some true) :
    Eligible c l := by
  exact Or.inr (Or.inr (Or.inr
    ⟨hk, hr, Or.inl ⟨ht, hc⟩⟩))

theorem unproved_reasonable_fee
    (c : Facts) (l : Loss)
    (h : l.reasonableMitigationExpense = none) :
    ¬ MitigationFee c l := by
  simp [MitigationFee, h]

theorem mitigation_excludes_expansion
    (m : Money)
    (hv : m.valid)
    (hs : m.expansion = .causedExpansion)
    (hp : m.paid = 0) :
    0 < m.excluded ∧
    m.net = some (m.gross - m.excluded) := by
  have hex : 0 < m.excluded := by
    have hx := hv.2.2.2.2
    simpa [Money.expansionOK, hs] using hx
  have hle : m.excluded ≤ m.gross :=
    hv.2.2.2.1
  have hr : m.remaining = m.gross - m.excluded := by
    unfold Money.remaining
    split <;> omega
  exact ⟨hex, by simp [Money.net, hv, hr]⟩

theorem no_expansion_no_deduction
    (m : Money)
    (hv : m.valid)
    (hs : m.expansion = .noExpansion) :
    m.excluded = 0 := by
  have hx := hv.2.2.2.2
  simpa [Money.expansionOK, hs] using hx

theorem unknown_expansion_invalid
    (m : Money)
    (h : m.expansion = .unknown) :
    m.net = none := by
  simp [Money.net, Money.valid, Money.expansionOK, h]

theorem negative_gross_invalid
    (m : Money) (h : m.gross < 0) :
    m.net = none := by
  have hn : ¬ m.valid := by
    intro hv
    have hg := hv.1
    omega
  simp [Money.net, hn]

theorem excessive_exclusion_invalid
    (m : Money) (h : m.gross < m.excluded) :
    m.net = none := by
  have hn : ¬ m.valid := by
    intro hv
    have he := hv.2.2.2.1
    omega
  simp [Money.net, hn]

theorem net_bounds
    (m : Money) (n : Int)
    (hn : m.net = some n) :
    0 ≤ n ∧ n ≤ m.gross - m.excluded := by
  by_cases hv : m.valid
  · have heq : m.remaining = n := by
      simpa [Money.net, hv] using hn
    have hp := hv.2.1
    have he := hv.2.2.2.1
    rw [← heq]
    unfold Money.remaining
    split <;> omega
  · simp [Money.net, hv] at hn

theorem paid_boundary
    (m : Money)
    (hv : m.valid)
    (hp : m.gross - m.excluded ≤ m.paid) :
    m.net = some 0 := by
  have hn : ¬ m.paid < m.gross - m.excluded := by
    omega
  simp [Money.net, hv, Money.remaining, hn]

theorem one_cent_remaining
    (m : Money)
    (hv : m.valid)
    (hp : m.paid + 1 = m.gross - m.excluded) :
    m.net = some 1 := by
  have hl : m.paid < m.gross - m.excluded := by
    omega
  have he : m.gross - m.excluded - m.paid = 1 := by
    omega
  simp [Money.net, hv, Money.remaining, hl, he]

theorem missing_money_not_settled
    (c : Facts) (l : Loss) (n : Int)
    (h : l.money = none) :
    ¬ Settlement c l n := by
  simp [Settlement, h]

/-! ## Single-loss identity and non-duplication -/

theorem settlement_unique
    (c : Facts) (l : Loss) (n₁ n₂ : Int)
    (h₁ : Settlement c l n₁)
    (h₂ : Settlement c l n₂) :
    n₁ = n₂ := by
  rcases h₁ with ⟨_, m₁, hm₁, hn₁⟩
  rcases h₂ with ⟨_, m₂, hm₂, hn₂⟩
  have he : m₁ = m₂ :=
    Option.some.inj (hm₁.symm.trans hm₂)
  subst m₂
  exact Option.some.inj (hn₁.symm.trans hn₂)

theorem overlap_not_additive
    (c : Facts) (l : Loss) (n : Int)
    (h₁ : Direct798 c l)
    (h₂ : Direct803 c l)
    (hs : Settlement c l n)
    (hp : 0 < n) :
    Direct798 c l ∧
    Direct803 c l ∧
    ¬ Settlement c l (n + n) := by
  refine ⟨h₁, h₂, ?_⟩
  intro hd
  have he := settlement_unique c l n (n + n) hs hd
  omega

theorem duplicate_ids_invalid
    (l r : Loss) (h : l.id = r.id) :
    ¬ LedgerOK [l, r] := by
  simp [LedgerOK, h]

theorem duplicate_ledger_blocked
    (c : Facts) (l r : Loss) (n : Int)
    (h : l.id = r.id) :
    ¬ LedgerTotal c [l, r] n := by
  intro ht
  exact duplicate_ids_invalid l r h ht.1

theorem distinct_losses_add
    (c : Facts) (l r : Loss) (a b : Int)
    (hid : l.id ≠ r.id)
    (ha : Settlement c l a)
    (hb : Settlement c r b) :
    LedgerTotal c [l, r] (a + b) := by
  constructor
  · simp [LedgerOK, hid]
  · change
      ∃ amount rest : Int,
        Settlement c l amount ∧
        LinesSettled c [r] rest ∧
        a + b = amount + rest
    refine ⟨a, b, ha, ?_, rfl⟩
    change
      ∃ amount rest : Int,
        Settlement c r amount ∧
        LinesSettled c [] rest ∧
        b = amount + rest
    exact ⟨b, 0, hb, rfl, by omega⟩

/-! ## Concrete satisfiability witnesses -/

def sampleFacts : Facts :=
  { hiddenWork := some true
    noticeBeforeCovering := some true
    timelyInspection := some false
    supply := some .materials
    supplyObligation := some true
    supplyOnTime := some false
    supplyConforming := some true
    midway := some true
    stage := some .stopped
    ownerCause := some true
    ownerMitigationPerformed := some false
    ownerBreachFor591 := some true
    delay798 := some 1
    delay803 := some 1 }

def sampleProcedure : Procedure :=
  { confirmationRequired := some true
    confirmed := some false
    timeBarAgreed := some true
    timelyApplication := some true
    contractualGround := some true
    lateConsent := some false
    reasonableDefense := some false }

def sampleMoney : Money :=
  { gross := 100
    excluded := 20
    paid := 10
    expansion := .causedExpansion }

def sampleLoss : Loss :=
  { id := 1
    kind := .idleLabor
    cause798 := some true
    cause803 := some true
    cause804 := some true
    money := some sampleMoney }

theorem representative_witness :
    Extension798 sampleFacts sampleProcedure 1 ∧
    Extension803 sampleFacts sampleProcedure 1 ∧
    OwnerMitigationDuty sampleFacts ∧
    Direct798 sampleFacts sampleLoss ∧
    Direct803 sampleFacts sampleLoss ∧
    Direct804 sampleFacts sampleLoss ∧
    Settlement sampleFacts sampleLoss 70 := by
  have h₁ : Trigger798 sampleFacts := by
    simp [Trigger798, sampleFacts]
  have h₂ : Trigger803 sampleFacts := by
    refine ⟨⟨.materials, rfl⟩, rfl, Or.inl rfl⟩
  have h₃ : Trigger804 sampleFacts := by
    exact ⟨rfl, Or.inl rfl, rfl⟩
  have hp : ProcedureClear sampleProcedure :=
    timely_without_signature sampleProcedure rfl rfl
  have hl₁ : Direct798 sampleFacts sampleLoss :=
    ⟨h₁, rfl, trivial⟩
  have hl₂ : Direct803 sampleFacts sampleLoss :=
    ⟨h₂, rfl, trivial⟩
  have hl₃ : Direct804 sampleFacts sampleLoss :=
    ⟨h₃, rfl, trivial⟩
  have hm : sampleMoney.net = some 70 := by
    decide
  exact
    ⟨⟨h₁, hp, rfl, by decide⟩,
     ⟨h₂, hp, rfl, by decide⟩,
     h₃, hl₁, hl₂, hl₃,
     ⟨Or.inl hl₁, ⟨sampleMoney, rfl, hm⟩⟩⟩

theorem notice_single_change_witness :
    Trigger798 sampleFacts ∧
    ¬ Trigger798
      { sampleFacts with noticeBeforeCovering := some false } := by
  constructor
  · simp [Trigger798, sampleFacts]
  · apply no_notice_blocks_798
    rfl

theorem supply_single_change_witness :
    Trigger803 sampleFacts ∧
    ¬ Trigger803
      { sampleFacts with supplyOnTime := some true } := by
  constructor
  · exact ⟨⟨.materials, rfl⟩, rfl, Or.inl rfl⟩
  · exact compliant_supply_blocks_803 _ rfl rfl

theorem owner_single_change_witness :
    Trigger804 sampleFacts ∧
    ¬ Trigger804
      { sampleFacts with ownerCause := some false } := by
  constructor
  · exact ⟨rfl, Or.inl rfl, rfl⟩
  · exact no_owner_cause_blocks_804 _ rfl

theorem recognized_actual_expense804_witness :
    let c : Facts :=
      { midway := some true, stage := some .stopped, ownerCause := some true }
    let m : Money :=
      { gross := 100, excluded := 0, paid := 30, expansion := .notApplicable }
    let l : Loss :=
      { id := 1, kind := .mitigationExpense, cause804 := some true
        otherRecognized804 := some true, money := some m }
    Direct804 c l ∧ ¬ MitigationFee c l ∧ Settlement c l 70 := by
  intro c m l
  have hd : Direct804 c l := ⟨⟨rfl, Or.inl rfl, rfl⟩, rfl, rfl⟩
  refine ⟨hd, ?_, ⟨Or.inr (Or.inr (Or.inl hd)), m, rfl, by decide⟩⟩
  simp [MitigationFee, l]

theorem monetary_boundary_witness :
    ({ sampleMoney with paid := 79 }).net = some 1 ∧
    ({ sampleMoney with paid := 80 }).net = some 0 ∧
    ({ sampleMoney with paid := 81 }).net = some 0 ∧
    ({ sampleMoney with excluded := 101 }).net = none := by
  decide

end CnLaw.Semantics.ConstructionDelay
