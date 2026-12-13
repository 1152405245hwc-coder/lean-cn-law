import Std

/-!
# Civil Code Articles 781 and 787: remedies under contracts for work

《中华人民共和国民法典》，2020 年 5 月 28 日通过，
2021 年 1 月 1 日起施行。

Official source, checked 2026-12-13:
https://www.court.gov.cn/zixun/xiangqing/233181.html

Related provisions: Arts. 562–566, 577, 580–584,
591–592 and 780–783.

SPC Interpretation on the General Provisions of the Contract Book,
Fa Shi [2023] No. 13, effective 2023-12-05,
particularly Arts. 52–54, 60 and 62–63:
https://www.court.gov.cn/zixun/xiangqing/419382.html

Scope: an independently established effective contract for work
to which the relevant statutory provisions apply.

Art. 787 distinguishes the customer's termination right before
completion from compensation for loss caused to the contractor
by the exercise of that right.

Completion is not automatically delivery or acceptance.
Chronological ordinals represent established event ordering,
not calendar-day estimates or scheduled completion dates.
Equal ordinals represent an established equal instant;
uncertain intraday ordering must remain unresolved.

Art. 781 concerns nonconforming delivered work.
Reasonableness and the availability of other remedies are
externally assessed, not inferred from the remedy's name.

Amounts are exact integer fen. A supported monetary result
certifies an independently assessed positive compensable amount,
not the admissibility or maximum amount of a pleaded claim.

Unresolved evidence does not establish a positive conclusion,
but does not constitute a final rejection of a legal claim.
The scope of compensable loss under lawful Art. 787 termination
is not automatically equated with ordinary breach damages.

No automatic remedy priority, cumulative recovery, settlement,
set-off or finding of legislative defect is asserted.
-/

namespace CnLaw.Semantics.WorkRemedies

/-- An externally established factual or legal finding. -/
inductive Finding where
  | yes
  | no
  | unknown
  | conflict
  deriving DecidableEq, Repr

/-- Actual completion relative to the relevant event.
`notCompleted` means established noncompletion at that event. -/
inductive Completion where
  | notCompleted
  | completedAt (order : Nat)
  | unknown
  | conflict
  deriving DecidableEq, Repr

/-- Strict temporal boundary under Article 787. -/
def beforeCompletion (eventOrder : Nat)
    (completion : Completion) : Prop :=
  match completion with
  | .notCompleted => True
  | .completedAt order => eventOrder < order
  | .unknown => False
  | .conflict => False

/-- Causal finding and independently assessed compensation quantum.
`none` denotes an unresolved amount, not zero loss. -/
structure LossFacts where
  caused : Finding
  fen : Option Int
  deriving Repr

/-- Positive monetary result at an independently assessed amount. -/
def supportedLoss (loss : LossFacts) (amount : Int) : Prop :=
  loss.caused = .yes ∧
  loss.fen = some amount ∧
  0 < amount

/-- Article 787 facts.

`exerciseStep` records the established customer declaration and
applicable procedural event, independently of whether the
substantive Article 787 entitlement exists.

`deliveredAtEvent` is retained to make independence from
delivery explicit. It is not a substitute for completion.
-/
structure TerminationFacts where
  eventOrder : Nat
  completion : Completion
  deliveredAtEvent : Finding
  exerciseStep : Finding
  loss : LossFacts
  deriving Repr

/-- Customer's substantive termination right under Article 787. -/
def terminationRight (f : TerminationFacts) : Prop :=
  beforeCompletion f.eventOrder f.completion

/-- Exercise through the independently established procedural step. -/
def terminationExercised (f : TerminationFacts) : Prop :=
  terminationRight f ∧ f.exerciseStep = .yes

/-- Contractor's supported compensation quantum under Article 787.
Payment is not a prerequisite of the termination right. -/
def terminationCompensation
    (f : TerminationFacts) (amount : Int) : Prop :=
  terminationExercised f ∧ supportedLoss f.loss amount

/-- Express statutory remedies and an externally identified
other legally available remedy. -/
inductive Remedy where
  | repair
  | redo
  | reduceRemuneration
  | damages (amountFen : Int)
  | other
  deriving DecidableEq, Repr

/-- Article 781 facts, assessed for the relevant delivered result.

`reasonable` evaluates the particular proposed remedy.
`otherAvailable` concerns the specific additional remedy
identified outside this finite model.

The loss here belongs to the customer, unlike Article 787 loss.
-/
structure QualityFacts where
  delivered : Finding
  nonconforming : Finding
  reasonable : Remedy → Finding
  otherAvailable : Finding
  loss : LossFacts

/-- The special quality-remedy basis under Article 781. -/
def qualityBasis (q : QualityFacts) : Prop :=
  q.delivered = .yes ∧ q.nonconforming = .yes

/-- Independently assessed reasonable remedy choice.
This does not by itself establish a monetary award. -/
def qualityChoice (q : QualityFacts) (r : Remedy) : Prop :=
  qualityBasis q ∧ q.reasonable r = .yes

/-- Support for a particular Article 781 remedy.

Repair, redoing and reduction of remuneration do not require
proof of a separate positive damages amount.
The reduction amount itself is not calculated here.
-/
def qualityRemedy (q : QualityFacts) (r : Remedy) : Prop :=
  qualityBasis q ∧
  q.reasonable r = .yes ∧
  (match r with
   | .repair => True
   | .redo => True
   | .reduceRemuneration => True
   | .damages amount => supportedLoss q.loss amount
   | .other => q.otherAvailable = .yes)

/-! ## Article 787: termination boundary and compensation -/

/-- The boundary is strictly before actual completion. -/
theorem art787_before_completion
    (eventOrder completionOrder : Nat)
    (delivery exercise : Finding)
    (loss : LossFacts) :
    terminationRight
      { eventOrder := eventOrder
        completion := .completedAt completionOrder
        deliveredAtEvent := delivery
        exerciseStep := exercise
        loss := loss } ↔
      eventOrder < completionOrder :=
  Iff.rfl

/-- Established noncompletion supports the termination right
without requiring delivery, exercise or monetary loss. -/
theorem art787_unfinished
    (eventOrder : Nat)
    (delivery exercise : Finding)
    (loss : LossFacts) :
    terminationRight
      { eventOrder := eventOrder
        completion := .notCompleted
        deliveredAtEvent := delivery
        exerciseStep := exercise
        loss := loss } := by
  trivial

/-- Completion at or before the relevant event excludes this
specific termination basis even without delivery. -/
theorem art787_completed_undelivered
    (eventOrder completionOrder : Nat)
    (exercise : Finding)
    (loss : LossFacts)
    (h : completionOrder ≤ eventOrder) :
    ¬ terminationRight
      { eventOrder := eventOrder
        completion := .completedAt completionOrder
        deliveredAtEvent := .no
        exerciseStep := exercise
        loss := loss } := by
  change ¬ eventOrder < completionOrder
  omega

/-- Changing only delivery cannot change the Article 787 right. -/
theorem art787_delivery_invariant
    (f : TerminationFacts) (delivery : Finding) :
    terminationRight { f with deliveredAtEvent := delivery } ↔
      terminationRight f :=
  Iff.rfl

/-- Unknown or conflicting completion evidence cannot establish
the positive Article 787 conclusion. -/
theorem art787_unresolved_completion
    (f : TerminationFacts)
    (h : f.completion = .unknown ∨
         f.completion = .conflict) :
    ¬ terminationRight f := by
  rcases h with h | h <;>
    simp [terminationRight, beforeCompletion, h]

/-- Exact conjunction for a supported compensation quantum.
The causal link is separate from the termination entitlement. -/
theorem art787_compensation_iff
    (f : TerminationFacts) (amount : Int) :
    terminationCompensation f amount ↔
      (terminationRight f ∧ f.exerciseStep = .yes) ∧
      (f.loss.caused = .yes ∧
       f.loss.fen = some amount ∧
       0 < amount) :=
  Iff.rfl

/-- Holding the other facts fixed, an unestablished exercise
step cannot support Article 787 compensation. -/
theorem art787_no_exercise
    (f : TerminationFacts) (amount : Int)
    (h : f.exerciseStep ≠ .yes) :
    ¬ terminationCompensation f amount := by
  intro hp
  exact h hp.1.2

/-- A positive amount without established causation is
insufficient for Article 787 compensation. -/
theorem art787_no_causal_loss
    (f : TerminationFacts) (amount : Int)
    (h : f.loss.caused ≠ .yes) :
    ¬ terminationCompensation f amount := by
  intro hp
  exact h hp.2.1

/-- Zero or negative amounts cannot support a positive
compensation result under Article 787. -/
theorem art787_nonpositive_loss
    (f : TerminationFacts) (amount : Int)
    (h : amount ≤ 0) :
    ¬ terminationCompensation f amount := by
  intro hp
  have hpos : 0 < amount := hp.2.2.2
  omega

/-- The right does not depend on the existence, amount
or assessment of the contractor's loss. -/
theorem art787_loss_invariant
    (f : TerminationFacts) (loss : LossFacts) :
    terminationRight { f with loss := loss } ↔
      terminationRight f :=
  Iff.rfl

/-! ## Article 781: reasonable remedies for defective work -/

/-- The complete modeled remedy test distinguishes the
quality basis, reasonable choice and remedy-specific facts. -/
theorem art781_remedy_iff
    (q : QualityFacts) (r : Remedy) :
    qualityRemedy q r ↔
      (q.delivered = .yes ∧ q.nonconforming = .yes) ∧
      q.reasonable r = .yes ∧
      (match r with
       | .repair => True
       | .redo => True
       | .reduceRemuneration => True
       | .damages amount =>
           q.loss.caused = .yes ∧
           q.loss.fen = some amount ∧
           0 < amount
       | .other => q.otherAvailable = .yes) :=
  Iff.rfl

/-- No established delivery means no established
Article 781 special remedy basis. -/
theorem art781_no_delivery
    (q : QualityFacts) (r : Remedy)
    (h : q.delivered ≠ .yes) :
    ¬ qualityRemedy q r := by
  intro hp
  exact h hp.1.1

/-- Without established nonconformity, no positive
Article 781 remedy conclusion follows. -/
theorem art781_no_established_defect
    (q : QualityFacts) (r : Remedy)
    (h : q.nonconforming ≠ .yes) :
    ¬ qualityRemedy q r := by
  intro hp
  exact h hp.1.2

/-- Naming a statutory remedy cannot establish
the reasonableness of its selection. -/
theorem art781_not_reasonable
    (q : QualityFacts) (r : Remedy)
    (h : q.reasonable r ≠ .yes) :
    ¬ qualityRemedy q r := by
  intro hp
  exact h hp.2.1

/-- Each named non-damages remedy is independently supported
when its own reasonable-choice condition is established.

No positive damages amount is required by these three paths.
This conjunction records individual availability, not an
authorization to recover all three simultaneously.
-/
theorem art781_named_nonDamages
    (q : QualityFacts)
    (hb : qualityBasis q)
    (hr : q.reasonable .repair = .yes)
    (hd : q.reasonable .redo = .yes)
    (hp : q.reasonable .reduceRemuneration = .yes) :
    qualityRemedy q .repair ∧
    qualityRemedy q .redo ∧
    qualityRemedy q .reduceRemuneration := by
  exact ⟨⟨hb, hr, trivial⟩,
         ⟨hb, hd, trivial⟩,
         ⟨hb, hp, trivial⟩⟩

/-- A positive quality damages result additionally requires
causal loss at the independently assessed amount. -/
theorem art781_damages_iff
    (q : QualityFacts) (amount : Int) :
    qualityRemedy q (.damages amount) ↔
      qualityBasis q ∧
      q.reasonable (.damages amount) = .yes ∧
      q.loss.caused = .yes ∧
      q.loss.fen = some amount ∧
      0 < amount :=
  Iff.rfl

/-- A missing causal link defeats the positive damages result
without extinguishing other reasonable quality remedies. -/
theorem art781_no_causal_damages
    (q : QualityFacts) (amount : Int)
    (h : q.loss.caused ≠ .yes) :
    ¬ qualityRemedy q (.damages amount) := by
  intro hp
  exact h hp.2.2.1

/-- Zero and negative amounts cannot be positive damages. -/
theorem art781_nonpositive_damages
    (q : QualityFacts) (amount : Int)
    (h : amount ≤ 0) :
    ¬ qualityRemedy q (.damages amount) := by
  intro hp
  have hpos : 0 < amount := hp.2.2.2.2
  omega

/-- The open statutory list does not authorize an arbitrary
additional remedy without independent legal assessment. -/
theorem art781_other_iff (q : QualityFacts) :
    qualityRemedy q .other ↔
      qualityChoice q .other ∧
      q.otherAvailable = .yes := by
  constructor
  · intro h
    exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  · intro h
    exact ⟨h.1.1, h.1.2, h.2⟩

/-! ## Non-vacuity and concrete boundary witnesses -/

/-- A strictly precompletion exercise with one fen of
established causal loss supports both positive conclusions. -/
theorem art787_witness :
    ∃ f : TerminationFacts,
      terminationRight f ∧ terminationCompensation f 1 := by
  refine ⟨
    { eventOrder := 9
      completion := .completedAt 10
      deliveredAtEvent := .no
      exerciseStep := .yes
      loss := { caused := .yes, fen := some 1 } }, ?_⟩
  simp [terminationRight, terminationCompensation,
    terminationExercised, beforeCompletion, supportedLoss] <;>
    decide

/-- Zero loss does not eliminate the precompletion right. -/
theorem art787_zero_loss_witness :
    ∃ f : TerminationFacts,
      f.loss.fen = some 0 ∧
      terminationRight f ∧
      ¬ terminationCompensation f 0 := by
  refine ⟨
    { eventOrder := 9
      completion := .completedAt 10
      deliveredAtEvent := .no
      exerciseStep := .yes
      loss := { caused := .no, fen := some 0 } }, ?_⟩
  simp [terminationRight, terminationCompensation,
    terminationExercised, beforeCompletion, supportedLoss] <;>
    decide

/-- Defective delivered work can support repair despite zero
separate damages. -/
theorem art781_zero_loss_witness :
    ∃ q : QualityFacts,
      q.loss.fen = some 0 ∧
      qualityRemedy q .repair ∧
      ¬ qualityRemedy q (.damages 0) := by
  refine ⟨
    { delivered := .yes
      nonconforming := .yes
      reasonable := fun _ => .yes
      otherAvailable := .no
      loss := { caused := .no, fen := some 0 } }, ?_⟩
  simp [qualityRemedy, qualityBasis, supportedLoss] <;>
    decide

/-- The positive damages branch is itself nonempty. -/
theorem art781_damage_witness :
    ∃ q : QualityFacts,
      qualityRemedy q (.damages 1) := by
  refine ⟨
    { delivered := .yes
      nonconforming := .yes
      reasonable := fun _ => .yes
      otherAvailable := .no
      loss := { caused := .yes, fen := some 1 } }, ?_⟩
  simp [qualityRemedy, qualityBasis, supportedLoss] <;>
    decide

end CnLaw.Semantics.WorkRemedies
