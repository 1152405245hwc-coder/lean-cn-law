import Std

/-!
# Civil Code Article 893 — Custody notice

PRC Civil Code, adopted 2020-05-28, effective 2021-01-01.

Official sources:
https://www.court.gov.cn/zixun/xiangqing/233181.html
https://ipc.court.gov.cn/zh-cn/news/view-371.html

Related authority:
Contract General Provisions Interpretation,
Fa Shi [2023] No. 13, Article 63,
effective 2023-12-05.

Article 893 only. Article 897 remains independently applicable
within its own scope.

Causation, relevant knowledge and legally relevant remedial
measures are externally established facts.
-/

namespace CnLaw.Semantics.CustodyNotice

/--
A custody case concerning a relevant omission and loss event.

Each causal flag concerns damage attributable to the relevant
failure to disclose, not merely damage occurring during custody.

Knowledge and remedial measures concern the circumstances
relevant to the custodian's own loss.

Monetary amounts use exact integer fen.
-/
structure Case where
  delivered : Bool
  hasDefect : Bool
  needsSpecialMeasures : Bool
  defectDisclosed : Bool
  specialMeasuresDisclosed : Bool
  itemCause : Bool
  keeperCause : Bool
  knows : Bool
  shouldKnow : Bool
  remedyTaken : Bool
  itemLossFen : Int
  keeperLossFen : Int
  deriving Repr

/-- Article 893, first sentence: the duty to disclose. -/
def noticeDuty (c : Case) : Prop :=
  c.delivered = true ∧
    (c.hasDefect = true ∨
      c.needsSpecialMeasures = true)

/--
An applicable disclosure duty has not been fulfilled.

Disclosure of one applicable circumstance does not discharge
the duty concerning another undisclosed circumstance.
-/
def omission (c : Case) : Prop :=
  c.delivered = true ∧
    ((c.hasDefect = true ∧
      c.defectDisclosed = false) ∨
     (c.needsSpecialMeasures = true ∧
      c.specialMeasuresDisclosed = false))

/--
Article 893: exemption concerning damage to the deposited item.

This is not a general exemption from all custody liability.
-/
def itemExemption (c : Case) : Prop :=
  omission c ∧
    c.itemCause = true ∧
    0 < c.itemLossFen

/--
Exception to the depositor's liability for the custodian's
own loss: actual or constructive knowledge together with
failure to take remedial measures.
-/
def keeperException (c : Case) : Prop :=
  (c.knows = true ∨ c.shouldKnow = true) ∧
    c.remedyTaken = false

/--
Article 893 liability basis for the custodian's own loss.

This establishes the liability basis, not the final amount
recoverable under the general damages rules.
-/
def keeperClaim (c : Case) : Prop :=
  omission c ∧
    c.keeperCause = true ∧
    0 < c.keeperLossFen ∧
    ¬ keeperException c

/-- The statutory exception requires both elements. -/
theorem exception_clear_iff (c : Case) :
    (¬ keeperException c) ↔
      ((c.knows = false ∧ c.shouldKnow = false) ∨
        c.remedyTaken = true) := by
  cases hk : c.knows <;>
    cases hs : c.shouldKnow <;>
    cases hr : c.remedyTaken <;>
    simp [keeperException, hk, hs, hr]

/--
Representative universal theorem for Article 893.

The disclosure duty, omission, item exemption and custodian
claim have separate conditions.
-/
theorem art893_rules (c : Case) :
    (noticeDuty c ↔
      (c.delivered = true ∧
        (c.hasDefect = true ∨
          c.needsSpecialMeasures = true))) ∧
    (omission c ↔
      (c.delivered = true ∧
        ((c.hasDefect = true ∧
          c.defectDisclosed = false) ∨
         (c.needsSpecialMeasures = true ∧
          c.specialMeasuresDisclosed = false)))) ∧
    (itemExemption c ↔
      (omission c ∧
        c.itemCause = true ∧
        0 < c.itemLossFen)) ∧
    (keeperClaim c ↔
      (omission c ∧
        c.keeperCause = true ∧
        0 < c.keeperLossFen ∧
        ((c.knows = false ∧ c.shouldKnow = false) ∨
          c.remedyTaken = true))) := by
  refine ⟨Iff.rfl, Iff.rfl, Iff.rfl, ?_⟩
  unfold keeperClaim
  rw [exception_clear_iff]

/-- An actionable omission implies an applicable notice duty. -/
theorem omission_requires_duty (c : Case)
    (h : omission c) : noticeDuty c := by
  rcases h with ⟨hd, hh⟩
  rcases hh with hdef | hspecial
  · exact ⟨hd, Or.inl hdef.1⟩
  · exact ⟨hd, Or.inr hspecial.1⟩

/--
Without an applicable omission, neither Article 893 damage
consequence is established.

No affirmative liability under Article 897 follows.
-/
theorem no_omission_effects (c : Case)
    (h : ¬ omission c) :
    ¬ itemExemption c ∧ ¬ keeperClaim c := by
  simp [itemExemption, keeperClaim, h]

/-- Each damage consequence requires its own causal finding. -/
theorem no_causal_effects (c : Case) :
    (c.itemCause = false → ¬ itemExemption c) ∧
    (c.keeperCause = false → ¬ keeperClaim c) := by
  constructor
  · intro h
    simp [itemExemption, h]
  · intro h
    simp [keeperClaim, h]

/--
Zero and negative loss amounts do not establish the
corresponding positive-loss consequence.
-/
theorem nonpositive_losses (c : Case) :
    (c.itemLossFen ≤ 0 → ¬ itemExemption c) ∧
    (c.keeperLossFen ≤ 0 → ¬ keeperClaim c) := by
  constructor
  · intro h
    have hn : ¬ 0 < c.itemLossFen := by omega
    simp [itemExemption, hn]
  · intro h
    have hn : ¬ 0 < c.keeperLossFen := by omega
    simp [keeperClaim, hn]

/--
Changing only one causal finding cannot change the
other damage branch.
-/
theorem independent_causal_updates
    (c : Case) (b : Bool) :
    (keeperClaim { c with itemCause := b } ↔
      keeperClaim c) ∧
    (itemExemption { c with keeperCause := b } ↔
      itemExemption c) := by
  exact ⟨Iff.rfl, Iff.rfl⟩

/--
The knowledge/remedy exception expressly governing the
custodian's own loss is not imported into the item branch.
-/
theorem item_exemption_knowledge_independent
    (c : Case) (k s r : Bool) :
    itemExemption
      { c with
        knows := k
        shouldKnow := s
        remedyTaken := r } ↔
      itemExemption c := by
  exact Iff.rfl

/--
With omission, causation and positive custodian loss
established, the knowledge/remedy combination determines
whether the specific Article 893 exception applies.

The item branch retains its own independent causal and
positive-loss conditions.
-/
theorem knowledge_cross (c : Case)
    (ho : omission c)
    (hc : c.keeperCause = true)
    (hp : 0 < c.keeperLossFen) :
    (keeperClaim c ↔
      ((c.knows = false ∧ c.shouldKnow = false) ∨
        c.remedyTaken = true)) ∧
    (itemExemption c ↔
      (c.itemCause = true ∧ 0 < c.itemLossFen)) := by
  simp [keeperClaim, itemExemption,
    ho, hc, hp, exception_clear_iff]

/-- Non-vacuous baseline for boundary witnesses. -/
def sample : Case where
  delivered := true
  hasDefect := true
  needsSpecialMeasures := false
  defectDisclosed := false
  specialMeasuresDisclosed := false
  itemCause := true
  keeperCause := true
  knows := false
  shouldKnow := false
  remedyTaken := false
  itemLossFen := 100
  keeperLossFen := 100

/--
Concrete witnesses for delivery, alternative notice
triggers, partial disclosure and complete disclosure.
-/
theorem notice_witnesses :
    noticeDuty sample ∧
    omission sample ∧
    ¬ noticeDuty { sample with delivered := false } ∧
    ¬ noticeDuty { sample with hasDefect := false } ∧
    (noticeDuty { sample with defectDisclosed := true } ∧
      ¬ omission { sample with defectDisclosed := true }) ∧
    omission
      { sample with
        hasDefect := false
        needsSpecialMeasures := true } ∧
    omission
      { sample with
        needsSpecialMeasures := true
        defectDisclosed := true } ∧
    ¬ omission
      { sample with
        needsSpecialMeasures := true
        defectDisclosed := true
        specialMeasuresDisclosed := true } := by
  simp [sample, noticeDuty, omission]

/--
Non-vacuous amount and causation witnesses.

For each loss branch, -1, 0 and +1 fen test the exact
positive-loss boundary. Changing one causal finding leaves
the other consequence available.
-/
theorem loss_witnesses :
    itemExemption sample ∧
    keeperClaim sample ∧
    ¬ itemExemption { sample with itemLossFen := -1 } ∧
    ¬ itemExemption { sample with itemLossFen := 0 } ∧
    itemExemption { sample with itemLossFen := 1 } ∧
    ¬ keeperClaim { sample with keeperLossFen := -1 } ∧
    ¬ keeperClaim { sample with keeperLossFen := 0 } ∧
    keeperClaim { sample with keeperLossFen := 1 } ∧
    (¬ itemExemption { sample with itemCause := false } ∧
      keeperClaim { sample with itemCause := false }) ∧
    (itemExemption { sample with keeperCause := false } ∧
      ¬ keeperClaim { sample with keeperCause := false }) := by
  simp [sample, itemExemption, keeperClaim,
    omission, keeperException] <;> decide

/--
Crossed counterexamples for actual knowledge, constructive
knowledge and remedial measures.

Neither knowledge alone nor failure to remedy alone is a
sufficient statutory exception.
-/
theorem knowledge_witnesses :
    keeperClaim sample ∧
    ¬ keeperClaim { sample with knows := true } ∧
    ¬ keeperClaim { sample with shouldKnow := true } ∧
    ¬ keeperClaim
      { sample with knows := true, shouldKnow := true } ∧
    keeperClaim { sample with remedyTaken := true } ∧
    keeperClaim
      { sample with knows := true, remedyTaken := true } ∧
    keeperClaim
      { sample with
        shouldKnow := true
        remedyTaken := true } ∧
    itemExemption { sample with knows := true } ∧
    itemExemption { sample with shouldKnow := true } := by
  simp [sample, itemExemption, keeperClaim,
    omission, keeperException] <;> decide

end CnLaw.Semantics.CustodyNotice
