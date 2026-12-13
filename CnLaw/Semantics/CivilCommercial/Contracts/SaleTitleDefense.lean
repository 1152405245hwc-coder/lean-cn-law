import Std
import CnLaw.Kernel.Interpretation

/-!
# SaleTitleDefense

PRC Civil Code, Articles 612–614.
Adopted 2020-05-28; effective 2021-01-01.

Official source:
https://www.court.gov.cn/zixun/xiangqing/233181.html

Amounts are exact integer fen.
Legal and evidentiary assessments are external factual inputs.

Article 612's title-warranty duty, Article 613's exemption,
and Article 614's payment suspension are kept distinct.

The relationship between Articles 613 and 614 is retained
as an unverified interpretive comparison.
-/

namespace CnLaw.Semantics.SaleTitleDefense

open CnLaw.Interpretation

/-- Facts concerning the relevant third-party right in a sale. -/
structure TitleFacts where
  statutoryException : Bool
  knewAtContract : Bool
  shouldKnowAtContract : Bool
  delivered : Bool
  thirdPartyRightAtDelivery : Bool
  learnedLater : Bool
  deriving DecidableEq, Repr

/-- Article 612, before applying Article 613. -/
def defaultTitleDuty (f : TitleFacts) : Prop :=
  f.statutoryException = false

/-- Article 613: actual or constructive knowledge at contracting. -/
def knowledgeExemption (f : TitleFacts) : Prop :=
  f.knewAtContract = true ∨
  f.shouldKnowAtContract = true

/-- Combined statutory title-warranty duty. -/
def titleDuty (f : TitleFacts) : Prop :=
  defaultTitleDuty f ∧ ¬ knowledgeExemption f

/-- Breach of this particular duty at delivery.

This is not a determination of contract validity,
damages, termination, or proprietary consequences.
-/
def titleBreach (f : TitleFacts) : Prop :=
  titleDuty f ∧
  f.delivered = true ∧
  f.thirdPartyRightAtDelivery = true

/-- Article 612: delivery breach with both Article 613
knowledge grounds absent. -/
theorem art612_delivery_breach
    (f : TitleFacts)
    (hk : f.knewAtContract = false)
    (hs : f.shouldKnowAtContract = false) :
    titleBreach f ↔
      f.statutoryException = false ∧
      f.delivered = true ∧
      f.thirdPartyRightAtDelivery = true := by
  simp [titleBreach, titleDuty, defaultTitleDuty,
    knowledgeExemption, hk, hs]

/-- Changing only the statutory exception changes the duty
when neither knowledge exemption applies. -/
theorem statutory_exception_flip
    (f : TitleFacts)
    (hk : f.knewAtContract = false)
    (hs : f.shouldKnowAtContract = false) :
    titleDuty { f with statutoryException := false } ∧
    ¬ titleDuty { f with statutoryException := true } := by
  simp [titleDuty, defaultTitleDuty,
    knowledgeExemption, hk, hs]

/-- Article 613: either knowledge ground suffices,
independently of the other. -/
theorem art613_knowledge_iff
    (f : TitleFacts)
    (he : f.statutoryException = false) :
    ¬ titleDuty f ↔
      (f.knewAtContract = true ∨
       f.shouldKnowAtContract = true) := by
  cases hk : f.knewAtContract <;>
    cases hs : f.shouldKnowAtContract <;>
    simp [titleDuty, defaultTitleDuty,
      knowledgeExemption, he, hk, hs]

/-- Actual knowledge alone changes the combined duty. -/
theorem actual_knowledge_flip
    (f : TitleFacts)
    (he : f.statutoryException = false)
    (hs : f.shouldKnowAtContract = false) :
    titleDuty { f with knewAtContract := false } ∧
    ¬ titleDuty { f with knewAtContract := true } := by
  simp [titleDuty, defaultTitleDuty,
    knowledgeExemption, he, hs]

/-- Constructive knowledge alone changes the combined duty. -/
theorem constructive_knowledge_flip
    (f : TitleFacts)
    (he : f.statutoryException = false)
    (hk : f.knewAtContract = false) :
    titleDuty { f with shouldKnowAtContract := false } ∧
    ¬ titleDuty { f with shouldKnowAtContract := true } := by
  simp [titleDuty, defaultTitleDuty,
    knowledgeExemption, he, hk]

/-- Later awareness cannot replace knowledge at contracting. -/
theorem later_knowledge_irrelevant
    (f : TitleFacts) :
    titleDuty { f with learnedLater := false } ↔
    titleDuty { f with learnedLater := true } := by
  rfl

/-- An existing duty does not itself establish a delivery breach. -/
theorem no_breach_without_delivery_or_right
    (f : TitleFacts)
    (h : f.delivered = false ∨
         f.thirdPartyRightAtDelivery = false) :
    ¬ titleBreach f := by
  intro hb
  rcases hb with ⟨_, hd, hr⟩
  rcases h with h | h
  · simp [h] at hd
  · simp [h] at hr

/-- Article 614 payment facts.

exactEvidence means legally sufficient evidence of
the relevant third-party right, not mere suspicion.

appropriateSecurity means the seller has actually
provided legally appropriate security.

dueFen is the currently payable, unpaid amount.
correspondingFen is the externally assessed corresponding
price exposure, before intersection with dueFen.
requestedFen is the proposed suspended payment.
-/
structure SuspensionFacts where
  title : TitleFacts
  exactEvidence : Bool
  appropriateSecurity : Bool
  dueFen : Int
  correspondingFen : Int
  requestedFen : Int
  deriving DecidableEq, Repr

/-- The textual Article 614 branch.

No automatic incorporation of Article 613's exemption
is made in this branch.
-/
def art614Literal (s : SuspensionFacts) : Prop :=
  s.exactEvidence = true ∧
  s.appropriateSecurity = false ∧
  0 < s.requestedFen ∧
  s.requestedFen ≤ s.correspondingFen ∧
  s.requestedFen ≤ s.dueFen

/-- Arithmetic intersection of the two price limits.

A nonpositive cap admits no positive suspension.
It is not a judicial valuation formula.
-/
def suspensionCap (s : SuspensionFacts) : Int :=
  if s.correspondingFen ≤ s.dueFen then
    s.correspondingFen
  else
    s.dueFen

/-- Article 614: exact equivalence with the smaller
of the two externally determined monetary limits. -/
theorem art614_iff_cap (s : SuspensionFacts) :
    art614Literal s ↔
      s.exactEvidence = true ∧
      s.appropriateSecurity = false ∧
      0 < s.requestedFen ∧
      s.requestedFen ≤ suspensionCap s := by
  have hb :
      s.requestedFen ≤ suspensionCap s ↔
        s.requestedFen ≤ s.correspondingFen ∧
        s.requestedFen ≤ s.dueFen := by
    unfold suspensionCap
    split <;> omega
  simp only [art614Literal, hb]

/-- Changing only appropriate security removes
the Article 614 textual payment defense. -/
theorem appropriate_security_flip
    (s : SuspensionFacts)
    (he : s.exactEvidence = true)
    (hp : 0 < s.requestedFen)
    (hc : s.requestedFen ≤ s.correspondingFen)
    (hd : s.requestedFen ≤ s.dueFen) :
    art614Literal
      { s with appropriateSecurity := false } ∧
    ¬ art614Literal
      { s with appropriateSecurity := true } := by
  simp [art614Literal, he, hp, hc, hd]

/-- Changing only evidentiary sufficiency changes
the textual defense when appropriate security is absent. -/
theorem exact_evidence_flip
    (s : SuspensionFacts)
    (hg : s.appropriateSecurity = false)
    (hp : 0 < s.requestedFen)
    (hc : s.requestedFen ≤ s.correspondingFen)
    (hd : s.requestedFen ≤ s.dueFen) :
    art614Literal { s with exactEvidence := true } ∧
    ¬ art614Literal { s with exactEvidence := false } := by
  simp [art614Literal, hg, hp, hc, hd]

/-- Corresponding-price boundary: one fen below,
exact equality, and one fen above.

When the boundary is one fen, its predecessor is zero
and therefore not a positive suspension.
-/
theorem corresponding_price_boundary
    (s : SuspensionFacts)
    (he : s.exactEvidence = true)
    (hg : s.appropriateSecurity = false)
    (hc : 0 < s.correspondingFen)
    (hd : s.correspondingFen ≤ s.dueFen) :
    (art614Literal
      { s with requestedFen := s.correspondingFen - 1 }
      ↔ 1 < s.correspondingFen) ∧
    art614Literal
      { s with requestedFen := s.correspondingFen } ∧
    ¬ art614Literal
      { s with requestedFen := s.correspondingFen + 1 } := by
  simp [art614Literal, he, hg] <;> omega

/-- Currently payable price boundary, including the
one-fen and zero-predecessor cases. -/
theorem due_price_boundary
    (s : SuspensionFacts)
    (he : s.exactEvidence = true)
    (hg : s.appropriateSecurity = false)
    (hd : 0 < s.dueFen)
    (hc : s.dueFen ≤ s.correspondingFen) :
    (art614Literal
      { s with requestedFen := s.dueFen - 1 }
      ↔ 1 < s.dueFen) ∧
    art614Literal
      { s with requestedFen := s.dueFen } ∧
    ¬ art614Literal
      { s with requestedFen := s.dueFen + 1 } := by
  simp [art614Literal, he, hg] <;> omega

/-- No positive suspension is admitted by nonpositive
price limits or a nonpositive requested amount. -/
theorem no_suspend_nonpositive
    (s : SuspensionFacts)
    (h : s.dueFen ≤ 0 ∨
         s.correspondingFen ≤ 0 ∨
         s.requestedFen ≤ 0) :
    ¬ art614Literal s := by
  intro hs
  rcases hs with ⟨_, _, hp, hc, hd⟩
  rcases h with h | h | h <;> omega

/-- Neither missing evidence nor appropriate security
can be cured by changing the requested amount alone. -/
theorem no_amount_cures_failed_gate
    (s : SuspensionFacts)
    (h : s.exactEvidence = false ∨
         s.appropriateSecurity = true)
    (amount : Int) :
    ¬ art614Literal { s with requestedFen := amount } := by
  rcases h with h | h <;>
    simp [art614Literal, h]

/-!
## Unverified interpretive comparison

The statute does not expressly resolve in Article 614
whether Article 612/613 duty exclusions also exclude
the payment defense.

Neither comparison candidate below is represented as
an authoritative or currently accepted interpretation.
-/

/-- Hypothesis linking the defense to the combined title duty. -/
def dutyLinkedSuspension (s : SuspensionFacts) : Prop :=
  art614Literal s ∧ titleDuty s.title

/-- Shared comparison domain; not an extra statutory condition. -/
def reviewDomain (s : SuspensionFacts) : Prop :=
  0 ≤ s.dueFen ∧
  0 ≤ s.correspondingFen ∧
  0 < s.requestedFen

def literalCandidate : Candidate SuspensionFacts where
  id := "sale-title-defense-literal-unverified"
  provisionId := "cn_03_001:614"
  methods := [.literal]
  basis := {
    kind := .counterfactualOrDraft
    sourceTitle := "Unverified Article 614 textual comparison"
    scopeNote := "Analytical hypothesis, not an authority."
  }
  status := .unverified
  applies := reviewDomain
  holds := art614Literal

def dutyLinkedCandidate : Candidate SuspensionFacts where
  id := "sale-title-defense-duty-linked-unverified"
  provisionId := "cn_03_001:614"
  methods := [.systematic]
  basis := {
    kind := .counterfactualOrDraft
    sourceTitle := "Unverified Articles 612–614 linked comparison"
    scopeNote := "Analytical hypothesis, not an authority."
  }
  status := .unverified
  applies := reviewDomain
  holds := dutyLinkedSuspension

private def reviewBase : SuspensionFacts where
  title := {
    statutoryException := false
    knewAtContract := false
    shouldKnowAtContract := false
    delivered := true
    thirdPartyRightAtDelivery := true
    learnedLater := false
  }
  exactEvidence := true
  appropriateSecurity := false
  dueFen := 500
  correspondingFen := 300
  requestedFen := 200

private def knowledgeWitness : SuspensionFacts :=
  { reviewBase with
    title := { reviewBase.title with knewAtContract := true } }

private def statutoryWitness : SuspensionFacts :=
  { reviewBase with
    title := { reviewBase.title with statutoryException := true } }

/-- A concrete ordinary case establishes nonvacuity. -/
theorem ordinary_case_nonvacuous :
    titleDuty reviewBase.title ∧
    titleBreach reviewBase.title ∧
    art614Literal reviewBase := by
  simp [reviewBase, titleDuty, defaultTitleDuty,
    knowledgeExemption, titleBreach, art614Literal]

/-- The candidate hypotheses agree in an ordinary case
and differ after changing only actual knowledge. -/
theorem knowledge_only_interpretive_flip :
    literalCandidate.holds reviewBase ∧
    dutyLinkedCandidate.holds reviewBase ∧
    literalCandidate.holds knowledgeWitness ∧
    ¬ dutyLinkedCandidate.holds knowledgeWitness := by
  simp [literalCandidate, dutyLinkedCandidate,
    dutyLinkedSuspension, knowledgeWitness, reviewBase,
    art614Literal, titleDuty, defaultTitleDuty,
    knowledgeExemption]

/-- Common-domain disagreement when contracting knowledge
excludes the title duty. -/
theorem knowledge_interpretive_disagreement :
    DisagreeOn reviewDomain
      literalCandidate.holds dutyLinkedCandidate.holds := by
  refine ⟨knowledgeWitness, ?_, Or.inl ⟨?_, ?_⟩⟩
  · simp [reviewDomain, knowledgeWitness, reviewBase]
  · simp [literalCandidate, art614Literal,
      knowledgeWitness, reviewBase]
  · simp [dutyLinkedCandidate, dutyLinkedSuspension,
      titleDuty, defaultTitleDuty, knowledgeExemption,
      knowledgeWitness, reviewBase]

/-- A statutory duty exception also distinguishes
the two comparison hypotheses. -/
theorem statutory_interpretive_disagreement :
    DisagreeOn reviewDomain
      literalCandidate.holds dutyLinkedCandidate.holds := by
  refine ⟨statutoryWitness, ?_, Or.inl ⟨?_, ?_⟩⟩
  · simp [reviewDomain, statutoryWitness, reviewBase]
  · simp [literalCandidate, art614Literal,
      statutoryWitness, reviewBase]
  · simp [dutyLinkedCandidate, dutyLinkedSuspension,
      titleDuty, defaultTitleDuty, knowledgeExemption,
      statutoryWitness, reviewBase]

/-- Neither hypothesis enters the current rule set. -/
theorem candidates_not_current :
    literalCandidate.isCurrent = false ∧
    dutyLinkedCandidate.isCurrent = false := by
  exact ⟨rfl, rfl⟩

end CnLaw.Semantics.SaleTitleDefense
