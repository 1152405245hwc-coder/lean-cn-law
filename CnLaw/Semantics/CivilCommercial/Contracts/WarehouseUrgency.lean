import Std
import CnLaw.Kernel.Interpretation

/-!
# Warehouse urgency under Article 913 of the PRC Civil Code

Source: PRC Civil Code, adopted on 2020-05-28,
effective from 2021-01-01.
https://www.court.gov.cn/zixun/xiangqing/233181.html

Article 913 distinguishes the duty to demand necessary
disposition, permission for necessary emergency disposition,
and the duty of timely subsequent notification.

Articles 912 and 917 are adjacent but distinct rules.

Urgency, necessity, danger and timeliness are externally
assessed facts. This module does not determine damages,
allocate costs or establish a general immunity.
-/

namespace CnLaw.Semantics.WarehouseUrgency

inductive Recipient where
  | none
  | depositor
  | receiptHolder
  | other
  deriving DecidableEq, Repr

inductive PostTiming where
  | none
  | before
  | afterTimely
  | afterLate
  deriving DecidableEq, Repr

structure Facts where
  admitted : Bool
  discovered : Bool
  deterioration : Bool
  otherDamage : Bool
  threatensOtherStorage : Bool
  urgent : Bool
  necessary : Bool
  acted : Bool
  demandTo : Recipient
  demandsNecessaryDisposition : Bool
  noticeTo : Recipient
  noticeTimely : Bool
  noticeDescribesDamage : Bool
  postTo : Recipient
  postTiming : PostTiming
  postDescribesSituation : Bool
  deriving Repr

/-- Either statutory recipient is sufficient. -/
def eligible (r : Recipient) : Prop :=
  r = .depositor ∨ r = .receiptHolder

/-- Discovery of deterioration or other damage to admitted goods. -/
def damageTrigger (f : Facts) : Prop :=
  f.admitted = true ∧
  f.discovered = true ∧
  (f.deterioration = true ∨ f.otherDamage = true)

/-- Article 912: ordinary timely notification. -/
def noticeDuty (f : Facts) : Prop :=
  damageTrigger f

/-- Article 913: first-sentence demand duty. -/
def demandDuty (f : Facts) : Prop :=
  damageTrigger f ∧
  f.threatensOtherStorage = true

/--
Alternative procedural reading:
ordinary demand is required in the nonurgent branch.
This does not make prior demand a condition of emergency
permission.
-/
def ordinaryDemandDuty (f : Facts) : Prop :=
  demandDuty f ∧ f.urgent = false

/-- Article 913 permits only necessary emergency disposition. -/
def emergencyPermission (f : Facts) : Prop :=
  demandDuty f ∧
  f.urgent = true ∧
  f.necessary = true

/--
Protective reading of the subsequent-notification duty:
actual disposition in the qualifying emergency triggers
notification even if its necessity is disputed or absent.
-/
def postDuty (f : Facts) : Prop :=
  demandDuty f ∧
  f.urgent = true ∧
  f.acted = true

/--
Narrow alternative reading: the express subsequent duty
is attached only to authorized emergency disposition.
-/
def authorizedPostDuty (f : Facts) : Prop :=
  emergencyPermission f ∧ f.acted = true

/-- A demand must request necessary disposition. -/
def properDemand (f : Facts) : Prop :=
  eligible f.demandTo ∧
  f.demandsNecessaryDisposition = true

/-- The notification required by Article 912. -/
def properNotice (f : Facts) : Prop :=
  eligible f.noticeTo ∧
  f.noticeTimely = true ∧
  f.noticeDescribesDamage = true

/-- A timely notification after disposition, describing the situation. -/
def properPost (f : Facts) : Prop :=
  eligible f.postTo ∧
  f.postTiming = .afterTimely ∧
  f.postDescribesSituation = true

/--
Only the positive compensation ground in Article 917,
not the complete liability and exemption analysis.
-/
structure LossFacts where
  inStoragePeriod : Bool
  poorCustodyCausedDamageOrLoss : Bool
  deriving Repr

def positiveGround917 (l : LossFacts) : Prop :=
  l.inStoragePeriod = true ∧
  l.poorCustodyCausedDamageOrLoss = true

/-- Representative theorem covering all three Article 913 branches. -/
theorem art913_rules (f : Facts) :
    (demandDuty f ↔
      (f.admitted = true ∧
       f.discovered = true ∧
       (f.deterioration = true ∨ f.otherDamage = true)) ∧
      f.threatensOtherStorage = true) ∧
    (emergencyPermission f ↔
      demandDuty f ∧
      f.urgent = true ∧
      f.necessary = true) ∧
    (postDuty f ↔
      demandDuty f ∧
      f.urgent = true ∧
      f.acted = true) ∧
    (authorizedPostDuty f ↔
      emergencyPermission f ∧ f.acted = true) := by
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- Either damage type suffices; absence of both does not. -/
theorem damage_kind_boundary (f : Facts)
    (ha : f.admitted = true)
    (hd : f.discovered = true) :
    noticeDuty
      { f with deterioration := true, otherDamage := false } ∧
    noticeDuty
      { f with deterioration := false, otherDamage := true } ∧
    ¬ noticeDuty
      { f with deterioration := false, otherDamage := false } := by
  exact
    ⟨⟨ha, hd, Or.inl rfl⟩,
     ⟨ha, hd, Or.inr rfl⟩,
     by simp [noticeDuty, damageTrigger]⟩

/-- Article 913 requires admission and discovery. -/
theorem admission_discovery_boundary (f : Facts) :
    ¬ demandDuty { f with admitted := false } ∧
    ¬ demandDuty { f with discovered := false } := by
  simp [demandDuty, damageTrigger]

/-- Article 912 can apply without the Article 913 danger. -/
theorem no_danger_only_notice (f : Facts)
    (hd : damageTrigger f)
    (hn : f.threatensOtherStorage = false) :
    noticeDuty f ∧
    ¬ demandDuty f ∧
    ¬ emergencyPermission f ∧
    ¬ postDuty f := by
  have hn' : ¬ demandDuty f := by
    simp [demandDuty, hn]
  exact ⟨hd, hn', fun h => hn' h.1, fun h => hn' h.1⟩

/-- Changing only danger changes Article 913, not Article 912. -/
theorem danger_boundary (f : Facts)
    (hd : damageTrigger f) :
    noticeDuty { f with threatensOtherStorage := true } ∧
    noticeDuty { f with threatensOtherStorage := false } ∧
    demandDuty { f with threatensOtherStorage := true } ∧
    ¬ demandDuty { f with threatensOtherStorage := false } := by
  exact
    ⟨hd, hd, ⟨hd, rfl⟩,
     by simp [demandDuty]⟩

/-- Urgency changes permission, not the first-sentence trigger. -/
theorem urgency_boundary (f : Facts)
    (hg : demandDuty f)
    (hn : f.necessary = true) :
    emergencyPermission { f with urgent := true } ∧
    ¬ emergencyPermission { f with urgent := false } ∧
    demandDuty { f with urgent := true } ∧
    ordinaryDemandDuty { f with urgent := false } ∧
    ¬ ordinaryDemandDuty { f with urgent := true } := by
  exact
    ⟨⟨hg, rfl, hn⟩,
     by simp [emergencyPermission],
     hg,
     ⟨hg, rfl⟩,
     by simp [ordinaryDemandDuty]⟩

/--
Necessity limits authority. Under the protective reading,
unnecessary actual disposition does not erase notification.
The narrower reading gives a different result.
-/
theorem necessity_boundary (f : Facts)
    (hg : demandDuty f)
    (hu : f.urgent = true)
    (ha : f.acted = true) :
    emergencyPermission { f with necessary := true } ∧
    ¬ emergencyPermission { f with necessary := false } ∧
    postDuty { f with necessary := false } ∧
    ¬ authorizedPostDuty { f with necessary := false } := by
  exact
    ⟨⟨hg, hu, rfl⟩,
     by simp [emergencyPermission],
     ⟨hg, hu, ha⟩,
     by simp [authorizedPostDuty, emergencyPermission]⟩

/-- Permission does not imply actual disposition. -/
theorem action_boundary (f : Facts)
    (hp : emergencyPermission f) :
    emergencyPermission { f with acted := false } ∧
    postDuty { f with acted := true } ∧
    ¬ postDuty { f with acted := false } := by
  exact
    ⟨hp, ⟨hp.1, hp.2.1, rfl⟩,
     by simp [postDuty]⟩

/-- Prior demand is not a condition of emergency permission. -/
theorem permission_without_prior_demand (f : Facts)
    (hp : emergencyPermission f) :
    emergencyPermission { f with demandTo := .none } ∧
    ¬ properDemand { f with demandTo := .none } := by
  exact ⟨hp, by simp [properDemand, eligible]⟩

/-- Both statutory recipients qualify; mere contact does not. -/
theorem demand_recipient_content_boundary (f : Facts) :
    properDemand
      { f with demandTo := .depositor,
               demandsNecessaryDisposition := true } ∧
    properDemand
      { f with demandTo := .receiptHolder,
               demandsNecessaryDisposition := true } ∧
    ¬ properDemand
      { f with demandTo := .other,
               demandsNecessaryDisposition := true } ∧
    ¬ properDemand
      { f with demandTo := .depositor,
               demandsNecessaryDisposition := false } := by
  simp [properDemand, eligible]

/-- Article 912 notification has independent fulfillment conditions. -/
theorem ordinary_notice_boundary (f : Facts) :
    properNotice
      { f with noticeTo := .receiptHolder,
               noticeTimely := true,
               noticeDescribesDamage := true } ∧
    ¬ properNotice
      { f with noticeTo := .receiptHolder,
               noticeTimely := false,
               noticeDescribesDamage := true } ∧
    ¬ properNotice
      { f with noticeTo := .other,
               noticeTimely := true,
               noticeDescribesDamage := true } := by
  simp [properNotice, eligible]

/-- Before, late and absent notification do not satisfy the post duty. -/
theorem post_timing_boundary (f : Facts)
    (hr : eligible f.postTo)
    (hc : f.postDescribesSituation = true) :
    properPost { f with postTiming := .afterTimely } ∧
    ¬ properPost { f with postTiming := .before } ∧
    ¬ properPost { f with postTiming := .afterLate } ∧
    ¬ properPost { f with postTiming := .none } := by
  exact
    ⟨⟨hr, rfl, hc⟩,
     by simp [properPost],
     by simp [properPost],
     by simp [properPost]⟩

/-- Subsequent notification requires an eligible recipient and content. -/
theorem post_recipient_content_boundary (f : Facts) :
    properPost
      { f with postTo := .depositor,
               postTiming := .afterTimely,
               postDescribesSituation := true } ∧
    properPost
      { f with postTo := .receiptHolder,
               postTiming := .afterTimely,
               postDescribesSituation := true } ∧
    ¬ properPost
      { f with postTo := .other,
               postTiming := .afterTimely,
               postDescribesSituation := true } ∧
    ¬ properPost
      { f with postTo := .receiptHolder,
               postTiming := .afterTimely,
               postDescribesSituation := false } := by
  simp [properPost, eligible]

/-- A compliant ordinary notification does not replace a later notice. -/
theorem notice_not_post (f : Facts)
    (hn : properNotice f)
    (hp : postDuty f) :
    properNotice { f with postTiming := .before } ∧
    postDuty { f with postTiming := .before } ∧
    ¬ properPost { f with postTiming := .before } := by
  exact ⟨hn, hp, by simp [properPost]⟩

/--
Article 913 permission is compatible with either presence
or absence of the positive Article 917 compensation ground.
-/
theorem compensation_independent (f : Facts)
    (hp : emergencyPermission f)
    (l : LossFacts)
    (hs : l.inStoragePeriod = true) :
    (emergencyPermission f ∧
      positiveGround917
        { l with poorCustodyCausedDamageOrLoss := true }) ∧
    (emergencyPermission f ∧
      ¬ positiveGround917
        { l with poorCustodyCausedDamageOrLoss := false }) := by
  exact
    ⟨⟨hp, hs, rfl⟩,
     ⟨hp, by simp [positiveGround917]⟩⟩

open CnLaw.Interpretation

/-- Compare readings on the same discovered damage to admitted goods.
Danger, urgency and necessity remain inputs to the rules. -/
private def comparison (key title : String) (method : Method)
    (rule : Facts → Prop) : Candidate Facts where
  id := key
  provisionId := "cn_03_001:913"
  methods := [method]
  basis := {
    kind := .counterfactualOrDraft
    sourceTitle := title
    scopeNote := "Article 913 comparison for legal review only."
  }
  status := .unverified
  applies := damageTrigger
  holds := rule

def demandCandidate : Candidate Facts :=
  comparison "warehouse-demand" "Art. 913 sentence 1 in isolation"
    .literal demandDuty

def ordinaryDemandCandidate : Candidate Facts :=
  comparison "warehouse-ordinary-demand" "Art. 913 emergency procedure as a substitute"
    .systematic ordinaryDemandDuty

def postCandidate : Candidate Facts :=
  comparison "warehouse-post" "Art. 913 notice to protect recipients after action"
    .purposive postDuty

def authorizedPostCandidate : Candidate Facts :=
  comparison "warehouse-authorized-post" "Art. 913 notice linked to authorized action"
    .systematic authorizedPostDuty

/-- The custodian acted in an emergency, but the measure was unnecessary. -/
def emergencyWitness : Facts where
  admitted := true
  discovered := true
  deterioration := true
  otherDamage := false
  threatensOtherStorage := true
  urgent := true
  necessary := false
  acted := true
  demandTo := .none
  demandsNecessaryDisposition := false
  noticeTo := .none
  noticeTimely := false
  noticeDescribesDamage := false
  postTo := .none
  postTiming := .none
  postDescribesSituation := false

private theorem witness_damage : damageTrigger emergencyWitness :=
  ⟨rfl, rfl, Or.inl rfl⟩

/-- Keep the emergency but make the measure necessary to isolate demand. -/
theorem demand_disagreement :
    DisagreeOn damageTrigger demandCandidate.holds ordinaryDemandCandidate.holds := by
  let f := { emergencyWitness with necessary := true }
  have h := urgency_boundary f ⟨witness_damage, rfl⟩ rfl
  exact ⟨f, witness_damage, Or.inl ⟨h.2.2.1, h.2.2.2.2⟩⟩

theorem post_disagreement :
    DisagreeOn damageTrigger postCandidate.holds authorizedPostCandidate.holds := by
  have h := necessity_boundary emergencyWitness ⟨witness_damage, rfl⟩ rfl rfl
  exact ⟨emergencyWitness, witness_damage, Or.inl h.2.2⟩

theorem candidates_not_current :
    demandCandidate.isCurrent = false ∧ ordinaryDemandCandidate.isCurrent = false ∧
    postCandidate.isCurrent = false ∧ authorizedPostCandidate.isCurrent = false :=
  ⟨rfl, rfl, rfl, rfl⟩

end CnLaw.Semantics.WarehouseUrgency
