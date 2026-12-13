import CnLaw.Semantics.Procedural.StatutoryPeriods.DayCount

namespace CnLaw.Semantics.StatutoryPeriods

open CnLaw.TimePeriod

/-! 《集会游行示威法》第 31 条。拘留处罚申诉、裁决和起诉的三个触发日。 -/
namespace Assemblies

inductive Detention where
  | article28Paragraph2 | article30 | other
  deriving DecidableEq, Repr

structure Chain where
  penaltyNotice : Nat
  complaintFiled : Nat
  complaintReceived : Nat
  ruling : Nat
  rulingNotice : Nat
  suit : Nat

/-- The full appeal-then-suit route for objections at both stages. -/
def timely (basis : Detention) (c : Chain) : Bool :=
  basis != .other && within 5 c.penaltyNotice c.complaintFiled &&
  decide (c.complaintFiled ≤ c.complaintReceived) &&
  within 5 c.complaintReceived c.ruling && decide (c.ruling ≤ c.rulingNotice) &&
  within 5 c.rulingNotice c.suit

theorem elapsed_bound (b : Detention) (c : Chain) (h : timely b c) :
    c.suit ≤ c.penaltyNotice + 15 + (c.complaintReceived - c.complaintFiled) +
      (c.rulingNotice - c.ruling) ∧ c.penaltyNotice ≤ c.suit := by
  simp only [timely, Bool.and_eq_true, within_iff, decide_eq_true_eq] at h
  omega

theorem sharp_bound (start transit service : Nat) :
    timely .article30 ⟨start, start + 5, start + 5 + transit,
      start + 10 + transit, start + 10 + transit + service,
      start + 15 + transit + service⟩ = true := by
  simp [timely, within]
  omega

theorem other_detention (c : Chain) : timely .other c = false := by
  simp [timely]

end Assemblies

/-! 《社区矫正法》第 49 条。暂予监外执行且收监事由已核定，决定、送达和执行分别核查。 -/
namespace CommunityCorrection

inductive Authority where
  | court | police | prisonAdministration
  deriving DecidableEq, Repr

inductive Executor where
  | police | prison
  deriving DecidableEq, Repr

def recommendation (executionArea originalAuthority copiedToProcuratorate : Bool) :=
  (executionArea || originalAuthority) && copiedToProcuratorate

structure Decision where
  received : Nat
  issued : Nat
  servedCorrection : Bool
  servedPolice : Bool
  copiedProcuratorate : Bool

def complete (d : Decision) :=
  within 30 d.received d.issued && d.servedCorrection &&
  d.servedPolice && d.copiedProcuratorate

/-- A positive decision. Immediacy is assessed separately from the 30-day decision clock. -/
def performed (authority : Authority) (executor : Executor) (immediate : Bool) : Bool :=
  immediate && match authority with
    | .court | .police => executor == .police
    | .prisonAdministration => executor == .prison

theorem complete_iff (d : Decision) :
    complete d = true ↔ d.received ≤ d.issued ∧ d.issued ≤ d.received + 30 ∧
    d.servedCorrection ∧ d.servedPolice ∧ d.copiedProcuratorate := by
  simp [complete, and_assoc]

theorem routing_iff (a : Authority) (e : Executor) (i : Bool) :
    performed a e i = true ↔
      i ∧ ((a = .prisonAdministration ∧ e = .prison) ∨
      ((a = .court ∨ a = .police) ∧ e = .police)) := by
  cases a <;> cases e <;> simp [performed]

theorem independent_steps (a : Authority) (e : Executor) (start : Nat) :
    complete ⟨start, start + 30, true, true, true⟩ ∧ performed a e false = false := by
  simp [complete, performed]

end CommunityCorrection

/-! 《计量法》第 31 条。区分处罚决定的起诉范围和仅针对两类处罚的申请执行条件。 -/
namespace Metrology

inductive Penalty where
  | fine | confiscateIllegalGains | other
  deriving DecidableEq, Repr

def suitInTime (notice suit : Nat) := within 15 notice suit

/-- At a verified observation after receipt. Absence of suit and performance are facts. -/
def applyToCourt (p : Penalty) (notice now : Nat) (sued complied : Bool) :=
  p != .other && decide (notice + 15 < now) && !sued && !complied

theorem application_iff (p : Penalty) (n t : Nat) (s c : Bool) :
    applyToCourt p n t s c = true ↔
      (p = .fine ∨ p = .confiscateIllegalGains) ∧ n + 15 < t ∧ s = false ∧ c = false := by
  cases p <;> simp [applyToCourt, and_assoc]

theorem expiry_boundary (n : Nat) :
    suitInTime n (n + 15) ∧ applyToCourt .fine n (n + 15) false false = false ∧
    suitInTime n (n + 16) = false ∧ applyToCourt .fine n (n + 16) false false := by
  simp [suitInTime, within, applyToCourt]

end Metrology

/-! 《土地管理法》第 83 条。对已责令限期拆除的案件区分制止续建和申请强制执行。 -/
namespace Land

structure Record where
  received : Nat
  observed : Nat
  buildingContinues : Bool
  sued : Bool
  removed : Bool

def mayStop (r : Record) :=
  decide (r.received ≤ r.observed) && r.buildingContinues

def maySueUnderArticle (r : Record) := within 15 r.received r.observed

def enforcementTrigger (r : Record) :=
  decide (r.received + 15 < r.observed) && !r.sued && !r.removed

theorem application_iff (r : Record) :
    enforcementTrigger r = true ↔ r.received + 15 < r.observed ∧
      r.sued = false ∧ r.removed = false := by
  simp [enforcementTrigger, and_assoc]

theorem stop_during_suit_window (r : Record) (work : r.buildingContinues)
    (h : maySueUnderArticle r) : mayStop r ∧ enforcementTrigger r = false := by
  simp only [maySueUnderArticle, within_iff] at h
  have late : ¬ r.received + 15 < r.observed := by omega
  simp [mayStop, work, h.1, enforcementTrigger, late]

theorem stopping_is_not_removal (r : Record) (late : r.received + 15 < r.observed)
    (noSuit : r.sued = false) (stillThere : r.removed = false) :
    enforcementTrigger {r with buildingContinues := false} ∧
      mayStop {r with buildingContinues := false} = false := by
  simp [enforcementTrigger, late, noSuit, stillThere, mayStop]

end Land

/-! 《国际刑事司法协助法》第 33 条。在境内的证人或鉴定人。期限适用、特殊原因由外部认定。 -/
namespace JudicialAssistance

inductive Clock where
  | treaty (lastDay : Nat)
  | notice (noLongerNeeded : Nat)
  | awaitingNotice
  deriving DecidableEq, Repr

def expired (now : Nat) : Clock → Bool
  | .treaty lastDay => decide (lastDay < now)
  | .notice day => decide (day + 15 < now)
  | .awaitingNotice => false

structure Stay where
  now : Nat
  clock : Clock
  forceMajeure : Bool
  otherSpecialCause : Bool
  postEntryCompulsion : Bool

/-- Both exceptions denote a cause that prevented departure. -/
def protection (s : Stay) :=
  !expired s.now s.clock || s.forceMajeure || s.otherSpecialCause

/-- First component addresses pre-entry crimes only. Second tracks the liberty guarantee. -/
def guarantees (s : Stay) : Bool × Bool :=
  (protection s, protection s && !s.postEntryCompulsion)

theorem split_iff (s : Stay) :
    guarantees s = (true, false) ↔
      (!expired s.now s.clock || s.forceMajeure || s.otherSpecialCause) = true ∧
        s.postEntryCompulsion := by
  unfold guarantees
  change (protection s, protection s && !s.postEntryCompulsion) = (true, false) ↔
    protection s = true ∧ s.postEntryCompulsion
  cases protection s <;> cases s.postEntryCompulsion <;> decide

theorem expiry_iff (s : Stay) :
    protection s = false ↔ expired s.now s.clock ∧ s.forceMajeure = false ∧
      s.otherSpecialCause = false := by
  simp [protection, and_assoc]

theorem distinct_anchors (notice last now : Nat)
    (h : notice + 15 < now) (t : now ≤ last) :
    expired now (.notice notice) ∧ expired now (.treaty last) = false := by
  simp [expired, h, Nat.not_lt.mpr t]

end JudicialAssistance

end CnLaw.Semantics.StatutoryPeriods
