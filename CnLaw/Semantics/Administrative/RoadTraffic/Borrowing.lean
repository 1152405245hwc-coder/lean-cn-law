import CnLaw.Kernel.Norm
import CnLaw.Generated.Administrative.RoadTrafficSafetyLaw
import CnLaw.Generated.Administrative.RoadTrafficSafetyLawImpl

/-! Ordinary road-segment pilot for Law Art. 57 and Regulations Art. 70(2).
The two roles are a non-motor vehicle travelling along the road and a motor
vehicle that may encounter the same borrowing manoeuvre. Separate rules
govern junctions, special controls, crossings, and priority between rules. -/

namespace CnLaw.Semantics.RoadTrafficBorrowing

inductive Fact where
  | yes
  | no
  | unknown
  deriving DecidableEq, Repr

def Fact.both : Fact → Fact → Fact
  | .no, _ | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .unknown

inductive RoadContext where
  | ordinarySegment
  | outsideTrial
  | unknown
  deriving DecidableEq, Repr

inductive LaneState where
  | absent
  | usable
  | blockedByOccupation
  | unusableOtherReason
  | presentUnknownAccess
  | unknown
  deriving DecidableEq, Repr

def LaneState.exists : LaneState → Fact
  | .absent => .no
  | .unknown => .unknown
  | _ => .yes

def LaneState.blockedByOccupationFact : LaneState → Fact
  | .blockedByOccupation => .yes
  | .presentUnknownAccess | .unknown => .unknown
  | _ => .no

inductive Progress where
  | outsideAffectedPart
  | withinAffectedPart
  | pastAffectedPart
  | unknown
  deriving DecidableEq, Repr

def Progress.within : Progress → Fact
  | .withinAffectedPart => .yes
  | .unknown => .unknown
  | _ => .no

def Progress.past : Progress → Fact
  | .pastAffectedPart => .yes
  | .unknown => .unknown
  | _ => .no

structure TrafficScenario where
  context : RoadContext
  lane : LaneState
  progress : Progress
  adjacentMotorLane : Fact
  borrowedForThisOccupation : Fact
  motorEncountersThisBorrowing : Fact
  deriving DecidableEq, Repr

inductive Action where
  | useNonMotorLane
  | borrowAdjacentMotorLane
  | promptlyReturnToNonMotorLane
  | slowAndYield
  deriving DecidableEq, Repr

def Action.citation : Action → Loc
  | .useNonMotorLane => ⟨Generated.RoadTrafficSafetyLaw.sec_57, "1", some 0⟩
  | _ => ⟨Generated.RoadTrafficSafetyLawImpl.sec_70, "2", some 1⟩

def Action.kind : Action → NKind
  | .borrowAdjacentMotorLane => .permission
  | _ => .duty

inductive Outcome where
  | applies
  | triggerAbsent
  | unknownFacts
  | outOfScope
  deriving DecidableEq, Repr

private def borrowingCondition (s : TrafficScenario) : Fact :=
  s.lane.blockedByOccupationFact.both (s.progress.within.both s.adjacentMotorLane)

-- The encounter branch uses the bounded reading of Art. 70(2) within the
-- affected part. The return branch uses the history of that same occupation.
private def trigger (s : TrafficScenario) : Action → Fact
  | .useNonMotorLane => s.lane.exists
  | .borrowAdjacentMotorLane => borrowingCondition s
  | .promptlyReturnToNonMotorLane => s.borrowedForThisOccupation.both s.progress.past
  | .slowAndYield =>
    (borrowingCondition s).both
      (s.borrowedForThisOccupation.both s.motorEncountersThisBorrowing)

/-- Assess one identified rule. Priority and the overall permissibility of a
manoeuvre require additional evidence and have no inferred value here. -/
def assess (s : TrafficScenario) (action : Action) : Outcome :=
  match s.context with
  | .outsideTrial => .outOfScope
  | .unknown => .unknownFacts
  | .ordinarySegment =>
    match trigger s action with
    | .yes => .applies
    | .no => .triggerAbsent
    | .unknown => .unknownFacts

private theorem both_yes (a b : Fact) : a.both b = .yes ↔ a = .yes ∧ b = .yes := by
  cases a <;> cases b <;> decide

private theorem assessed_applies (s : TrafficScenario) (a : Action) :
    assess s a = .applies ↔ s.context = .ordinarySegment ∧ trigger s a = .yes := by
  cases hc : s.context <;> cases hf : trigger s a <;> simp [assess, hc, hf]

theorem pilot_citations_in_force (a : Action) : a.citation.inForce = true := by
  cases a <;> decide

theorem borrow_permission_iff (s : TrafficScenario) :
    assess s .borrowAdjacentMotorLane = .applies ↔
      s.context = .ordinarySegment ∧ s.lane = .blockedByOccupation ∧
      s.progress = .withinAffectedPart ∧ s.adjacentMotorLane = .yes := by
  have hl : s.lane.blockedByOccupationFact = .yes ↔ s.lane = .blockedByOccupation := by
    cases s.lane <;> decide
  have hp : s.progress.within = .yes ↔ s.progress = .withinAffectedPart := by
    cases s.progress <;> decide
  simp [assessed_applies, trigger, borrowingCondition, both_yes, hl, hp]

theorem return_duty_iff (s : TrafficScenario) :
    assess s .promptlyReturnToNonMotorLane = .applies ↔
      s.context = .ordinarySegment ∧
      s.borrowedForThisOccupation = .yes ∧ s.progress = .pastAffectedPart := by
  have hp : s.progress.past = .yes ↔ s.progress = .pastAffectedPart := by
    cases s.progress <;> decide
  simp [assessed_applies, trigger, both_yes, hp]

theorem yield_duty_iff (s : TrafficScenario) :
    assess s .slowAndYield = .applies ↔
      assess s .borrowAdjacentMotorLane = .applies ∧
      s.borrowedForThisOccupation = .yes ∧ s.motorEncountersThisBorrowing = .yes := by
  simp [assessed_applies, trigger, both_yes, and_assoc]

theorem ordinary_lane_duty_when_usable (s : TrafficScenario)
    (context : s.context = .ordinarySegment) (usable : s.lane = .usable) :
    assess s .useNonMotorLane = .applies := by
  simp [assess, trigger, context, usable, LaneState.exists]

theorem unknown_encounter (s : TrafficScenario)
    (permission : assess s .borrowAdjacentMotorLane = .applies)
    (borrowed : s.borrowedForThisOccupation = .yes)
    (encounter : s.motorEncountersThisBorrowing = .unknown) :
    assess s .slowAndYield = .unknownFacts := by
  obtain ⟨context, conditions⟩ := (assessed_applies s .borrowAdjacentMotorLane).mp permission
  simp [assess, trigger, context, show borrowingCondition s = .yes from conditions,
    borrowed, encounter, Fact.both]

private def encountered : TrafficScenario :=
  ⟨.ordinarySegment, .blockedByOccupation, .withinAffectedPart, .yes, .yes, .yes⟩

example : assess { encountered with
    lane := .usable
    progress := .outsideAffectedPart
    borrowedForThisOccupation := .no
    motorEncountersThisBorrowing := .no }
    .useNonMotorLane = .applies := by decide
example : assess { encountered with
    lane := .unusableOtherReason
    borrowedForThisOccupation := .no
    motorEncountersThisBorrowing := .no } .borrowAdjacentMotorLane = .triggerAbsent := by decide
example : assess { encountered with
    lane := .absent
    borrowedForThisOccupation := .no
    motorEncountersThisBorrowing := .no } .borrowAdjacentMotorLane = .triggerAbsent := by decide
example : assess { encountered with
    adjacentMotorLane := .no
    borrowedForThisOccupation := .no
    motorEncountersThisBorrowing := .no } .borrowAdjacentMotorLane = .triggerAbsent := by decide
example : assess { encountered with
    progress := .pastAffectedPart
    motorEncountersThisBorrowing := .no }
    .borrowAdjacentMotorLane = .triggerAbsent := by decide
example : assess { encountered with
    progress := .pastAffectedPart
    motorEncountersThisBorrowing := .no }
    .promptlyReturnToNonMotorLane = .applies := by decide
example : assess { encountered with
    lane := .presentUnknownAccess
    borrowedForThisOccupation := .unknown
    motorEncountersThisBorrowing := .unknown } .borrowAdjacentMotorLane = .unknownFacts := by decide
example : assess { encountered with motorEncountersThisBorrowing := .unknown } .slowAndYield =
    .unknownFacts := by decide
example : assess { encountered with context := .unknown } .borrowAdjacentMotorLane =
    .unknownFacts := by decide
example : assess { encountered with context := .outsideTrial } .slowAndYield = .outOfScope := by decide

/-- Art. 70(2), 2017 Regulations: on the same ordinary segment, borrowing is
permitted on both inputs. Only the second input establishes that the motor
vehicle encounters the borrowing. The conclusion concerns this rule only. -/
theorem road_traffic_encounter_boundary :
    let notEncountered : TrafficScenario :=
      ⟨.ordinarySegment, .blockedByOccupation, .withinAffectedPart,
        .yes, .yes, .no⟩
    let encountered := { notEncountered with motorEncountersThisBorrowing := .yes }
    assess notEncountered .borrowAdjacentMotorLane = .applies ∧
    assess encountered .borrowAdjacentMotorLane = .applies ∧
    assess notEncountered .slowAndYield = .triggerAbsent ∧
    assess encountered .slowAndYield = .applies := by decide

end CnLaw.Semantics.RoadTrafficBorrowing
