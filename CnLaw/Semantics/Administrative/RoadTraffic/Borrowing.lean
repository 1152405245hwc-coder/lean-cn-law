import CnLaw.Kernel.Norm
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Generated.Administrative.RoadTrafficSafetyLaw
import CnLaw.Generated.Administrative.RoadTrafficSafetyLawImpl

/-! Ordinary road-segment pilot for Law Art. 57 and Regulations Art. 70(2).
The two roles are a non-motor vehicle travelling along the road and a motor
vehicle that may encounter the same borrowing manoeuvre. Separate rules
govern junctions, special controls, crossings, and priority between rules. -/

namespace CnLaw.Semantics.RoadTrafficBorrowing

@[legal_auxiliary "通用 Kleene 三值真值类型，用于表达外部事实成立、否定与未知，不单独对应特定法条"]
inductive Fact where
  | yes
  | no
  | unknown
  deriving DecidableEq, Repr

@[legal_auxiliary "Kleene 三值逻辑合取纯计算辅助函数"]
def Fact.both : Fact → Fact → Fact
  | .no, _ | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .unknown

@[legal_auxiliary "试点适用范围标记，区分普通路段、试点外场景与未知场景"]
inductive RoadContext where
  | ordinarySegment
  | outsideTrial
  | unknown
  deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive LaneState where
  | absent
  | usable
  | blockedByOccupation
  | unusableOtherReason
  | presentUnknownAccess
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "非机动车道缺失情形用于对照非机动车道存在前提"] LaneState.absent
attribute [legal_auxiliary "非因占用导致无法通行情形用于排除条例70(2)占用前提"] LaneState.unusableOtherReason
attribute [legal_auxiliary "车道存在但通行状态未知用于三值认识边界"] LaneState.presentUnknownAccess
attribute [legal_auxiliary "车道状态未知用于三值认识边界"] LaneState.unknown

@[legal_model] def LaneState.exists : LaneState → Fact
  | .absent => .no
  | .unknown => .unknown
  | _ => .yes

@[legal_model] def LaneState.blockedByOccupationFact : LaneState → Fact
  | .blockedByOccupation => .yes
  | .presentUnknownAccess | .unknown => .unknown
  | _ => .no

@[legal_model, legal_non_action] inductive Progress where
  | outsideAffectedPart
  | withinAffectedPart
  | pastAffectedPart
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "未进入受阻段用于排除借道与驶回触发条件"] Progress.outsideAffectedPart
attribute [legal_auxiliary "行进阶段未知用于三值认识边界"] Progress.unknown

@[legal_model] def Progress.within : Progress → Fact
  | .withinAffectedPart => .yes
  | .unknown => .unknown
  | _ => .no

@[legal_model] def Progress.past : Progress → Fact
  | .pastAffectedPart => .yes
  | .unknown => .unknown
  | _ => .no

@[legal_model] structure TrafficScenario where
  context : RoadContext
  lane : LaneState
  progress : Progress
  adjacentMotorLane : Fact
  borrowedForThisOccupation : Fact
  motorEncountersThisBorrowing : Fact
  deriving DecidableEq, Repr

@[legal_model, legal_non_action] inductive Action where
  | useNonMotorLane
  | borrowAdjacentMotorLane
  | promptlyReturnToNonMotorLane
  | slowAndYield
  deriving DecidableEq, Repr

@[legal_model] def Action.citation : Action → Loc
  | .useNonMotorLane => ⟨Generated.RoadTrafficSafetyLaw.sec_57, "1", some 0⟩
  | _ => ⟨Generated.RoadTrafficSafetyLawImpl.sec_70, "2", some 1⟩

@[legal_model] def Action.kind : Action → NKind
  | .borrowAdjacentMotorLane => .permission
  | _ => .duty

@[legal_auxiliary "通用规则评估结果枚举，区分适用、触发条件不满足、事实未知与超出试点范围"]
inductive Outcome where
  | applies
  | triggerAbsent
  | unknownFacts
  | outOfScope
  deriving DecidableEq, Repr

@[legal_model] private def borrowingCondition (s : TrafficScenario) : Fact :=
  s.lane.blockedByOccupationFact.both (s.progress.within.both s.adjacentMotorLane)

-- The encounter branch uses the bounded reading of Art. 70(2) within the
-- affected part. The return branch uses the history of that same occupation.
@[legal_model] private def trigger (s : TrafficScenario) : Action → Fact
  | .useNonMotorLane => s.lane.exists
  | .borrowAdjacentMotorLane => borrowingCondition s
  | .promptlyReturnToNonMotorLane => s.borrowedForThisOccupation.both s.progress.past
  | .slowAndYield =>
    (borrowingCondition s).both
      (s.borrowedForThisOccupation.both s.motorEncountersThisBorrowing)

/-- Assess one identified rule. Priority and the overall permissibility of a
manoeuvre require additional evidence and have no inferred value here. -/
@[legal_model] def assess (s : TrafficScenario) (action : Action) : Outcome :=
  match s.context with
  | .outsideTrial => .outOfScope
  | .unknown => .unknownFacts
  | .ordinarySegment =>
    match trigger s action with
    | .yes => .applies
    | .no => .triggerAbsent
    | .unknown => .unknownFacts

@[legal_source] def sourceLaw57p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 57, "1"⟩
  quotation := "驾驶非机动车在道路上行驶应当遵守有关交通安全的规定。非机动车应当在非机动车道内行驶；在没有非机动车道的道路上，应当靠车行道的右侧行驶。"

@[legal_source] def sourceReg70p2 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 70, "2"⟩
  quotation := "因非机动车道被占用无法在本车道内行驶的非机动车，可以在受阻的路段借用相邻的机动车道行驶，并在驶过被占用路段后迅速驶回非机动车道。机动车遇此情况应当减速让行。"

@[legal_model] def borrowingModelBinding :
    LegalModel ((TrafficScenario → Action → Outcome) × (Action → Loc) × (Action → NKind)) :=
  ⟨{ source := sourceLaw57p1
     methods := [.literal, .systematic]
     conclusion := "普通路段上分别评估法57(1)非机动车道内通行义务，以及条例70(2)因被占用借用相邻机动车道许可、驶过被占用路段后迅速驶回义务与机动车遇此情况减速让行义务。"
     scopeNote := "仅评估普通路段四项规则的各自触发条件；整体优先关系、无非机动车道靠右行驶、横过道路与路口规则不在本试点范围内。"
     supporting := [⟨sourceReg70p2, .relatedProvision, "条例第70条第2款规定因非机动车道被占用时的借道许可、迅速驶回义务及机动车减速让行义务。"⟩]
     assumptions := ["‘遇此情况’按受阻路段内遇到该次借道的限定情形建模；‘迅速’不硬编码数值期限。"]
     externalFacts := ["路段类型、非机动车道占用原因、行进阶段、相邻机动车道存在性、借道历史及特定机动车是否遇到该次借道。"] },
   (assess, Action.citation, Action.kind)⟩

@[legal_model] def laneUsableScope : LegalModel (List LaneState) :=
  ⟨{ source := sourceLaw57p1
     methods := [.literal]
     conclusion := "道路交通安全法第57条第1款明确非机动车道存在且可用情形。"
     scopeNote := "仅对应非机动车道可用情形。" },
   [.usable]⟩

@[legal_model] def laneUsableMapping : LegalModel.EnumerationMapping laneUsableScope :=
  { entries := [("非机动车道", [.usable])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def laneBlockedScope : LegalModel (List LaneState) :=
  ⟨{ source := sourceReg70p2
     methods := [.literal]
     conclusion := "实施条例第70条第2款明确非机动车道被占用情形。"
     scopeNote := "仅对应因被占用无法通行情形。" },
   [.blockedByOccupation]⟩

@[legal_model] def laneBlockedMapping : LegalModel.EnumerationMapping laneBlockedScope :=
  { entries := [("被占用", [.blockedByOccupation])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def progressScope : LegalModel (List Progress) :=
  ⟨{ source := sourceReg70p2
     methods := [.literal]
     conclusion := "实施条例第70条第2款区分受阻路段内与驶过被占用路段后两阶段。"
     scopeNote := "仅对应借道与驶回两个行进阶段。" },
   [.withinAffectedPart, .pastAffectedPart]⟩

@[legal_model] def progressMapping : LegalModel.EnumerationMapping progressScope :=
  { entries := [("受阻的路段", [.withinAffectedPart]), ("驶过被占用路段后", [.pastAffectedPart])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def actionLaw57Scope : LegalModel (List Action) :=
  ⟨{ source := sourceLaw57p1
     methods := [.literal]
     conclusion := "道路交通安全法第57条第1款规定在非机动车道内行驶义务。"
     scopeNote := "仅对应有非机动车道时的车道内通行义务。" },
   [.useNonMotorLane]⟩

@[legal_model] def actionLaw57Mapping : LegalModel.EnumerationMapping actionLaw57Scope :=
  { entries := [("在非机动车道内行驶", [.useNonMotorLane])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def actionReg70Scope : LegalModel (List Action) :=
  ⟨{ source := sourceReg70p2
     methods := [.literal]
     conclusion := "实施条例第70条第2款规定借用相邻机动车道行驶、迅速驶回非机动车道及减速让行三项行为。"
     scopeNote := "仅对应条例第70条第2款三项规则。" },
   [.borrowAdjacentMotorLane, .promptlyReturnToNonMotorLane, .slowAndYield]⟩

@[legal_model] def actionReg70Mapping : LegalModel.EnumerationMapping actionReg70Scope :=
  { entries :=
      [("借用相邻的机动车道行驶", [.borrowAdjacentMotorLane]),
       ("迅速驶回非机动车道", [.promptlyReturnToNonMotorLane]),
       ("减速让行", [.slowAndYield])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_auxiliary "三值逻辑合取为真的纯逻辑辅助引理"]
private theorem both_yes (a b : Fact) : a.both b = .yes ↔ a = .yes ∧ b = .yes := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "assess 展开为触发条件的纯结构辅助引理"]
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

@[legal_auxiliary "用于边界示例的基准场景常量"]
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
