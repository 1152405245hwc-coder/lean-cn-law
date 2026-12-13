import Std

/-! 全国人大及其常委会议事程序与各级代表履职。制度、主体与分母按条文分别处理。 -/
namespace CnLaw.Semantics.PublicOffice

namespace SpecialCommittee
/- 《全国人民代表大会组织法》第 34 条第 3 款。仅核提名和表决通过的机关组合。
   在会期间的人选须为代表，闭会期间限副主任委员及委员，其他身份条件另核。 -/
inductive Office where
  | director | deputy | member
  deriving DecidableEq
inductive Nominator where
  | presidium | councilOfChairpersons
  deriving DecidableEq
inductive Voter where
  | congress | standingCommittee
  deriving DecidableEq

def approved (recess representative : Bool) (seat : Office)
    (nomination : Nominator) (voter : Voter) (passed : Bool) : Bool :=
  passed && if recess then
    decide (seat ≠ .director ∧ nomination = .councilOfChairpersons ∧ voter = .standingCommittee)
  else
    representative && decide (nomination = .presidium ∧ voter = .congress)

/-- 闭会时两机关的手续齐备也不能沿用来补主任委员。 -/
theorem recess_difference (rep : Bool) (seat : Office) (n : Nominator) (v : Voter) (passed : Bool) :
    (approved true rep seat n v passed ∧ approved true rep .director n v passed = false) ↔
    passed ∧ seat ≠ .director ∧ n = .councilOfChairpersons ∧ v = .standingCommittee := by
  simp [approved]

theorem no_carry_over (rep : Bool) (seat : Office) (n : Nominator) (v : Voter) (passed : Bool)
    (h : approved false rep seat n v passed) :
    rep ∧ passed ∧ approved true rep seat n v passed = false := by
  simp [approved] at h
  obtain ⟨hp, hr, hn, hv⟩ := h
  simp [approved, hp, hr, hn, hv]

theorem session_edges (seat : Office) :
    approved false true seat .presidium .congress true ∧
    approved false false seat .presidium .congress true = false ∧
    approved true true .deputy .councilOfChairpersons .standingCommittee true ∧
    approved true true .director .councilOfChairpersons .standingCommittee true = false := by
  cases seat <;> decide
end SpecialCommittee

namespace StandingVote
/- 《全国人民代表大会常务委员会议事规则》第 7、45 条。出席人数按已确认资格的
   组成人员计算，每人至多投一票。参加表决的义务与通过票数分别核验。 -/
structure Tally where
  total : Nat
  present : Nat
  yes : Nat
  no : Nat
  abstain : Nat

def consistent (t : Tally) : Bool :=
  decide (t.present ≤ t.total ∧ t.yes + t.no + t.abstain ≤ t.present)
def quorate (t : Tally) : Bool := consistent t && decide (t.total < 2 * t.present)
def threshold (t : Tally) : Bool := consistent t && decide (t.total < 2 * t.yes)
def allVoted (t : Tally) : Bool :=
  consistent t && decide (t.yes + t.no + t.abstain = t.present)

/-- 赞成数达到通过线蕴含出席过半，但不当然证明全体出席者均已投票。 -/
theorem threshold_without_participation_iff (t : Tally) :
    (threshold t ∧ allVoted t = false) ↔
    quorate t ∧ t.total / 2 < t.yes ∧ t.yes + t.no + t.abstain < t.present := by
  have missing : allVoted t = false ↔ ¬(allVoted t = true) := by cases allVoted t <;> decide
  rw [missing]
  simp only [threshold, allVoted, quorate, consistent, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨hp, hv⟩, hy⟩, hm⟩
    have ne : t.yes + t.no + t.abstain ≠ t.present := fun he => hm ⟨⟨hp, hv⟩, he⟩
    exact ⟨⟨⟨hp, hv⟩, by omega⟩, by omega, by omega⟩
  · rintro ⟨⟨h, _⟩, hy, hv⟩
    exact ⟨⟨h, by omega⟩, fun hm => (Nat.ne_of_lt hv) hm.2⟩

theorem missing_vs_abstaining (k : Nat) :
    let t : Tally := ⟨2*k+2, 2*k+2, k+2, 0, 0⟩
    threshold t ∧ (allVoted t ↔ k = 0) ∧
    threshold {t with abstain := k} ∧ allVoted {t with abstain := k} := by
  simp only [threshold, allVoted, consistent, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem half_is_not_enough (k : Nat) :
    let t : Tally := ⟨2*k+2, 2*k+2, k+1, 0, k+1⟩
    quorate t ∧ allVoted t ∧ threshold t = false := by
  simp [quorate, allVoted, threshold, consistent]
  omega
end StandingVote

namespace Plenary
/- 《全国人民代表大会议事规则》第 4、59 条。会议达到法定人数与议案通过分开；
   举行会议的三分之二和修宪票数的三分之二均以全体代表为分母。 -/
inductive Motion where
  | ordinary | amendment

def canMeet (total present : Nat) : Bool :=
  decide (0 < total ∧ present ≤ total ∧ 2 * total ≤ 3 * present)

def vote (motion : Motion) (total present yes : Nat) : Option Bool :=
  if canMeet total present ∧ yes ≤ present then
    some (match motion with
      | .ordinary => decide (total < 2 * yes)
      | .amendment => decide (2 * total ≤ 3 * yes))
  else none

theorem ordinary_only_iff (t p y : Nat) :
    (vote .ordinary t p y = some true ∧ vote .amendment t p y = some false) ↔
    (p ≤ t ∧ 2 * t ≤ 3 * p ∧ y ≤ p ∧ t / 2 < y ∧ 3 * y < 2 * t) := by
  unfold vote
  split <;> simp [canMeet] at * <;> omega

theorem exact_two_thirds (k : Nat) (hk : 0 < k) :
    vote .amendment (3*k) (2*k) (2*k) = some true ∧
    vote .amendment (3*k) (2*k) (2*k - 1) = some false ∧
    vote .ordinary (3*k) (2*k - 1) (2*k - 1) = none := by
  simp [vote, canMeet] <;> omega

theorem same_tally_different_outcome :
    vote .ordinary 10 7 6 = some true ∧ vote .amendment 10 7 6 = some false ∧
    vote .amendment 10 7 8 = none := by decide
end Plenary

namespace DeputyStatus
/- 《代表法》第 61、62 条。追踪同一任期内曾暂停履职的代表。
   日期、刑事程序状态、接受辞职与未经批准的缺席次数均须事先核实。 -/
structure Record where
  detainedInPendingCriminalCase : Bool
  servingControlDetentionOrFixedTerm : Bool
  deprivedOfPoliticalRights : Bool
  localDeputy : Bool
  movedOrTransferredOut : Bool
  resignationAccepted : Bool
  unapprovedAbsences : Nat
  recalled : Bool
  nationalityLost : Bool
  capacityLost : Bool
  deceased : Bool

def suspensionGround (r : Record) : Bool :=
  r.detainedInPendingCriminalCase ||
  (r.servingControlDetentionOrFixedTerm && !r.deprivedOfPoliticalRights)

def ended (r : Record) : Bool :=
  (r.localDeputy && r.movedOrTransferredOut) || r.resignationAccepted ||
  decide (2 ≤ r.unapprovedAbsences) || r.recalled || r.nationalityLost ||
  r.deprivedOfPoliticalRights || r.capacityLost || r.deceased

inductive Outcome where
  | ended | stillSuspended | restored
  deriving DecidableEq

def reassess (r : Record) : Outcome :=
  if ended r then .ended else if suspensionGround r then .stillSuspended else .restored

/-- 恢复须同时消除两类暂停事由且无终止事由。 -/
theorem restore_iff (r : Record) :
    reassess r = .restored ↔ ended r = false ∧ r.detainedInPendingCriminalCase = false ∧
      r.servingControlDetentionOrFixedTerm = false := by
  unfold reassess
  split
  · rename_i h
    simp [h]
  · rename_i h
    have rights : r.deprivedOfPoliticalRights = false := by
      cases hr : r.deprivedOfPoliticalRights
      · rfl
      · simp [ended, hr] at h
    have he : ended r = false := Bool.eq_false_iff.mpr h
    simp [suspensionGround, rights, he]

theorem second_absence_blocks_return (r : Record) (h : 2 ≤ r.unapprovedAbsences) :
    reassess r = .ended := by
  simp [reassess, ended, h]

theorem rights_boundary :
    let r : Record := ⟨false, true, false, true, false, false, 1, false, false, false, false⟩
    reassess r = .stillSuspended ∧ reassess {r with deprivedOfPoliticalRights := true} = .ended ∧
    reassess {r with servingControlDetentionOrFixedTerm := false} = .restored := by decide
end DeputyStatus

end CnLaw.Semantics.PublicOffice
