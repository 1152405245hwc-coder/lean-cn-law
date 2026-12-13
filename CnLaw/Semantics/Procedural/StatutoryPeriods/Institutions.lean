import CnLaw.Semantics.Procedural.StatutoryPeriods.DayCount

namespace CnLaw.Semantics.StatutoryPeriods

open CnLaw.TimePeriod

/-! 《民族区域自治法》第 20 条。对已经收到的报告，答复时限与批准的效力分开核验。 -/
namespace Autonomy

inductive Reply where
  | pending
  | refused (day : Nat)
  | approved (day : Nat)
  deriving DecidableEq, Repr

def answeredOnTime (received : Nat) : Reply → Bool
  | .pending => false
  | .refused day | .approved day => within 60 received day

def mayVaryOrStop (unsuitable : Bool) (received action : Nat) : Reply → Bool
  | .approved day => unsuitable && decide (received ≤ day ∧ day ≤ action)
  | _ => false

theorem authorization_iff (u : Bool) (r a : Nat) (reply : Reply) :
    mayVaryOrStop u r a reply = true ↔
      u = true ∧ ∃ d, reply = .approved d ∧ r ≤ d ∧ d ≤ a := by
  cases reply <;> simp [mayVaryOrStop]

theorem late_approval (r d : Nat) (h : r + 60 < d) :
    answeredOnTime r (.approved d) = false ∧ mayVaryOrStop true r d (.approved d) ∧
    mayVaryOrStop true r d .pending = false := by
  simp [answeredOnTime, within, mayVaryOrStop]
  omega

end Autonomy

/-! 《澳门特别行政区基本法》第 55 条。代理人的法定顺位及第 49 条条件由外部核明。 -/
namespace Macao

inductive Cause where
  | shortAbsence
  | vacancy (since : Nat)
  deriving DecidableEq, Repr

def actingCompliant (cause : Cause) (ordered art49 centralApproval : Bool) : Bool :=
  ordered && art49 && match cause with
    | .shortAbsence => true
    | .vacancy _ => centralApproval

def electionRequired (now : Nat) : Cause → Bool
  | .shortAbsence => false
  | .vacancy since => decide (since ≤ now)

def replacementTimely (since chosen : Nat) (art47 : Bool) : Bool :=
  art47 && within 120 since chosen

theorem vacancy_duties (s d : Nat) (rank a49 central a47 : Bool) :
    (actingCompliant (.vacancy s) rank a49 central ∧ replacementTimely s d a47) ↔
    rank ∧ a49 ∧ central ∧ a47 ∧ s ≤ d ∧ d ≤ s + 120 := by
  simp [actingCompliant, replacementTimely, and_assoc]

theorem short_absence (d : Nat) (r a c : Bool) :
    electionRequired d .shortAbsence = false ∧
    actingCompliant .shortAbsence r a c = (r && a) := by
  simp [actingCompliant, electionRequired]

end Macao

/-! 《村民委员会组织法》第 24 条。乡、民族乡、镇政府均可承担监督。 -/
namespace Village

inductive Supervisor where
  | township | ethnicTownship | town | other
  deriving DecidableEq, Repr

def handover (formed completed : Nat) (chairedByElectionCommittee : Bool)
    (supervisor : Supervisor) : Bool :=
  within 10 formed completed && chairedByElectionCommittee && supervisor != .other

theorem handover_iff (f c : Nat) (chair : Bool) (s : Supervisor) :
    handover f c chair s = true ↔
    f ≤ c ∧ c ≤ f + 10 ∧ chair ∧ (s = .township ∨ s = .ethnicTownship ∨ s = .town) := by
  cases s <;> simp [handover, and_assoc]

end Village

/-! 《各级人民代表大会常务委员会监督法》第 41 条。以公布日而非作出日为起点。 -/
namespace Oversight

inductive Issuer where
  | supremeCourt | supremeProcuratorate | other
  deriving DecidableEq, Repr

inductive Filing where
  | outOfScope | meets | fails
  deriving DecidableEq, Repr

def assess (issuer : Issuer) (specificApplication npcStandingCommittee : Bool)
    (published filed : Nat) : Filing :=
  if issuer == .other || !specificApplication then .outOfScope
  else if npcStandingCommittee && within 30 published filed then .meets else .fails

theorem filing_iff (i : Issuer) (spec npc : Bool) (p d : Nat) :
    assess i spec npc p d = .meets ↔
    (i = .supremeCourt ∨ i = .supremeProcuratorate) ∧ spec ∧ npc ∧ p ≤ d ∧ d ≤ p + 30 := by
  cases i <;> cases spec <;> simp [assess]

theorem publication_matters (made published : Nat) (h : made < published) :
    assess .supremeCourt true true published (published + 30) = .meets ∧
    within 30 made (published + 30) = false := by
  simp [assess, within]
  omega

end Oversight

/-! 《教师法》第 39 条。第 2 款也要求处理，未沿用第 1 款的三十日期限。 -/
namespace Teacher

inductive Complaint where
  | schoolInfringement | schoolDisposition | localDepartment
  deriving DecidableEq, Repr

inductive Recipient where
  | education | sameGovernment | superiorDepartment
  deriving DecidableEq, Repr

inductive Handling where
  | wrongRoute | beforeReceipt | noExpressLimit | timely | late
  deriving DecidableEq, Repr

/-- Each recipient denotes the capacity in which it acts on this complaint. -/
def assess (c : Complaint) (r : Recipient) (received handled : Nat) : Handling :=
  match c, r with
  | .localDepartment, .education => .wrongRoute
  | .localDepartment, _ =>
    if handled < received then .beforeReceipt else .noExpressLimit
  | _, .education =>
    if within 30 received handled then .timely
    else if handled < received then .beforeReceipt else .late
  | _, _ => .wrongRoute

theorem unnumbered_period_iff (c : Complaint) (r : Recipient) (a b : Nat) :
    assess c r a b = .noExpressLimit ↔
      c = .localDepartment ∧ (r = .sameGovernment ∨ r = .superiorDepartment) ∧ a ≤ b := by
  cases c <;> cases r <;> simp [assess, Nat.not_lt] <;> (repeat' split) <;> simp

theorem thirty_day_scope (c : Complaint) (a b : Nat) :
    assess c .education a b = .timely ↔ c ≠ .localDepartment ∧ a ≤ b ∧ b ≤ a + 30 := by
  cases c <;> simp [assess] <;> split <;> simp_all

end Teacher

/-! 《律师法》第 24 条。可同时变更多个事项，分别累积审批与备案义务。 -/
namespace LawFirm

structure Changes where
  name : Bool
  head : Bool
  charter : Bool
  agreement : Bool
  address : Bool
  partners : Bool

def approval (x : Changes) := x.name || x.head || x.charter || x.agreement
def filing (x : Changes) := x.address || x.partners

def complete (x : Changes) (approvedByOriginal filedWithOriginal : Bool)
    (changed reported : Nat) : Bool :=
  (!approval x || approvedByOriginal) &&
  (!filing x || (filedWithOriginal && within 15 changed reported))

theorem concurrent (x : Changes) (h : approval x) (k : filing x) (a b : Bool) (c r : Nat) :
    complete x a b c r = true ↔ a ∧ b ∧ c ≤ r ∧ r ≤ c + 15 := by
  simp [complete, h, k]

theorem filing_only (x : Changes) (h : approval x = false) (a b : Bool) (c r : Nat) :
    complete x a b c r = true ↔ filing x = false ∨ (b ∧ c ≤ r ∧ r ≤ c + 15) := by
  simp [complete, h]

end LawFirm

/-! 《民办教育促进法》第 14 条。筹设起点单独输入，三年按周年对应日计算。 -/
namespace PrivateSchool

inductive Decision where
  | consent (certificate : Bool)
  | denial (reasons : Bool)
  deriving DecidableEq, Repr

def response (accepted decided : Nat) (written : Bool) (d : Decision) : Bool :=
  within 30 accepted decided && written && match d with
    | .consent hasCertificate => hasCertificate
    | .denial hasReasons => hasReasons

def resubmit (start asOf : Ymd) : TimeOutcome Bool :=
  if !asOf.valid || !start.valid then .unknown .invalidDate
  else if asOf.lt start then .unknown .chronologyViolation
  else match start.addYearsClamped? 3 with
    | none => .unknown .invalidDate
    | some due => .determined (due.lt asOf)

theorem decision_iff (a b : Nat) (w : Bool) (d : Decision) :
    response a b w d = true ↔
      a ≤ b ∧ b ≤ a + 30 ∧ w ∧ (d = .consent true ∨ d = .denial true) := by
  cases d <;> simp [response, and_assoc]

theorem resubmit_iff (s d due : Ymd) (h : s.addYearsClamped? 3 = some due)
    (valid : d.valid) (after : d.lt s = false) :
    resubmit s d = .determined true ↔ due.toOrdinal < d.toOrdinal := by
  simp [resubmit, h, valid, (addYearsClamped?_valid h).1, after, toOrdinal_lt_iff (addYearsClamped?_valid h).2 valid]

theorem invalid_period (s d : Ymd) (h : s.valid = false ∨ d.valid = false) :
    resubmit s d = .unknown .invalidDate := by
  rcases h with h | h <;> simp [resubmit, h]

theorem reversed_period (s d : Ymd) (hs : s.valid) (hd : d.valid) (h : d.lt s) :
    resubmit s d = .unknown .chronologyViolation := by
  simp [resubmit, hs, hd, h]

theorem leap_anniversary :
    resubmit ⟨2024,2,29⟩ ⟨2027,2,28⟩ = .determined false ∧
    resubmit ⟨2024,2,29⟩ ⟨2027,3,1⟩ = .determined true := by decide

end PrivateSchool

/-! 《学位法》第 23 条。受理审查与通知按申请截止日核验，另与提前提交日比较。 -/
namespace Degree

inductive Applicant where
  | ordinary
  | graduateOfNonAwardingInstitution (recommended : Bool)
  deriving DecidableEq, Repr

def eligible (qualified meetsRequirements : Bool) (a : Applicant) : Bool :=
  qualified && meetsRequirements && match a with
    | .ordinary => true
    | .graduateOfNonAwardingInstitution endorsed => endorsed

def timely (closing decision notification : Nat) : Bool :=
  within 60 closing decision && within 60 closing notification && decide (decision ≤ notification)

theorem review_window (c d n : Nat) :
    timely c d n = true ↔ c ≤ d ∧ d ≤ n ∧ n ≤ c + 60 := by
  simp only [timely, Bool.and_eq_true, within_iff, decide_eq_true_eq]
  omega

theorem earlier_submission (submitted closing : Nat) (h : submitted < closing) :
    timely closing (closing + 60) (closing + 60) ∧
      within 60 submitted (closing + 60) = false := by
  simp [timely, within]
  omega

theorem referral (q m r : Bool) :
    eligible q m (.graduateOfNonAwardingInstitution r) = true ↔ q ∧ m ∧ r := by
  simp [eligible, and_assoc]

end Degree

/-! 《建筑法》第 8 条。规划许可与拆迁分别受条件控制。 -/
namespace Construction

structure Application where
  landApproved : Bool
  planningNeeded : Bool
  planningObtained : Bool
  demolitionNeeded : Bool
  progressSufficient : Bool
  contractorChosen : Bool
  funding : Bool
  drawings : Bool
  technicalData : Bool
  safeguards : Bool

def qualifies (a : Application) : Bool :=
  a.landApproved && (!a.planningNeeded || a.planningObtained) &&
  (!a.demolitionNeeded || a.progressSufficient) && a.contractorChosen &&
  a.funding && a.drawings && a.technicalData && a.safeguards

def overdue (a : Application) (received today : Nat) (issuedByDeadline : Bool) : Bool :=
  qualifies a && decide (received + 7 < today) && !issuedByDeadline

theorem trigger_iff (a : Application) (r d : Nat) (issued : Bool) :
    overdue a r d issued = true ↔
      a.landApproved ∧ (a.planningNeeded → a.planningObtained) ∧
      (a.demolitionNeeded → a.progressSufficient) ∧ a.contractorChosen ∧
      a.funding ∧ a.drawings ∧ a.technicalData ∧ a.safeguards ∧ r + 7 < d ∧ issued = false := by
  simp only [overdue, qualifies, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, and_assoc]
  cases a.planningNeeded <;> cases a.demolitionNeeded <;> simp

end Construction

end CnLaw.Semantics.StatutoryPeriods
