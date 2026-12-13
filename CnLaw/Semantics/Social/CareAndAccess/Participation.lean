/-! 社会参与、信息无障碍与专门教育程序。只判断列明条文的条件。 -/
namespace CnLaw.Semantics.CareAndAccess

/-! 残疾人保障法第 50 条第 1、2 款。区分残疾乘客的辅助器具、盲人乘车和盲人读物邮件。
这里不推断优惠幅度或其他地方免费政策。 -/
namespace Mobility

inductive Passenger where
  | blind | otherDisabled | other
  deriving DecidableEq
inductive Service where
  | travel (coveredCityTransport validDocument : Bool)
  | deviceOnPublicTransport (necessaryPersonalAid : Bool)
  | post (readingMatterForBlind : Bool)
  deriving DecidableEq

def free (p : Passenger) : Service → Bool
  | .travel city doc => decide (p = .blind) && city && doc
  | .deviceOnPublicTransport necessary => decide (p ≠ .other) && necessary
  | .post book => book

theorem independent_entitlements (p : Passenger) (city doc : Bool) :
    (free p (.deviceOnPublicTransport true) ∧ ¬free p (.travel city doc)) ↔
      p = .otherDisabled ∨ (p = .blind ∧ (¬city ∨ ¬doc)) := by
  cases p <;> cases city <;> cases doc <;> decide

theorem transport_and_post (p : Passenger) (city doc book : Bool) :
    (free p (.travel city doc) ∧ free p (.post book)) ↔
      p = .blind ∧ city ∧ doc ∧ book := by
  simp [free, and_assoc]

theorem missing_document :
    free .blind (.deviceOnPublicTransport true) ∧ ¬free .blind (.travel true false) ∧
    free .blind (.travel true true) ∧ free .other (.post true) := by decide

end Mobility

/-! 无障碍环境建设法第 30 条。对象为财政资金设立的电视台。
对每天记录配播手语的新闻次数。逐步扩大范围另核，不能用若干日合计次数替代逐日要求。 -/
namespace Broadcast

structure Day where
  allProgramsCaptioned : Bool
  conditionsMet : Bool
  signedNews : Nat

def adequate (d : Day) :=
  d.allProgramsCaptioned && (!d.conditionsMet || decide (0 < d.signedNews))

def failures (days : List Day) := days.filter (fun d => !adequate d)

theorem every_day (days : List Day) :
    failures days = [] ↔ ∀ d ∈ days,
      d.allProgramsCaptioned ∧ (d.conditionsMet → 1 ≤ d.signedNews) := by
  have spec (d : Day) : adequate d = true ↔
      d.allProgramsCaptioned ∧ (d.conditionsMet → 1 ≤ d.signedNews) := by
    cases h : d.conditionsMet <;> simp [adequate,h]
    intro _
    omega
  induction days with
  | nil => simp [failures]
  | cons d ds ih =>
    simp only [failures, List.filter_cons] at *
    cases h : adequate d <;> simp [h, ih, ← spec]

theorem cannot_carry_surplus (n : Nat) (tail : List Day) :
    ⟨true,true,0⟩ ∈ failures (⟨true,true,n+2⟩ :: ⟨true,true,0⟩ :: tail) := by
  simp [failures, adequate]

theorem caption_unconditional (n : Nat) :
    adequate ⟨false,false,n⟩ = false ∧ adequate ⟨true,false,n⟩ = true := by
  simp [adequate]

end Broadcast

/-! 预防未成年人犯罪法第 44 条和第 45 条第 1 款。只算决定权限成立与否。
第 43 条申请路径另核。评估同意和机关共同决定资格须按各自路径分别认定。 -/
namespace EducationRoutes

structure Grounds where
  seriouslyHarmfulAct : Bool
  egregious : Bool
  seriousConsequences : Bool
  repeatedSeriousActs : Bool
  refusedCorrectionOrCooperation : Bool
  otherStatutoryGround : Bool
  criminalLawAct : Bool
  unpunishedForAge : Bool

inductive Route where
  | specialSchool | specialCorrection
  deriving DecidableEq

def grounds (g : Grounds) : Route → Bool
  | .specialSchool =>
    (g.seriouslyHarmfulAct && (g.egregious || g.seriousConsequences)) ||
    g.repeatedSeriousActs || g.refusedCorrectionOrCooperation || g.otherStatutoryGround
  | .specialCorrection => g.criminalLawAct && g.unpunishedForAge

def mayDecide (g : Grounds) (r : Route) (assessedAndApproved jointAuthority : Bool) :=
  grounds g r && assessedAndApproved && jointAuthority

theorem school_grounds (g : Grounds) (a j : Bool) :
    mayDecide g .specialSchool a j = true ↔
      ((g.seriouslyHarmfulAct ∧ (g.egregious ∨ g.seriousConsequences)) ∨
       g.repeatedSeriousActs ∨ g.refusedCorrectionOrCooperation ∨ g.otherStatutoryGround) ∧
      a ∧ j := by simp [mayDecide, grounds, or_assoc, and_assoc]

theorem correction_grounds (g : Grounds) (a j : Bool) :
    mayDecide g .specialCorrection a j = true ↔
      g.criminalLawAct ∧ g.unpunishedForAge ∧ a ∧ j := by
  simp [mayDecide, grounds, and_assoc]

theorem distinct_and_discretionary :
    let g : Grounds := ⟨false,false,false,false,true,false,false,false⟩
    mayDecide g .specialSchool true true ∧ ¬mayDecide g .specialCorrection true true ∧
    ¬mayDecide g .specialSchool false true ∧ ¬mayDecide g .specialSchool true false := by decide

end EducationRoutes
end CnLaw.Semantics.CareAndAccess
