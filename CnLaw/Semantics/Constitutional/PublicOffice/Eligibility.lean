import Std

/-! 国籍、行政长官与检察官。各法的身份条件仅在本法内解释。 -/
namespace CnLaw.Semantics.PublicOffice

namespace Nationality
/- 《国籍法》第 9 至 12、14 条。以事件发生前的中国公民为对象。
   自愿取得外国国籍和经批准退籍分别检查，不预断违法批准的效力。 -/
structure Facts where
  foreignRelative : Bool  -- 外国人的近亲属
  settledAbroad : Bool
  otherGoodReason : Bool
  statePersonnel : Bool
  activeService : Bool

def hasGround (f : Facts) : Bool := f.foreignRelative || f.settledAbroad || f.otherGoodReason
def canRenounce (f : Facts) : Bool := hasGround f && !(f.statePersonnel || f.activeService)
def clearedExit (f : Facts) (applied approved : Bool) : Bool :=
  canRenounce f && applied && approved
def automaticLoss (f : Facts) (voluntaryAcquisition : Bool) : Bool :=
  f.settledAbroad && voluntaryAcquisition

/-- 自动丧失的条件成立时，退籍事由也一定存在，但可能有第 12 条禁限。 -/
theorem automatic_with_bar_iff (f : Facts) (v : Bool) :
    (automaticLoss f v ∧ canRenounce f = false) ↔
    f.settledAbroad ∧ v ∧ (f.statePersonnel ∨ f.activeService) := by
  cases h : f.settledAbroad <;>
    simp [canRenounce, hasGround, automaticLoss, h]
  cases hs : f.statePersonnel <;> simp

theorem application_alone (f : Facts) :
    clearedExit f true false = false ∧ clearedExit f false true = false ∧
    (clearedExit f true true ↔ canRenounce f) := by
  simp [clearedExit]

theorem separate_routes :
    let f : Facts := ⟨true, false, false, false, false⟩
    clearedExit f true true ∧ automaticLoss f true = false ∧
    canRenounce {f with statePersonnel := true} = false ∧
    automaticLoss {f with statePersonnel := true, settledAbroad := true} true := by decide
end Nationality

namespace ChiefExecutive
/- 《香港特别行政区基本法》第 44、46 条。只核任职身份、年龄、通常居住的连续性
   及直接连任次数。第 45 条产生程序另核。连续任期的认定由外部提供。 -/
structure Status where
  chineseCitizen : Bool
  permanentResident : Bool
  rightOfAbodeAbroad : Bool
  precedingConsecutiveTerms : Nat

def statusOK (s : Status) : Bool :=
  s.chineseCitizen && s.permanentResident && !s.rightOfAbodeAbroad &&
    decide (s.precedingConsecutiveTerms ≤ 1)

def qualifies (s : Status) (age continuous : Nat) : Bool :=
  statusOK s && decide (40 ≤ age ∧ 20 ≤ continuous)

/-- 身份与任期记录不变，年龄和连续通常居住各增加 k 个完整年度时，最早的合格观测点。 -/
theorem wait_iff (s : Status) (age continuous k : Nat) :
    qualifies s (age + k) (continuous + k) ↔
    statusOK s ∧ max (40 - age) (20 - continuous) ≤ k := by
  simp only [qualifies, Bool.and_eq_true, decide_eq_true_eq, Nat.max_le]
  exact and_congr_right fun _ => by omega

theorem consecutive_limit (s : Status) (age years : Nat) (h : 2 ≤ s.precedingConsecutiveTerms) :
    qualifies s age years = false := by
  have hn : ¬s.precedingConsecutiveTerms ≤ 1 := by omega
  simp [qualifies, statusOK, hn]

theorem two_clocks :
    let s : Status := ⟨true, true, false, 1⟩
    qualifies s 40 20 ∧ qualifies s 39 20 = false ∧ qualifies s 40 19 = false ∧
    qualifies {s with rightOfAbodeAbroad := true} 40 20 = false ∧
    qualifies {s with precedingConsecutiveTerms := 2} 45 25 = false := by decide
end ChiefExecutive

namespace ProsecutorEntry
/- 《检察官法》第 12、13 条。一般学历三路径，与地区、年限两种放宽相互独立。
   前四项合并输入，放宽须已依法采用。年限用从事法律工作的完整年数。 -/
structure Education where
  regularLawUndergraduate : Bool
  bachelorOrHigher : Bool
  regularNonLawUndergraduateOrHigher : Bool
  legalMasters : Bool  -- 法律硕士或法学硕士
  lawDoctorate : Bool
  otherCorrespondingDegree : Bool
  professionalLegalKnowledge : Bool
  higherEducationUndergraduateGraduate : Bool

def standard (e : Education) : Bool :=
  (e.regularLawUndergraduate && e.bachelorOrHigher) ||
  (e.regularNonLawUndergraduateOrHigher && (e.legalMasters || e.lawDoctorate ||
    (e.otherCorrespondingDegree && e.professionalLegalKnowledge)))

structure Policy where
  localDifficulty : Bool
  approvedBySPP : Bool
  inAuthorizedPeriod : Bool
  lowerEducationApplied : Bool
  fourYearRuleApplied : Bool
  threeYearRuleApplied : Bool

def schooling (e : Education) (p : Policy) : Bool :=
  standard e || (p.localDifficulty && p.approvedBySPP && p.inAuthorizedPeriod &&
    p.lowerEducationApplied && e.higherEducationUndergraduateGraduate)

def experience (e : Education) (p : Policy) (years : Nat) : Bool :=
  decide (5 ≤ years) || (e.legalMasters && p.fourYearRuleApplied && decide (4 ≤ years)) ||
    (e.lawDoctorate && p.threeYearRuleApplied && decide (3 ≤ years))

structure Applicant where
  firstFourConditions : Bool
  firstAppointment : Bool
  qualifiedByUnifiedExam : Bool
  criminalPenalty : Bool
  dismissedFromPublicOffice : Bool
  revokedLawyerOrNotaryCertificate : Bool
  removedByArbitrationCommission : Bool
  otherStatutoryBar : Bool

def blocked (a : Applicant) : Bool :=
  a.criminalPenalty || a.dismissedFromPublicOffice || a.revokedLawyerOrNotaryCertificate ||
  a.removedByArbitrationCommission || a.otherStatutoryBar

def eligible (a : Applicant) (e : Education) (p : Policy) (years : Nat) : Bool :=
  a.firstFourConditions && schooling e p && experience e p years &&
  (!a.firstAppointment || a.qualifiedByUnifiedExam) && !blocked a

/-- 在三年整的边界，学历放宽和硕士四年路径均不能替代已采用的博士三年路径。 -/
theorem three_year_entry_iff (a : Applicant) (e : Education) (p : Policy)
    (first : a.firstAppointment) :
    eligible a e p 3 ↔ a.firstFourConditions ∧ schooling e p ∧ e.lawDoctorate ∧
    p.threeYearRuleApplied ∧ a.qualifiedByUnifiedExam ∧ blocked a = false := by
  simp [eligible, first, experience, and_assoc]

theorem no_shortcut (a : Applicant) (e : Education) (p : Policy) (y : Nat) (h : y < 3) :
    eligible a e p y = false := by
  have h3 : ¬3 ≤ y := by omega
  have h4 : ¬4 ≤ y := by omega
  have h5 : ¬5 ≤ y := by omega
  simp [eligible, experience, h3, h4, h5]

theorem independent_relaxations :
    let a : Applicant := ⟨true, true, true, false, false, false, false, false⟩
    let e : Education := ⟨false, true, true, true, false, false, true, true⟩
    let p : Policy := ⟨false, false, false, false, true, false⟩
    eligible a e p 4 ∧ eligible a e p 3 = false ∧
    eligible a e {p with fourYearRuleApplied := false} 4 = false ∧
    eligible {a with qualifiedByUnifiedExam := false} e p 5 = false ∧
    eligible {a with criminalPenalty := true} e p 5 = false ∧
    eligible a {e with legalMasters := false}
      ⟨true, true, true, true, false, false⟩ 5 ∧
    eligible a {e with legalMasters := false}
      ⟨true, true, false, true, false, false⟩ 5 = false := by decide
end ProsecutorEntry

end CnLaw.Semantics.PublicOffice
