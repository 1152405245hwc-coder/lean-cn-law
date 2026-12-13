/-!
# 入园、入学与实习保障
分别核验不同教育阶段的权利义务。年满周岁以相关时点为准，具体资格由各规则的输入给定。
-/
namespace CnLaw.Semantics.PublicServices

/-! 《学前教育法》第2、15、17条。幼儿园入园测试与残疾儿童入园争议的评估是不同程序。 -/
namespace Kindergarten

def preschool (age : Nat) (startedPrimary : Bool) :=
  decide (3 ≤ age) && !startedPrimary

inductive Activity where
  | necessaryHealthCheck | unnecessaryHealthTest | otherEntranceTest
  deriving DecidableEq, Repr

/-- 仅就幼儿园组织入园考试或测试的禁令而言。 -/
def prohibited (age : Nat) (started : Bool) (activity : Activity) :=
  preschool age started && activity != .necessaryHealthCheck

/-- 对已经确认的残疾学前儿童。两个结论分别是普惠性幼儿园接收并帮助的义务和争议处理义务。 -/
def duties (inclusive adapts disputed : Bool) : Bool × Bool :=
  (inclusive && adapts, disputed)

theorem test_scope (a : Nat) (s : Bool) (t : Activity) :
    prohibited a s t = true ↔ 3 ≤ a ∧ s = false ∧
      (t = .unnecessaryHealthTest ∨ t = .otherEntranceTest) := by
  cases t <;> simp [prohibited, preschool]

theorem dispute_only_iff (i a d : Bool) :
    duties i a d = (false, true) ↔ (i = false ∨ a = false) ∧ d := by
  cases i <;> cases a <;> cases d <;> decide

/-- 入小学才终止此处的学前阶段，未附加六岁上限。 -/
theorem before_school (n : Nat) :
    prohibited (6 + n) false .otherEntranceTest ∧
    prohibited (6 + n) false .necessaryHealthCheck = false ∧
    prohibited (6 + n) true .otherEntranceTest = false ∧
    duties true true true = (true, true) := by
  simp [prohibited, preschool, duties]
  omega

end Kindergarten

/-! 《义务教育法》第11条。地区条件与身体状况分别判断。 -/
namespace Compulsory

inductive Decision where
  | townshipGovernment | countyEducation | otherAgency | pending
  deriving DecidableEq, Repr

def approved (need applied : Bool) (byWhom : Decision) :=
  need && applied && (byWhom == .townshipGovernment || byWhom == .countyEducation)

/-- 尚未入学儿童，核验此条规定的两种延缓依据。
    need 仅表示因身体情况确需延缓，批准须对应该申请且在适用期内。 -/
def postponement (age : Nat) (areaLacksConditions need applied : Bool) (d : Decision) :=
  (areaLacksConditions && decide (age = 6)) || approved need applied d

/-- 尚未入学。applied 表示父母或其他法定监护人已提出申请，身体状况本身不等同批准。 -/
def enrollmentDue (age : Nat) (area need applied : Bool) (d : Decision) :=
  decide (6 ≤ age) && !postponement age area need applied d

theorem ordinary_start (age : Nat) (area : Bool) :
    enrollmentDue age area false false .pending = true ↔
      (if area then 7 else 6) ≤ age := by
  cases area <;> simp [enrollmentDue, postponement, approved] <;> omega

theorem independent_health_ground (a : Nat) (area need applied : Bool) (d : Decision)
    (h : 7 ≤ a) :
    postponement a area need applied d = true ↔
      need ∧ applied ∧ (d = .townshipGovernment ∨ d = .countyEducation) := by
  have hn : a ≠ 6 := by omega
  cases d <;> simp [postponement, approved, hn]

theorem area_changes_result (a : Nat) (need filed : Bool) (d : Decision) :
    postponement a true need filed d ≠ postponement a false need filed d ↔
      a = 6 ∧ approved need filed d = false := by
  unfold postponement
  cases approved need filed d <;> simp

theorem no_automatic_extension :
    postponement 6 true false false .pending ∧
    postponement 7 true true true .pending = false ∧
    postponement 7 false true true .countyEducation ∧
    postponement 7 true true true .otherAgency = false := by decide

end Compulsory

/-! 《高等教育法》第19条。博士研究生入学资格的通常途径与本科毕业生直接途径。 -/
namespace Doctoral

inductive Admission where
  | correspondingUniversity | authorizedResearchInstitute | other | notAdmitted
  deriving DecidableEq, Repr

structure Record where
  mastersGraduate : Bool
  equivalentAttainment : Bool
  examPassed : Bool
  admission : Admission
  bachelorGraduate : Bool
  specifiedProgram : Bool
  directProcedureSatisfied : Bool

def ordinary (r : Record) :=
  (r.mastersGraduate || r.equivalentAttainment) && r.examPassed &&
  (r.admission == .correspondingUniversity || r.admission == .authorizedResearchInstitute)

def direct (r : Record) :=
  r.bachelorGraduate && r.specifiedProgram && r.directProcedureSatisfied

def qualifies (r : Record) := ordinary r || direct r

theorem direct_makes_difference (r : Record) :
    (qualifies r ∧ ordinary r = false) ↔
    r.bachelorGraduate ∧ r.specifiedProgram ∧ r.directProcedureSatisfied ∧
      ((r.mastersGraduate = false ∧ r.equivalentAttainment = false) ∨
        r.examPassed = false ∨ r.admission = .other ∨ r.admission = .notAdmitted) := by
  unfold qualifies
  have h : ordinary r = false ↔
      ((r.mastersGraduate = false ∧ r.equivalentAttainment = false) ∨
        r.examPassed = false ∨ r.admission = .other ∨ r.admission = .notAdmitted) := by
    cases r with
    | mk m e p a b s f =>
      cases a <;> simp [ordinary] <;> grind
  rw [← h]
  cases ordinary r <;> simp [direct, and_assoc]

theorem institution_matters (r : Record) (noDirect : direct r = false)
    (study : r.equivalentAttainment) (exam : r.examPassed) :
    qualifies {r with admission := .authorizedResearchInstitute} ∧
    qualifies {r with admission := .other} = false := by
  unfold direct at noDirect
  simp [qualifies, direct, ordinary, study, exam, noDirect]

theorem bachelor_alone_insufficient :
    let r : Record := ⟨false, false, false, .notAdmitted, true, true, false⟩
    qualifies r = false ∧ qualifies {r with directProcedureSatisfied := true} := by decide

end Doctoral

/-! 《职业教育法》第50条。只核接纳实习单位的明列保障，不替代学校和培训机构自身的义务。 -/
namespace Placement

structure Host where
  restAndLeave : Bool
  occupationalProtection : Bool
  insurance : Bool
  instruction : Bool
  agreement : Bool
  appropriatePay : Bool

def basic (h : Host) :=
  h.restAndLeave && h.occupationalProtection && h.insurance && h.instruction

def meets (h : Host) (onPost : Bool) :=
  basic h && (!onPost || (h.agreement && h.appropriatePay))

theorem change_of_role (h : Host) :
    (meets h false ∧ meets h true = false) ↔
      h.restAndLeave ∧ h.occupationalProtection ∧ h.insurance ∧ h.instruction ∧
      (h.agreement = false ∨ h.appropriatePay = false) := by
  grind [meets, basic]

theorem compensation_does_not_replace_insurance (h : Host) (role : Bool) :
    meets {h with insurance := false, appropriatePay := true, agreement := true} role = false := by
  simp [meets, basic]

theorem unpaid_post :
    let h : Host := ⟨true, true, true, true, true, false⟩
    meets h false ∧ meets h true = false ∧ meets {h with appropriatePay := true} true := by decide

end Placement
end CnLaw.Semantics.PublicServices
