import Std

/-! 离任限制与政务处分期间。时间窗由已核定的起止事实输入，
   两年、三年均不折算为固定天数。各条的亲属关系和案件范围分别认定。 -/
namespace CnLaw.Semantics.PublicOffice

namespace FormerJudge
/- 《法官法》第 36 条。输入为离任法官拟任诉讼代理人或辩护人的情形。
   例外要求以当事人的监护人或近亲属身份代理或辩护，单有亲属关系不足。 -/
structure Engagement where
  withinTwoYears : Bool
  inLawyerCapacity : Bool
  caseOfFormerCourt : Bool
  dismissed : Bool
  asGuardian : Bool
  asCloseRelative : Bool

def familyRole (e : Engagement) : Bool := e.asGuardian || e.asCloseRelative

def barred (e : Engagement) : Bool :=
  (e.withinTwoYears && e.inLawyerCapacity) ||
  (e.caseOfFormerCourt && !familyRole e) || (e.dismissed && !familyRole e)

/-- 两年窗口消失恰好解除本条全部阻却的条件。原法院案件或开除限制可能持续。 -/
theorem expiry_changes_result_iff (e : Engagement) :
    (barred {e with withinTwoYears := true} ∧ barred {e with withinTwoYears := false} = false) ↔
    e.inLawyerCapacity ∧ (familyRole e ∨ (e.caseOfFormerCourt = false ∧ e.dismissed = false)) := by
  unfold barred
  simp only [familyRole]
  cases e with
  | mk w l c d g r =>
    cases g <;> cases r <;> cases c <;> cases d <;> simp

theorem dismissal_reaches_other_cases (e : Engagement) (hd : e.dismissed)
    (he : familyRole e = false) : barred e := by
  simp [barred, hd, he]

theorem distinct_capacities :
    let e : Engagement := ⟨true, true, false, false, false, false⟩
    barred e ∧ barred {e with withinTwoYears := false} = false ∧
    barred {e with inLawyerCapacity := false, caseOfFormerCourt := true} ∧
    barred {e with inLawyerCapacity := false, caseOfFormerCourt := true, asGuardian := true} = false := by
  decide
end FormerJudge

namespace FormerSupervisor
/- 《监察官法》第 49 条。第一款限制职业，后两款限制具体代理、辩护。
   输入可同时涉及两类活动，分别返回两类审查结果。 -/
structure Activity where
  withinThreeYears : Bool
  associatedWithSupervisionOrJustice : Bool
  potentialConflict : Bool
  agentOrDefender : Bool
  caseOfFormerAuthority : Bool
  dismissed : Bool
  asGuardianOrCloseRelative : Bool

def occupationBar (a : Activity) : Bool :=
  a.withinThreeYears && a.associatedWithSupervisionOrJustice && a.potentialConflict
def representationBar (a : Activity) : Bool :=
  a.agentOrDefender && (a.caseOfFormerAuthority || a.dismissed) && !a.asGuardianOrCloseRelative

/-- 离任三年后的具体案件限制，既不要求行业关联，也不以职业冲突为必要条件。 -/
theorem after_window_iff (a : Activity) (h : a.withinThreeYears = false) :
    (occupationBar a = false ∧ representationBar a) ↔
    a.agentOrDefender ∧ a.asGuardianOrCloseRelative = false ∧
      (a.caseOfFormerAuthority ∨ a.dismissed) := by
  simp [occupationBar, representationBar, h, and_left_comm, and_comm]

/-- 未承接代理、辩护工作的离任者也可能触及第一款。 -/
theorem no_representation_iff (a : Activity) (h : a.agentOrDefender = false) :
    (occupationBar a ∧ representationBar a = false) ↔
    a.withinThreeYears ∧ a.associatedWithSupervisionOrJustice ∧ a.potentialConflict := by
  simp [occupationBar, representationBar, h, and_assoc]

theorem one_bar_can_survive :
    let a : Activity := ⟨true, true, true, true, true, false, false⟩
    occupationBar a ∧ representationBar a ∧
    occupationBar {a with potentialConflict := false} = false ∧
    representationBar {a with withinThreeYears := false} ∧
    representationBar {a with asGuardianOrCloseRelative := true} = false := by decide
end FormerSupervisor

namespace RepeatedSanction
/- 《公职人员政务处分法》第 8、15 条。分别确定处分后，
   仅核多个相同且适用第 15 条合并期间规则的处分。不同种类的从重选择另核。
   分期单位为月。降级与撤职虽同为 24 个月，不能仅凭期长相同认定同种。 -/
inductive Term where
  | warning | demerit | majorDemerit | twoYears
  deriving DecidableEq

def months : Term → Nat
  | .warning => 6
  | .demerit => 12
  | .majorDemerit => 18
  | .twoYears => 24

def upper (t : Term) (count : Nat) : Nat :=
  min (months t * count) 48

def period (t : Term) (count proposedMonths : Nat) : Option Bool :=
  if 2 ≤ count then some (decide (months t ≤ proposedMonths ∧ proposedMonths ≤ upper t count))
  else none

/-- 第一次可以选到四十八个月的同种处分次数。 -/
def saturation : Term → Nat
  | .warning => 8
  | .demerit => 4
  | .majorDemerit => 3
  | .twoYears => 2

theorem cap_reachable_iff (t : Term) (n : Nat) :
    period t n 48 = some true ↔ saturation t ≤ n := by
  cases t <;> simp [period, months, upper, saturation] <;> omega

theorem exact_bounds (t : Term) (n : Nat) (h : 2 ≤ n) :
    period t n (months t) = some true ∧ period t n (upper t n) = some true ∧
    period t n (months t - 1) = some false ∧ period t n (upper t n + 1) = some false := by
  cases t <;> simp [period, h, upper, months] <;> omega

theorem capped_sum :
    period .majorDemerit 1 18 = none ∧ period .majorDemerit 2 37 = some false ∧
    period .majorDemerit 3 48 = some true ∧ period .majorDemerit 3 54 = some false := by decide
end RepeatedSanction

end CnLaw.Semantics.PublicOffice
