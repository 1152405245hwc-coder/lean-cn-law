import Std

/-! 合议庭与检察委员会。先核组成和权限，案件适用何种审理程序另核。 -/
namespace CnLaw.Semantics.PublicOffice

namespace CourtPanel
/- 《人民法院组织法》第 30 条第 1、2 款。成员穷尽为法官和人民陪审员，
   只查人数及审判长须为其中一名法官。院长、庭长参加时的指定另核。 -/
def composition (judges assessors : Nat) : Bool :=
  decide (0 < judges ∧ 3 ≤ judges + assessors ∧ (judges + assessors) % 2 = 1)

/-- 给定陪审员数，法官的奇偶性必须与之相反，且始终至少一名法官。 -/
theorem parity_iff (j a : Nat) :
    composition j a ↔ 0 < j ∧ 3 ≤ j + a ∧ j % 2 ≠ a % 2 := by
  simp only [composition, decide_eq_true_eq]
  omega

theorem seat_change (j a : Nat) (h : composition j a) :
    composition (j + 1) a = false ∧ composition j (a + 1) = false ∧
    composition (j + 2) a := by
  simp only [composition, decide_eq_true_eq, decide_eq_false_iff_not] at *
  omega

theorem minimum_panel (a : Nat) :
    composition 0 a = false ∧ composition 1 0 = false ∧ composition 1 2 ∧ composition 3 0 := by
  simp [composition]
/-- 第 30 条第 3 款、第 31 条。全员均有表决权且二选一的评议，审判长无额外票。
    输入为支持拟采意见的成员数、少数意见是否入卷、签名的不同成员数。 -/
def minutes (j a support signatures : Nat) (minorityRecorded : Bool) : Bool :=
  composition j a && decide (support ≤ j+a ∧ j+a < 2*support ∧ signatures = j+a) &&
    (decide (support = j+a) || minorityRecorded)

/-- 如少数意见未入卷，只有全体一致且全员签名才符合所核条件。 -/
theorem unanimity_without_record (j a v s : Nat) :
    minutes j a v s false ↔ composition j a ∧ v = j+a ∧ s = j+a := by
  simp only [minutes, composition, Bool.and_eq_true, Bool.or_false,
    decide_eq_true_eq]
  omega

theorem minority_retains_signature (k : Nat) :
    minutes (2*k+3) 0 (k+2) (2*k+3) true ∧
    minutes (2*k+3) 0 (k+2) (k+2) true = false ∧
    minutes (2*k+3) 0 (k+2) (2*k+3) false = false := by
  simp [minutes, composition] <;> omega
end CourtPanel

namespace ProcuratorialCommittee
/- 《人民检察院组织法》第 32 条。地方院检察长与多数意见不同时的可选报请对象。
   两类事项独立输入。主持人、出席和报请分别判断，未报请不等同于违反义务。 -/
inductive Chair where
  | chief | delegatedDeputy | other
  deriving DecidableEq

def meeting (total present : Nat) (chair : Chair) : Bool :=
  decide (present ≤ total ∧ total < 2 * present ∧ chair ≠ .other)

inductive Destination where
  | nextProcuratorate | localStandingCommittee
  deriving DecidableEq

def mayRefer (dissent caseHandling major : Bool) (dest : Destination) : Bool :=
  dissent && match dest with
    | .nextProcuratorate => caseHandling || major
    | .localStandingCommittee => major

/-- 在合法开会的范围内，唯一可报上一级院而无本级人大常委会路线的情形。 -/
theorem higher_only_iff (n p : Nat) (chair : Chair) (d c m : Bool) :
    (meeting n p chair ∧ mayRefer d c m .nextProcuratorate ∧
      mayRefer d c m .localStandingCommittee = false) ↔
    (n / 2 + 1 ≤ p ∧ p ≤ n ∧ chair ≠ .other) ∧ d ∧ c ∧ m = false := by
  have quorum : meeting n p chair ↔ n / 2 + 1 ≤ p ∧ p ≤ n ∧ chair ≠ .other := by
    have half : n < 2 * p ↔ n / 2 + 1 ≤ p := by omega
    simp only [meeting, decide_eq_true_eq, half]
    exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩
  rw [quorum]
  cases d <;> cases c <;> cases m <;> simp [mayRefer]

theorem major_routes (c : Bool) :
    mayRefer true c true .localStandingCommittee ∧ mayRefer true c true .nextProcuratorate ∧
    mayRefer false c true .nextProcuratorate = false := by
  cases c <;> decide

theorem half_attendance (k : Nat) :
    meeting (2 * k + 2) (k + 1) .chief = false ∧
    meeting (2 * k + 2) (k + 2) .delegatedDeputy ∧ meeting (2 * k + 2) (k + 2) .other = false := by
  simp [meeting]
  omega
end ProcuratorialCommittee

namespace AssessorVote
/- 《人民陪审员法》第 14、21 至 23 条。已依法组成的三人或七人合议庭。
   票数模型针对全体有表决权成员二选一，意见分歧的记录与提请程序另核。 -/
inductive Panel where
  | three | seven
inductive Issue where
  | fact | law
inductive Participation where
  | opinionAndVote | opinionOnly
  deriving DecidableEq

def role : Panel → Issue → Participation
  | .seven, .law => .opinionOnly
  | _, _ => .opinionAndVote

/-- 七人庭有法官三名和人民陪审员四名。输入均为支持同一意见的人数。 -/
def majority (issue : Issue) (judges lay : Nat) : Option Bool :=
  if judges ≤ 3 ∧ lay ≤ 4 then
    some (match role .seven issue with
    | .opinionAndVote => decide (7 < 2 * (judges + lay))
    | .opinionOnly => decide (3 < 2 * judges))
  else none

/-- 同一组意见在事实问题上构成多数、在法律适用上却不能构成多数的精确区间。 -/
theorem fact_only_iff (j a : Nat) :
    (majority .fact j a = some true ∧ majority .law j a = some false) ↔
    j ≤ 1 ∧ 4 - j ≤ a ∧ a ≤ 4 := by
  unfold majority
  split <;> simp [role] <;> omega

theorem law_independent (j a b : Nat) (ha : a ≤ 4) (hb : b ≤ 4) :
    majority .law j a = majority .law j b := by
  simp [majority, role, ha, hb]

theorem assessor_boundary :
    role .three .law = .opinionAndVote ∧ role .seven .law = .opinionOnly ∧
    majority .fact 1 3 = some true ∧ majority .law 1 3 = some false ∧
    majority .law 2 0 = some true ∧ majority .fact 4 0 = none := by decide
end AssessorVote

end CnLaw.Semantics.PublicOffice
