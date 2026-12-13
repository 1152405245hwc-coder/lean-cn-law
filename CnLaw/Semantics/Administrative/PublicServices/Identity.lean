/-!
# 户籍姓名、居民身份证与普通护照
年龄均为相关事件时已满周岁数。申请主体、应申领与否、证件期限和机关办理义务分开判断。
-/
namespace CnLaw.Semantics.PublicServices

/-! 《户口登记条例》第18条。只判断向户口登记机关提出姓名变更申请的列明主体。 -/
namespace NameChange

inductive Filer where
  | self | parent | adopter | other
  deriving DecidableEq, Repr

def listed (years : Nat) (who : Filer) : Bool :=
  match who with
  | .self => true
  | .parent | .adopter => decide (years < 18)
  | .other => false

/-- 比较两个时点。恰在跨过十八岁边界时，父母或收养人的列明申请资格消失。 -/
theorem loss_iff (a b : Nat) (f : Filer) :
    (listed a f ∧ listed b f = false) ↔
      (f = .parent ∨ f = .adopter) ∧ a < 18 ∧ 18 ≤ b := by
  cases f <;> simp [listed]

theorem before_and_after (k : Nat) :
    listed 17 .adopter ∧ listed (18 + k) .adopter = false ∧
    listed (18 + k) .self ∧ listed 17 .self ∧ listed 17 .other = false := by
  simp [listed]

end NameChange

/-! 《居民身份证法》第2、5、7条。以境内居住的中国公民为对象。 -/
namespace ResidentCard

inductive Term where
  | years (n : Nat) | longTerm
  deriving DecidableEq, Repr

def validity (age : Nat) : Term :=
  if age < 16 then .years 5 else if age < 26 then .years 10
  else if age < 46 then .years 20 else .longTerm

inductive Request where
  | voluntaryByGuardian | required
  deriving DecidableEq, Repr

def application (age : Nat) : Request :=
  if age < 16 then .voluntaryByGuardian else .required

/-- 两次观察独立。申请时与实际核定有效期时可能已跨过生日。 -/
theorem guardian_then_ten_years (applied issued : Nat) :
    (application applied = .voluntaryByGuardian ∧ validity issued = .years 10) ↔
      applied < 16 ∧ 16 ≤ issued ∧ issued ≤ 25 := by
  unfold validity application
  grind

theorem term_partition (a : Nat) :
    (validity a = .years 5 ↔ application a = .voluntaryByGuardian) ∧
    (validity a = .years 10 ↔ 16 ≤ a ∧ a ≤ 25) ∧
    (validity a = .years 20 ↔ 26 ≤ a ∧ a ≤ 45) ∧
    (validity a = .longTerm ↔ 46 ≤ a) := by
  unfold validity application
  grind

theorem transitions :
    application 15 = .voluntaryByGuardian ∧ application 16 = .required ∧
    validity 25 ≠ validity 26 ∧ validity 45 ≠ validity 46 := by decide

end ResidentCard

/-! 《护照法》第6、7条。只核普通护照。延长至三十日为总时限，不额外加三十日。 -/
namespace OrdinaryPassport

structure Extension where
  remote : Bool
  transportDifficult : Bool
  specialCircumstances : Bool
  unableOnTime : Bool
  headApproved : Bool

def mayExtend (e : Extension) :=
  (e.remote || e.transportDifficult || e.specialCircumstances) &&
  e.unableOnTime && e.headApproved

def inWindow (e : Extension) (receipt issueDay : Nat) :=
  decide (receipt ≤ issueDay ∧ issueDay ≤ receipt + (if mayExtend e then 30 else 15))

/-- 仅看加急请求已成立时的另行办理义务。不为「及时」添加天数。 -/
def issuanceCheck (e : Extension) (r i : Nat) (urgentRequest timelyHandling : Bool) :=
  inWindow e r i && (!urgentRequest || timelyHandling)

def refusalNotice (writtenReasons toldReviewRight toldSuitRight : Bool) :=
  writtenReasons && toldReviewRight && toldSuitRight

theorem extra_days_iff (e : Extension) (r d : Nat) :
    (r + 15 < d ∧ inWindow e r d) ↔
      (e.remote ∨ e.transportDifficult ∨ e.specialCircumstances) ∧
      e.unableOnTime ∧ e.headApproved ∧ r + 16 ≤ d ∧ d ≤ r + 30 := by
  by_cases h : mayExtend e = true
  · have gate := h
    simp [mayExtend, or_assoc] at gate
    simp only [inWindow, h, ↓reduceIte, decide_eq_true_eq]
    exact ⟨fun k => ⟨gate.1.1, gate.1.2, gate.2, by omega, k.2.2⟩,
      fun k => by omega⟩
  · simp only [inWindow, h, decide_eq_true_eq]
    simp [mayExtend] at h
    grind

theorem urgency_is_separate (e : Extension) (r : Nat) :
    issuanceCheck e r (r + 15) false false ∧
    issuanceCheck e r (r + 15) true false = false ∧
    issuanceCheck e r (r + 31) false true = false := by
  simp [issuanceCheck, inWindow]
  split <;> omega

theorem refusal_requires_both_routes (w a s : Bool) :
    refusalNotice w a s = true ↔ w ∧ a ∧ s := by
  simp [refusalNotice, and_assoc]

def years (a : Nat) := if a < 16 then 5 else 10

/-- 同一年龄比较，两种证件的有效期从二十六周岁起分开。 -/
theorem same_duration_iff (a : Nat) :
    ResidentCard.validity a = .years (years a) ↔ a < 26 := by
  unfold ResidentCard.validity years
  grind

end OrdinaryPassport
end CnLaw.Semantics.PublicServices
