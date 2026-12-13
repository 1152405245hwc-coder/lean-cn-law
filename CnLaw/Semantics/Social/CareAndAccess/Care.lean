/-!
照护、家庭教育和赡养。周岁按相关事件当日认定。每项只返回所列条文的要求。
有无特别照顾需要、不能履行原因、能力以及适用的特别规定均须核实。
-/
namespace CnLaw.Semantics.CareAndAccess

/-! 未成年人保护法第 21 条。无人看护、临时照护人不适格和脱离监护单独生活分别判断。 -/
namespace ChildCare

inductive Supervision where
  | unattended
  | temporary (noCapacity limitedCapacity seriousInfection otherUnsuitable : Bool)
  | other
  deriving DecidableEq

def unsuitable : Supervision → Bool
  | .unattended => true
  | .temporary a b c d => a || b || c || d
  | .other => false

def breach (age : Nat) (special aloneBeyondGuardianship : Bool) (mode : Supervision) : Bool :=
  decide (age < 18) &&
    (((decide (age < 8) || special) && unsuitable mode) ||
      (decide (age < 16) && aloneBeyondGuardianship))

theorem two_independent_limits (a : Nat) (s alone : Bool) (m : Supervision) :
    breach a s alone m = true ↔
      ((a < 8 ∨ (a < 18 ∧ s = true)) ∧ unsuitable m = true) ∨
      (a < 16 ∧ alone = true) := by
  simp only [breach, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  by_cases h : a < 18
  · simp [h]
  · have h8 : ¬ a < 8 := by omega
    have h16 : ¬ a < 16 := by omega
    simp [h, h8, h16]

theorem temporary_bar (a : Nat) (h : a < 8) (b c d e : Bool) :
    breach a false false (.temporary b c d e) = true ↔
      b = true ∨ c = true ∨ d = true ∨ e = true := by
  rw [two_independent_limits]
  simp [unsuitable, h, or_assoc]

theorem age_transitions :
    breach 7 false false .unattended ∧ ¬ breach 8 false false .unattended ∧
    breach 15 false true .other ∧ ¬ breach 16 false true .other ∧
    breach 17 true false .unattended ∧ ¬ breach 18 true false .unattended := by decide

end ChildCare

/-! 家庭教育促进法第 20、21 条。父母分居或离异和依法委托照护可以同时发生。
两个拒绝或怠于履行标志分别指父母双方，阻碍指任一方阻碍另一方。 -/
namespace FamilyEducation

structure Facts where
  apartOrDivorced : Bool
  cooperate : Bool
  lapseA : Bool
  lapseB : Bool
  obstruct : Bool
  statutoryException : Bool
  delegated : Bool
  contactCarer : Bool
  contactChild : Bool
  regularInquiry : Bool
  sharedEducation : Bool

def parents (f : Facts) : Bool :=
  !f.apartOrDivorced || (f.cooperate && !f.lapseA && !f.lapseB &&
    (!f.obstruct || f.statutoryException))

def delegation (f : Facts) : Bool :=
  !f.delegated || (f.contactCarer && f.contactChild && f.regularInquiry && f.sharedEducation)

def satisfies (f : Facts) := parents f && delegation f

theorem exception_scope (f : Facts) (h : f.apartOrDivorced) (e : f.statutoryException)
    (d : f.delegated) :
    satisfies f = true ↔
      f.cooperate ∧ ¬ f.lapseA ∧ ¬ f.lapseB ∧ f.contactCarer ∧ f.contactChild ∧
      f.regularInquiry ∧ f.sharedEducation := by
  simp [satisfies, parents, delegation, h, e, d, and_assoc]

theorem obstruction_changes_outcome (f : Facts) (h : f.apartOrDivorced) (o : f.obstruct)
    (ok : f.cooperate ∧ ¬ f.lapseA ∧ ¬ f.lapseB ∧ delegation f) :
    satisfies f = f.statutoryException := by
  obtain ⟨a, b, c, d⟩ := ok
  simp [satisfies, parents, h, o, a, b, c, d]

theorem contact_required (f : Facts) (h : f.delegated) (c : ¬ f.contactChild) :
    satisfies f = false := by simp [satisfies, delegation, h, c]

end FamilyEducation

/-! 老年人权益保障法第 2、19–21 条。以已认定的赡养人和中国公民为对象。
协议签订和内容、实际履行、请求给付分别返回。 -/
namespace Support

structure Assessment where
  agreementConforms : Bool
  refusalForbidden : Bool
  marriageInterference : Bool
  paymentClaim : Bool
  deriving DecidableEq, Repr

inductive FamilyEvent where
  | unchanged | divorce | remarriage
  deriving DecidableEq

/-- 分别审查履行情况、以放弃继承为由拒养，以及子女或其他亲属对离婚或再婚的干涉。
未履行并不必然等于明确拒养。拒养标记可以与后来补行并存。 -/
def assess (age : Nat) (consent lawful respectsWill performed refusalByWaiver interfered : Bool)
    (event : FamilyEvent) : Option Assessment :=
  if age < 60 then none
  else
    let blocked := match event with
      | .unchanged => false -- 此处只查干涉离婚或再婚，婚后生活另核。
      | .divorce | .remarriage => interfered
    some ⟨consent && lawful && respectsWill, refusalByWaiver, blocked, !performed⟩

theorem age_scope (n : Nat) (a b c d r i : Bool) (e : FamilyEvent) :
    assess n a b c d r i e = none ↔ n < 60 := by simp [assess]

theorem agreement_and_performance (n : Nat) (h : 60 ≤ n)
    (a b c d r i : Bool) (e : FamilyEvent) :
    assess n a b c d r i e = some ⟨true,false,false,false⟩ ↔
      a ∧ b ∧ c ∧ ¬ r ∧ (e = .unchanged ∨ ¬ i) ∧ d := by
  cases e <;> simp [assess, Nat.not_lt.mpr h, and_assoc]

theorem claim_survives (n : Nat) (h : 60 ≤ n) (a b c r i : Bool) (e : FamilyEvent) :
    (assess n a b c false r i e).map Assessment.paymentClaim = some true := by
  simp [assess, Nat.not_lt.mpr h]

theorem remarriage_and_waiver :
    assess 60 true true true false true true .remarriage =
      some ⟨true,true,true,true⟩ := by decide

end Support
end CnLaw.Semantics.CareAndAccess
