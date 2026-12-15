import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.NumericBounds
import CnLaw.Semantics.CivilCommercial.Insurance.CommercialInsurance

/-!
# 人身保险分期缴费、复效与两条现金价值返还路径

《中华人民共和国保险法》2015-04-24 第三次修正并施行文本，第37、47条。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_4c715a53f3d4402c89f62ae77809f638.html

同一保单各阶段分别取证。天数为依适用起算和顺延规则核定的期间计数，
到期日内尚未超过期限。未送达、送达日不明与已知届满不能相互替代。
-/

namespace CnLaw.Semantics.Insurance.InstalmentDefault
open CnLaw CnLaw.Organization CnLaw.Semantics.ComparisonConditions CnLaw.Semantics.CommercialInsurance

/-- 无可核定的日数就保留待定，不能用零填补。 -/
@[legal_auxiliary "将共享门槛的比较提升到可能缺少计时证据的输入，不作法律定性。"]
def testDays (b : Bound) : Option Nat → FactStatus
  | none => .undetermined
  | some n => .ofBool (b.holds n)

/-- 已依第36条中止的合同。第一项为复效，第二项为保险人解除权的发生条件。
在中止起至满二年节点核验同一时点。协议含依法认定的同意。
不把曾经取得的权利推至此后的争议情形。 -/
@[legal_model] def suspended (agreed paid reachedTwoYears : FactStatus) :=
  (agreed.and paid, reachedTwoYears.and agreed.not)

/-- 直接沿用既有第36条模块的欠费分流。实际中止才进入复效问题；
减额、材料不全等均不输出第37条结论，可回看上游分流核对原因。 -/
@[legal_model] def afterArrears (status : Option GraceStatus) (originalFen : Nat)
    (route : Option ArrearsEffect) (agreed paid reachedTwoYears : FactStatus) :=
  match arrearsEffect status originalFen route with
  | some .suspend => some (suspended agreed paid reachedTwoYears)
  | _ => none

@[legal_model] def suspendedRule := LegalModel.mk
  { source := ⟨⟨.registered "cn_03_010", "2015-04-24", 37, "1"⟩,
      "合同效力依照本法第三十六条规定中止的，经保险人与投保人协商并达成协议，在投保人补交保险费后，合同效力恢复。但是，自合同效力中止之日起满二年双方未达成协议的，保险人有权解除合同。"⟩
    methods := [.literal]
    conclusion := "复效要核对协议与实际补交。满二年时未达成协议才触发该解除权，未补交不等于未达成协议。"
    scopeNote := "限依第36条实际中止的合同，排除单纯减额。只考察本条触发，不判断后续行权期限、效力争议。"
    externalFacts := ["中止起算与二周年届满、依法认定的复效合意（含视为同意）、实际补交。"] }
  (suspended, afterArrears)

theorem entry_iff (s : Option GraceStatus) (v : Nat) (r : Option ArrearsEffect)
    (a p y : FactStatus) :
    afterArrears s v r a p y = some (suspended a p y) ↔
      s = some .expired ∧ r = some .suspend := by
  cases s with
  | none => cases r <;> simp [afterArrears, arrearsEffect]
  | some status =>
    cases status <;> cases r with
    | none => simp [afterArrears, arrearsEffect]
    | some action =>
      cases action with
      | suspend => simp [afterArrears, arrearsEffect]
      | reduce n =>
        by_cases h : n < v <;> simp [afterArrears, arrearsEffect, h]

theorem reduction_not_suspension (v n : Nat) (h : n < v) (a p y : FactStatus) :
    arrearsEffect (some .expired) v (some (.reduce n)) = some (.reduce n) ∧
    afterArrears (some .expired) v (some (.reduce n)) a p y = none := by
  simp [afterArrears, arrearsEffect, h]

theorem restoration_iff (a p y : FactStatus) :
    (suspended a p y).1 = .established ↔ a = .established ∧ p = .established :=
  FactStatus.and_eq_established_iff a p

theorem power_iff (a p y : FactStatus) :
    (suspended a p y).2 = .established ↔ y = .established ∧ a = .negated := by
  cases a <;> cases y <;> cases p <;> decide

theorem incompatible (a p y : FactStatus) (h : (suspended a p y).1 = .established) :
    (suspended a p y).2 = .negated := by
  obtain ⟨rfl, rfl⟩ := (restoration_iff a p y).mp h
  cases y <;> rfl

theorem agreement_without_payment (y : FactStatus) :
    suspended .established .negated y = (.negated, .negated) := by
  cases y <;> rfl

theorem anniversary :
    suspended .negated .negated .negated = (.negated, .negated) ∧
    suspended .negated .negated .established = (.negated, .established) ∧
    suspended .undetermined .negated .established = (.negated, .undetermined) := by decide

/-- 分别查询两条路径下未履行的返还义务。余额按合同核定为正且未清偿。
第一项核实保险人依第37条行权并生效，第二项查投保人解除及收通知后的超期。
两项是独立查询，不推定两次解除同时有效。 -/
@[legal_model] def refunds (power effectiveExercise holderCancelled : FactStatus)
    (receiptDays : Option Nat) :=
  (power.and effectiveExercise,
    holderCancelled.and (testDays ⟨.gt, 30, .calendarDay, ⟨"收到投保人解除通知", "依法核定"⟩⟩ receiptDays))

@[legal_model] def refundRule := LegalModel.mk
  { source := ⟨⟨.registered "cn_03_010", "2015-04-24", 37, "2"⟩,
      "保险人依照前款规定解除合同的，应当按照合同约定退还保险单的现金价值。"⟩
    methods := [.literal, .systematic]
    supporting := [⟨⟨⟨.registered "cn_03_010", "2015-04-24", 47, "1"⟩,
      "投保人解除合同的，保险人应当自收到解除合同通知之日起三十日内，按照合同约定退还保险单的现金价值。"⟩,
      .relatedProvision, "仅投保人解除路径适用本条的收通知后三十日。"⟩]
    conclusion := "保险人依法解除触发返还，不能只凭取得解除权即认定已解除。投保人解除另从收通知起查有无逾期。"
    scopeNote := "仅核对这两条的现金价值返还，第一项不判断到期日，第二项未超期不代表无返还义务。"
    externalFacts := ["解除权及行使效力、投保人解除效力、收通知起依法核定的日数、按约核定尚未退还的现金价值。"] }
  refunds

theorem unexercised (a p y h : FactStatus) (d : Option Nat) :
    (refunds (suspended a p y).2 .negated h d).1 = .negated := by
  cases (suspended a p y).2 <;> simp [refunds, *] <;> rfl

theorem insurer_refund_iff (r e h : FactStatus) (d : Option Nat) :
    (refunds r e h d).1 = .established ↔ r = .established ∧ e = .established :=
  FactStatus.and_eq_established_iff r e

theorem insurer_refund_after_suspension (a p y e h : FactStatus) (d : Option Nat) :
    (refunds (suspended a p y).2 e h d).1 = .established ↔
      (y = .established ∧ a = .negated) ∧ e = .established := by
  rw [insurer_refund_iff, power_iff]

theorem holder_delay_iff (r e h : FactStatus) (d : Nat) :
    (refunds r e h (some d)).2 = .established ↔ h = .established ∧ 30 < d := by
  rw [refunds, FactStatus.and_eq_established_iff]
  by_cases hd : 30 < d <;> simp [testDays, Bound.holds, hd, FactStatus.ofBool]

theorem receipt_unknown (r e h : FactStatus) :
    (refunds r e h none).2 = h.and .undetermined := by rfl

theorem two_notices :
    refunds .established .established .negated none = (.established, .negated) ∧
    refunds .negated .negated .established (some 30) = (.negated, .negated) ∧
    refunds .negated .negated .established (some 31) = (.negated, .established) ∧
    refunds .negated .negated .established none = (.negated, .undetermined) := by decide

end CnLaw.Semantics.Insurance.InstalmentDefault
