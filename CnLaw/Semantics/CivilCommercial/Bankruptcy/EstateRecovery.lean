import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 企业破产法第35、36条 · 追缴出资与追回财产
《中华人民共和国企业破产法》2006-08-27 通过，2007-06-01 施行。
https://xzfy.moj.gov.cn/c/2021-01-06/487747.shtml
第35条核对一笔认缴的未履行余额，第36条分别核对同一人的两类财产。
限依法由管理人行使相应职权的案件，不裁判出资效力、财产归属或诉讼结果。
-/

namespace CnLaw.Semantics.Bankruptcy.EstateRecovery
open CnLaw CnLaw.Organization

@[legal_source] def capitalText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_020", "2007-06-01", 35, "1"⟩
  quotation := "人民法院受理破产申请后，债务人的出资人尚未完全履行出资义务的，管理人应当要求该出资人缴纳所认缴的出资，而不受出资期限的限制。"

/-- 单笔货币出资，以分计。paid 为已核定、可抵充该笔义务的金额。
matured 指约定期限是否已到。申请并不等于受理。 -/
@[legal_model] structure Capital where
  accepted : FactStatus
  investor : FactStatus
  matured : FactStatus
  subscribed : Nat
  paid : Option Nat

@[legal_model] def demand : LegalModel (Capital → Option Nat) :=
  ⟨{ source := capitalText
     methods := [.literal, .systematic]
     conclusion := "受理后应催缴认缴额中尚未履行的余额，约定出资期限不阻断。"
     scopeNote := "仅给出可确定的正额。无输出可能是缺证、已足额、超额待核或本条不适用。"
     assumptions := ["限已核定的同一笔货币认缴，未处理抽逃、抵销、非货币估价或本金之外请求。"]
     externalFacts := ["法院受理、出资人身份、认缴额及本笔已履行额。"] },
   fun c => if c.accepted.and c.investor = .established then
     match c.paid with
     | some p => if p < c.subscribed then some (c.subscribed - p) else none
     | none => none
   else none⟩

theorem demand_iff (c : Capital) (a : Nat) :
    demand.expected c = some a ↔
      (c.accepted = .established ∧ c.investor = .established) ∧
      ∃ p, c.paid = some p ∧ 0 < a ∧ p + a = c.subscribed := by
  simp only [demand, FactStatus.and_eq_established_iff]
  split
  · rename_i h
    cases hp : c.paid with
    | none => simp
    | some p =>
      dsimp only
      constructor
      · intro e
        split at e
        · have ha := Option.some.inj e
          exact ⟨h, p, rfl, by omega, by omega⟩
        · contradiction
      · rintro ⟨_, q, hq, ha, he⟩
        have eq := Option.some.inj hq
        rw [ite_eq_left (by omega)]
        exact congrArg some (by omega)
  · rename_i h
    simp [h]

/-- 期限未到、已到或期限证据缺失，对本条的结果完全相同。 -/
theorem maturity_irrelevant (c : Capital) (m : FactStatus) :
    demand.expected {c with matured := m} = demand.expected c := rfl

theorem acceptance_required (c : Capital) (h : c.accepted ≠ .established) :
    demand.expected c = none := by
  have hx : c.accepted.and c.investor ≠ .established :=
    fun e => h ((FactStatus.and_eq_established_iff _ _).mp e).1
  simp [demand, hx]

theorem paid_unknown (c : Capital) :
    demand.expected {c with paid := none} = none := by
  simp [demand]

theorem no_positive_balance (c : Capital) (p : Nat) (h : c.subscribed ≤ p) :
    demand.expected {c with paid := some p} = none := by
  simp [demand, Nat.not_lt.mpr h]

/-- 尚差一分、足额与超额的边界。超额不能反推出对出资人的负值请求。 -/
theorem last_fen (m : FactStatus) (p : Nat) :
    let c : Capital := ⟨.established, .established, m, p + 1, some p⟩
    demand.expected c = some 1 ∧
    demand.expected {c with paid := some (p + 1)} = none ∧
    demand.expected {c with paid := some (p + 2)} = none := by
  simp [demand, FactStatus.and]

/-- 追缴后再缴一部分，重算的正余额恰好减少该数，不能重复追缴。 -/
theorem partial_payment (c : Capital) (p a extra : Nat)
    (hp : c.paid = some p) (ha : demand.expected c = some a) (h : extra < a) :
    demand.expected {c with paid := some (p + extra)} = some (a - extra) := by
  obtain ⟨gate, q, hq, _, heq⟩ := (demand_iff c a).mp ha
  have e := Option.some.inj (hp.symm.trans hq)
  apply (demand_iff _ _).mpr
  exact ⟨gate, p + extra, rfl, by omega, by change p + extra + (a - extra) = c.subscribed; omega⟩

@[legal_source] def recoveryText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_020", "2007-06-01", 36, "1"⟩
  quotation := "债务人的董事、监事和高级管理人员利用职权从企业获取的非正常收入和侵占的企业财产，管理人应当追回。"

/-- 在已受理且管理人依法履职的案件中，分别核实该人的职务与两类标的。
misappropriation 已含对企业财产的侵占认定，不能由单纯占有推定。 -/
@[legal_model] structure Insider where
  director : FactStatus
  supervisor : FactStatus
  seniorManager : FactStatus
  usedPositionForIncome : FactStatus
  abnormalIncomeFromEnterprise : FactStatus
  misappropriation : FactStatus

@[legal_model] def role (i : Insider) : FactStatus :=
  i.director.or (i.supervisor.or i.seniorManager)

@[legal_model] structure Recovery where
  income : FactStatus
  property : FactStatus
  deriving DecidableEq

@[legal_model] def recover : LegalModel (Insider → Recovery) :=
  ⟨{ source := recoveryText
     methods := [.literal, .systematic]
     conclusion := "任一法定职务即可，两类标的分别认定，追回其中一类无需同时证明另一类。"
     scopeNote := "仅核验管理人的追回义务，不计算返还后债权顺位及分配额。"
     assumptions := ["利用职权获取非正常收入与侵占企业财产分别核实，不以收入取得方式代替侵占认定。"]
     externalFacts := ["职务、利用职权、从企业取得非正常收入、侵占本企业财产均须依法查明。"] },
   fun i => ⟨(role i).and (i.usedPositionForIncome.and i.abnormalIncomeFromEnterprise),
             (role i).and i.misappropriation⟩⟩

@[legal_auxiliary "三值析取的成立条件"]
private theorem or_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem income_iff (i : Insider) :
    (recover.expected i).income = .established ↔
      (i.director = .established ∨ i.supervisor = .established ∨ i.seniorManager = .established) ∧
      i.usedPositionForIncome = .established ∧ i.abnormalIncomeFromEnterprise = .established := by
  simp only [recover, role, FactStatus.and_eq_established_iff, or_iff]

theorem property_iff (i : Insider) :
    (recover.expected i).property = .established ↔
      (i.director = .established ∨ i.supervisor = .established ∨ i.seniorManager = .established) ∧
      i.misappropriation = .established := by
  simp only [recover, role, FactStatus.and_eq_established_iff, or_iff]

theorem no_office (i : Insider) :
    recover.expected {i with director := .negated, supervisor := .negated,
                               seniorManager := .negated} = ⟨.negated, .negated⟩ := rfl

/-- 未核实收入取得途径时，可以先核实侵占。两类证据各自保持三值。 -/
theorem supervisor_paths (useOfOffice taking : FactStatus) :
    recover.expected ⟨.negated, .established, .undetermined,
                      useOfOffice, .established, taking⟩ = ⟨useOfOffice, taking⟩ := by
  cases useOfOffice <;> cases taking <;> decide

theorem income_not_property (i : Insider) (s a : FactStatus) :
    (recover.expected {i with usedPositionForIncome := s,
                              abnormalIncomeFromEnterprise := a}).property =
    (recover.expected i).property := rfl

example :
    let c : Capital := ⟨.established, .established, .negated, 10000, some 4000⟩
    demand.expected c = some 6000 ∧
    demand.expected {c with accepted := .undetermined} = none ∧
    demand.expected {c with paid := none} = none := by decide

example :
    let i : Insider := ⟨.negated, .established, .negated, .undetermined, .established, .established⟩
    recover.expected i = ⟨.undetermined, .established⟩ ∧
    recover.expected {i with usedPositionForIncome := .established, misappropriation := .negated} =
      ⟨.established, .negated⟩ := by decide

end CnLaw.Semantics.Bankruptcy.EstateRecovery
