/-! 两部法律的受赠目的、收据和救济规则分别计算。适用主体和捐赠事实由外部确定。 -/
namespace CnLaw.Semantics.CareAndAccess

/-! 公益事业捐赠法第 16、18 条。用途变更同时核对必要性和同意，
未订协议时只报告本条未触发，其他用途限制仍须另核。 -/
namespace PublicDonation

inductive Use where
  | asAgreed
  | changed (necessary consent : Bool)
  deriving DecidableEq
structure Receipt where
  lawfulAndValid : Bool
  registered : Bool
  safeguarded : Bool

def purpose (agreement : Bool) (use : Use) : Option Bool :=
  if agreement then
    match use with
    | .asAgreed => some true
    | .changed need permission => some (need && permission)
  else none

def passes (receipt : Receipt) (agreement : Bool) (use : Use) :=
  receipt.lawfulAndValid && receipt.registered && receipt.safeguarded &&
  decide (purpose agreement use ≠ some false)

theorem change_iff (r : Receipt) (agreed needed consent : Bool) :
    passes r agreed (.changed needed consent) = true ↔
      r.lawfulAndValid ∧ r.registered ∧ r.safeguarded ∧ (agreed → needed ∧ consent) := by
  cases agreed <;> simp [passes, purpose, and_assoc]

theorem no_agreement (u : Use) (a : Bool) : purpose a u = none ↔ ¬ a := by
  cases u <;> cases a <;> simp [purpose]

theorem consent_alone :
    let r : Receipt := ⟨true,true,true⟩
    ¬passes r true (.changed false true) ∧
    passes r true (.changed true true) ∧
    ¬passes {r with registered := false} true .asAgreed := by decide

end PublicDonation

/-! 红十字会法第 21 条。用途冲突须逐一核实适用的募捐方案、意愿、协议。
已有违反用途并滥用的事实才讨论改正请求和拒不改正后的途径。 -/
namespace RedCross

structure Misuse where
  planBreach : Bool
  wishesBreach : Bool
  agreementBreach : Bool
  abuse : Bool

inductive Response where
  | notRequested | pending | corrected | refused
  deriving DecidableEq

inductive Right where
  | inspect | copy | requestCorrection | complaint | report | courtAction
  deriving DecidableEq

def available (m : Misuse) (r : Response) : Right → Bool
  | .inspect | .copy => true
  | .requestCorrection =>
    (m.planBreach || m.wishesBreach || m.agreementBreach) && m.abuse
  | .complaint | .report | .courtAction =>
    (m.planBreach || m.wishesBreach || m.agreementBreach) && m.abuse && decide (r = .refused)

theorem recourse_iff (m : Misuse) (r : Response) :
    (available m r .complaint ∧ available m r .report ∧ available m r .courtAction) ↔
      (m.planBreach ∨ m.wishesBreach ∨ m.agreementBreach) ∧ m.abuse ∧ r = .refused := by
  simp [available, and_assoc, or_assoc]

theorem pre_refusal (m : Misuse) (r : Response) (h : r ≠ .refused) :
    available m r .inspect ∧ available m r .copy ∧ ¬available m r .courtAction ∧
    (available m r .requestCorrection ↔
      (m.planBreach ∨ m.wishesBreach ∨ m.agreementBreach) ∧ m.abuse) := by
  simp [available, h, or_assoc]

theorem pending_is_not_refusal :
    let m : Misuse := ⟨false,true,false,true⟩
    available m .pending .requestCorrection ∧ ¬available m .pending .complaint ∧
    available m .refused .complaint ∧ ¬available {m with abuse := false} .refused .complaint := by
  decide

end RedCross
end CnLaw.Semantics.CareAndAccess
