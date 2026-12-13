import CnLaw.Kernel.Interpretation
import CnLawNational.S.CivilCommercial.S018

/-!
# 公开募集基金的相对门槛、绝对下限与失败返还

《证券投资基金法》（2015 年修正）第 52 条第 4 项、第 58–60 条，
《公开募集证券投资基金运作管理办法》（证监会令第 104 号）第 12、13 条。
按募集期限届满时已核实的登记和认购数据比较。处理普通公募基金，发起式或
适用特别口径的产品另列复核。份额用同一最小计量单位，金额为人民币分。
-/
namespace CnLaw.Semantics.SecuritiesFunds.PublicOffering

open CnLawNational.S.CivilCommercial.S018

theorem sources_live :
    ([⟨s_52, "1", some 0⟩, ⟨s_58, "1", some 0⟩, ⟨s_59, "1", some 0⟩,
      ⟨s_60, "1", some 0⟩, ⟨s_60, "2", some 1⟩] : List Loc).all Loc.inForce = true := by decide

/-- 第 52 条两类份额数据不同。此处以已经核定的准予注册数为准。 -/
inductive Reference where
  | closedEnd (registeredSize : Nat)
  | openEnd (registeredMinimum : Nat)
  deriving DecidableEq

/-- 第 58 条的份额条件。封闭式用交叉相乘，开放式不含等号。 -/
def relative (r : Reference) (units : Nat) : Bool :=
  match r with
  | .closedEnd size => decide (4 * size ≤ 5 * units)
  | .openEnd minimum => decide (minimum < units)

/-- 核算能满足第 58 条的最小单位数。 -/
def relativeFloor : Reference → Nat
  | .closedEnd size => (4 * size + 4) / 5
  | .openEnd minimum => minimum + 1

theorem relative_iff (r u) : relative r u = true ↔ relativeFloor r ≤ u := by
  cases r <;> simp [relative, relativeFloor] <;> omega

/-- 每份拆成 extra + 1 个单位，因此分母始终为正。每个计量单位可小于一份。 -/
def absoluteFloor (extra : Nat) := 200_000_000 * (extra + 1)

def leastUnits (extra : Nat) (r : Reference) :=
  max (absoluteFloor extra) (relativeFloor r)

structure Totals where
  units : Nat
  amountFen : Nat
  holders : Nat
  deriving DecidableEq

/-- 办法第 12 条第 1 款的三个下限。 -/
def ordinaryFloors (extra : Nat) (t : Totals) : Bool :=
  decide (absoluteFloor extra ≤ t.units ∧ 20_000_000_000 ≤ t.amountFen ∧ 200 ≤ t.holders)

/-- 第 58 条本身的份额条件以及依办法确定的一般人数条件。 -/
def law58 (r : Reference) (t : Totals) : Bool :=
  relative r t.units && decide (200 ≤ t.holders)

theorem law58_iff (r t) :
    law58 r t = true ↔ relativeFloor r ≤ t.units ∧ 200 ≤ t.holders := by
  simp [law58, relative_iff]

/-- 对 ordinary 分支，数据已经核实、单位一致且无其他影响判断的特别规则。 -/
inductive Regime where
  | ordinary | sponsorInitiated | review
  deriving DecidableEq

inductive Outcome where
  | verifyRegime | statutoryFailure | additionalFloorMissed | verificationAndFiling
  deriving DecidableEq

/-- 普通基金未达法第 58 条，与仅未达办法的附加下限分别输出。
后一路径不直接推定法第 60 条的责任。 -/
def screen (regime : Regime) (extra : Nat) (r : Reference) (t : Totals) : Outcome :=
  if regime ≠ .ordinary then .verifyRegime
  else if law58 r t then
    if ordinaryFloors extra t then .verificationAndFiling else .additionalFloorMissed
  else .statutoryFailure

theorem special_iff (mode e r t) :
    screen mode e r t = .verifyRegime ↔ mode ≠ .ordinary := by
  unfold screen
  grind

theorem failure_iff (mode e r t) :
    screen mode e r t = .statutoryFailure ↔
      mode = .ordinary ∧ (t.units < relativeFloor r ∨ t.holders < 200) := by
  unfold screen
  simp only [law58_iff]
  grind

theorem additional_iff (e r t) :
    screen .ordinary e r t = .additionalFloorMissed ↔
      relativeFloor r ≤ t.units ∧ 200 ≤ t.holders ∧
        (t.units < absoluteFloor e ∨ t.amountFen < 20_000_000_000) := by
  simp [screen, law58_iff, ordinaryFloors]
  grind

theorem filing_iff (e r t) :
    screen .ordinary e r t = .verificationAndFiling ↔
      leastUnits e r ≤ t.units ∧ 20_000_000_000 ≤ t.amountFen ∧ 200 ≤ t.holders := by
  simp [screen, law58_iff, ordinaryFloors, leastUnits]
  grind

/-- 对每种准予注册数和计量精度，存在能通过的输入，退一个最小单位一定不能通过。 -/
theorem exact_boundary (e r amount n) (ha : 20_000_000_000 ≤ amount) (hn : 200 ≤ n) :
    screen .ordinary e r ⟨leastUnits e r, amount, n⟩ = .verificationAndFiling ∧
    screen .ordinary e r ⟨leastUnits e r - 1, amount, n⟩ ≠ .verificationAndFiling := by
  have hp : 0 < absoluteFloor e := by unfold absoluteFloor; omega
  simp [filing_iff, ha, hn, leastUnits]
  omega

/-- 将字面规则与“含本数”的反事实建议放在同一组绝对下限下比较。 -/
def inclusiveComparison (e minimum : Nat) (t : Totals) : Bool :=
  decide (minimum ≤ t.units) && ordinaryFloors e t

theorem equality_changes_result_iff (e minimum t) :
    inclusiveComparison e minimum t = true ∧
      screen .ordinary e (.openEnd minimum) t ≠ .verificationAndFiling ↔
    t.units = minimum ∧ absoluteFloor e ≤ minimum ∧
      20_000_000_000 ≤ t.amountFen ∧ 200 ≤ t.holders := by
  simp [inclusiveComparison, filing_iff, ordinaryFloors, leastUnits, relativeFloor]
  omega

theorem below_absolute_floor (e minimum) (h : minimum < absoluteFloor e) :
    Interpretation.EquivalentOn (fun t : Totals => ordinaryFloors e t = true)
      (fun t => inclusiveComparison e minimum t = true)
      (fun t => screen .ordinary e (.openEnd minimum) t = .verificationAndFiling) := by
  intro t ht
  simp [ordinaryFloors] at ht
  simp [inclusiveComparison, ordinaryFloors, filing_iff, leastUnits, relativeFloor]
  omega

theorem open_end_witness :
    Interpretation.DisagreeOn (fun t : Totals => ordinaryFloors 0 t = true)
      (fun t => inclusiveComparison 0 200_000_000 t = true)
      (fun t => screen .ordinary 0 (.openEnd 200_000_000) t = .verificationAndFiling) := by
  exact ⟨⟨200_000_000, 20_000_000_000, 200⟩, rfl, Or.inl ⟨rfl, by decide⟩⟩

/-- 第 59 条独立检查募集期间的每笔款项。标记记录是否进入专门账户、
是否在募集行为结束前被动用。它并不规定份额门槛。 -/
structure Receipt where
  dedicatedAccount : Bool
  usedBeforeClose : Bool

def safeguarded (receipts : List Receipt) : Bool :=
  receipts.all fun r => r.dedicatedAccount && !r.usedBeforeClose

theorem safeguard_violation_iff (receipts : List Receipt) :
    safeguarded receipts = false ↔
      ∃ r ∈ receipts, r.dedicatedAccount = false ∨ r.usedBeforeClose = true := by
  simp [safeguarded]
  grind

theorem safeguard_batches (xs ys : List Receipt) :
    safeguarded (xs ++ ys) = (safeguarded xs && safeguarded ys) := by
  simp [safeguarded]

/-- 办法第 12 条第 1 款提及的第 59 条在 2012 年修订本中是募集条件。
按 2015 年修正本同号条检查专户与禁用，会遗漏开放式基金恰等最低份额的情形。 -/
theorem citation_mismatch :
    ordinaryFloors 0 ⟨200_000_000, 20_000_000_000, 200⟩ = true ∧
    safeguarded [⟨true, false⟩] = true ∧
    law58 (.openEnd 200_000_000) ⟨200_000_000, 20_000_000_000, 200⟩ = false := by decide

/-- 在仅缺附加下限时，若将办法中的全部条件纳入失败责任判断，
与仅按法律第 58 条明列条件判断会产生的分歧。后者是下文计算采用的分支。 -/
def broaderFailure (o : Outcome) : Prop :=
  o = .statutoryFailure ∨ o = .additionalFloorMissed

theorem liability_scope_iff (o) :
    broaderFailure o ∧ o ≠ .statutoryFailure ↔ o = .additionalFloorMissed := by
  cases o <;> simp [broaderFailure]

theorem liability_scope_witness :
    Interpretation.DisagreeOn (fun t : Totals => 200 ≤ t.holders ∧ 0 < t.amountFen)
      (fun t => broaderFailure (screen .ordinary 0 (.openEnd 199_999_999) t))
      (fun t => screen .ordinary 0 (.openEnd 199_999_999) t = .statutoryFailure) := by
  exact ⟨⟨200_000_000, 19_999_999_999, 200⟩, by decide, Or.inl ⟨Or.inr rfl, by decide⟩⟩

/-- 第 60 条第 2 款。仅记录第 58 条失败触发的责任。
paid 和 interest 是该投资人实缴额与已核定的同期存款利息。
None 不排除另有责任，亦不表示返还额等于零。 -/
structure Liability where
  fromOwnProperty : Nat
  investorRefund : Nat
  daysAfterClose : Nat
  deriving DecidableEq

def statutoryLiability (o : Outcome) (debts costs paid interest : Nat) : Option Liability :=
  if o = .statutoryFailure then some ⟨debts + costs, paid + interest, 30⟩ else none

theorem liability_iff (mode e r t debts costs paid interest a) :
    statutoryLiability (screen mode e r t) debts costs paid interest = some a ↔
      mode = .ordinary ∧ (t.units < relativeFloor r ∨ t.holders < 200) ∧
      a = ⟨debts + costs, paid + interest, 30⟩ := by
  simp [statutoryLiability, failure_iff, and_assoc, eq_comm (a := a)]

theorem no_statutory_output_iff (o debts costs paid interest) :
    statutoryLiability o debts costs paid interest = none ↔ o ≠ .statutoryFailure := by
  cases o <;> simp [statutoryLiability]

theorem no_netting (d c p i additional) :
    statutoryLiability .statutoryFailure (d + additional) c p i =
      some ⟨d + c + additional, p + i, 30⟩ := by
  simp [statutoryLiability, Nat.add_right_comm]

example : safeguarded [] = true := by decide
example : safeguarded [⟨true, false⟩, ⟨true, true⟩] = false := by decide
example : safeguarded [⟨false, false⟩] = false := by decide

private def edge : Totals := ⟨200_000_000, 20_000_000_000, 200⟩

example : screen .ordinary 0 (.closedEnd 250_000_000) edge = .verificationAndFiling := by decide
example : screen .ordinary 0 (.closedEnd 250_000_001) edge = .statutoryFailure := by decide
example : screen .ordinary 0 (.openEnd 200_000_000) edge = .statutoryFailure := by decide
example : screen .ordinary 0 (.openEnd 199_999_999) edge = .verificationAndFiling := by decide
example : screen .ordinary 0 (.openEnd 199_999_999) {edge with holders := 199} =
    .statutoryFailure := by decide
example : screen .ordinary 0 (.openEnd 199_999_999) {edge with amountFen := 19_999_999_999} =
    .additionalFloorMissed := by decide
example : screen .ordinary 0 (.openEnd 1) ⟨199_999_999, 20_000_000_000, 200⟩ =
    .additionalFloorMissed := by decide
example : screen .ordinary 99 (.openEnd 20_000_000_000) ⟨20_000_000_001, 20_000_000_001, 200⟩ =
    .verificationAndFiling := by decide
example : screen .ordinary 0 (.openEnd 1) ⟨0, 0, 0⟩ = .statutoryFailure := by decide
example : screen .sponsorInitiated 0 (.openEnd 1) ⟨10_000_000, 1_000_000_000, 3⟩ =
    .verifyRegime := by decide
example : screen .review 0 (.openEnd 1) edge = .verifyRegime := by decide
example : statutoryLiability .additionalFloorMissed 10 20 100 2 = none := by decide
example : statutoryLiability .statutoryFailure 10 20 100 2 = some ⟨30, 102, 30⟩ := by decide
example : statutoryLiability .statutoryFailure 0 0 0 0 = some ⟨0, 0, 30⟩ := by decide

end CnLaw.Semantics.SecuritiesFunds.PublicOffering
