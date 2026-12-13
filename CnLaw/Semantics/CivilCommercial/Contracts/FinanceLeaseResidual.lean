import Std

/-!
# 融资租赁物收回后的价值返还与不能返还时的合理补偿

依据：《中华人民共和国民法典》第758条第1、2款。
2020年5月28日通过，2021年1月1日起施行。

金额采用非负整数分。已支付大部分租金、无力支付剩余租金、
解除及收回的因果关系、其他费用的合法范围、租赁物价值，
均以外部依法核定的事实为输入。

仅评价第758条的请求权，不代替合同解除合法性审查，
不推定所有权已经转移，不预设合理补偿金额。
-/

namespace CnLaw.Semantics.FinanceLeaseResidual

/-- 约定的租期届满归属，而非当前所有权。 -/
inductive EndOwnership where
  | lessee
  | lessor
  | undetermined
  deriving DecidableEq, Repr

/--
第758条的事实输入。
布尔值 true 表示相应事实已经确认；
false 表示未确认成立，不区分反证与证据不足。
金额字段均为已经核定的非负整数分。
-/
structure Case where
  endOwner : EndOwnership
  mostRentPaid : Bool := false
  unableToPayRemaining : Bool := false
  terminatedBecauseUnable : Bool := false
  recoveredFollowingTermination : Bool := false
  unpaidRent : Nat := 0
  otherFees : Nat := 0
  recoveredValue : Nat := 0
  cannotReturn : Bool := false
  damageCaused : Bool := false
  lossCaused : Bool := false
  accessionCaused : Bool := false
  mixingCaused : Bool := false
  deriving Repr

/-- 欠付租金与依法核定的其他费用之和。 -/
def debt (c : Case) : Nat :=
  c.unpaidRent + c.otherFees

/--
第758条第1款的非金额要件。
terminatedBecauseUnable 表示出租人因此解除合同；
recoveredFollowingTermination 表示出租人据此实际收回租赁物。
-/
def RefundGate (c : Case) : Prop :=
  c.endOwner = .lessee ∧
  c.mostRentPaid = true ∧
  c.unableToPayRemaining = true ∧
  c.terminatedBecauseUnable = true ∧
  c.recoveredFollowingTermination = true

/-- 第758条第1款的返还请求权要件。 -/
def RefundRight (c : Case) : Prop :=
  RefundGate c ∧ debt c < c.recoveredValue

instance (c : Case) : Decidable (RefundRight c) := by
  unfold RefundRight RefundGate
  infer_instance

/--
相应返还的正差额模型。
some 表示已满足本款请求权要件及其相应金额；
none 表示本款请求权未获确认，并非实际返还零元。
-/
def refund (c : Case) : Option Nat :=
  if RefundRight c then
    some (c.recoveredValue - debt c)
  else
    none

/-- 第758条第1款：请求金额与权利要件的充要关系。 -/
theorem refund_some_iff (c : Case) (amount : Nat) :
    refund c = some amount ↔
      RefundRight c ∧ c.recoveredValue - debt c = amount := by
  by_cases h : RefundRight c
  · simp [refund, h]
  · simp [refund, h]

/-- 第758条第1款：未确认返还请求权的完整边界。 -/
theorem refund_none_iff (c : Case) :
    refund c = none ↔ ¬ RefundRight c := by
  by_cases h : RefundRight c <;> simp [refund, h]

/-- 第758条第1款：全部法定要件与存在返还金额的充要关系。 -/
theorem refund_available_iff (c : Case) :
    (∃ amount : Nat, refund c = some amount) ↔
      c.endOwner = .lessee ∧
      c.mostRentPaid = true ∧
      c.unableToPayRemaining = true ∧
      c.terminatedBecauseUnable = true ∧
      c.recoveredFollowingTermination = true ∧
      c.unpaidRent + c.otherFees < c.recoveredValue := by
  constructor
  · rintro ⟨amount, h⟩
    have hr := ((refund_some_iff c amount).mp h).1
    simpa [RefundRight, RefundGate, debt, and_assoc] using hr
  · intro h
    have hr : RefundRight c := by
      simpa [RefundRight, RefundGate, debt, and_assoc] using h
    exact ⟨c.recoveredValue - debt c,
      (refund_some_iff c _).mpr ⟨hr, rfl⟩⟩

/-- 第758条第1款：返还金额严格为正，且与全部扣除项精确平衡。 -/
theorem refund_positive_and_balanced
    (c : Case) (amount : Nat)
    (h : refund c = some amount) :
    0 < amount ∧
      amount + c.unpaidRent + c.otherFees = c.recoveredValue := by
  have hr := (refund_some_iff c amount).mp h
  have hlt : debt c < c.recoveredValue := hr.1.2
  have heq : c.recoveredValue - debt c = amount := hr.2
  unfold debt at hlt heq
  omega

/-- 第758条第1款：价值不超过欠租与其他费用时不触发。 -/
theorem refund_at_or_below_debt (c : Case)
    (h : c.recoveredValue ≤ debt c) :
    refund c = none := by
  apply (refund_none_iff c).mpr
  intro hr
  have hlt : debt c < c.recoveredValue := hr.2
  omega

/-- 第758条第1款：等值不满足严格超过条件。 -/
theorem refund_at_equality (c : Case)
    (h : c.recoveredValue = debt c) :
    refund c = none := by
  apply refund_at_or_below_debt
  omega

/-- 第758条第1款：其他要件成立，超过一分即产生一分返还请求。 -/
theorem refund_one_cent_above (c : Case)
    (hg : RefundGate c)
    (hv : c.recoveredValue = debt c + 1) :
    refund c = some 1 := by
  apply (refund_some_iff c 1).mpr
  constructor
  · exact ⟨hg, by omega⟩
  · omega

/-- 第758条第1款：其他任何非金额要件缺失均不能仅凭正差额触发。 -/
theorem refund_missing_gate (c : Case)
    (h : ¬ RefundGate c) :
    refund c = none := by
  exact (refund_none_iff c).mpr (fun hr => h hr.1)

/--
第758条第2款：四种法定原因可分别成立或共同成立。
每个 Caused 字段均表示对应原因与不能返还之间的因果关系，
而不只是发生了相关事件。
-/
def StatutoryReturnCause (c : Case) : Prop :=
  c.damageCaused = true ∨
  c.lossCaused = true ∨
  c.accessionCaused = true ∨
  c.mixingCaused = true

/-- 第758条第2款的合理补偿请求权要件。 -/
def CompensationRight (c : Case) : Prop :=
  c.endOwner = .lessor ∧
  c.cannotReturn = true ∧
  StatutoryReturnCause c

instance (c : Case) : Decidable (CompensationRight c) := by
  unfold CompensationRight StatutoryReturnCause
  infer_instance

/--
出租人是否具备本款合理补偿请求权。
不计算具体补偿额，不复用第1款的差额公式。
-/
def compensationClaim (c : Case) : Bool :=
  decide (CompensationRight c)

/-- 第758条第2款：归属约定、不能返还与四类原因的完整要件。 -/
theorem compensation_iff (c : Case) :
    compensationClaim c = true ↔
      c.endOwner = .lessor ∧
      c.cannotReturn = true ∧
      (c.damageCaused = true ∨
       c.lossCaused = true ∨
       c.accessionCaused = true ∨
       c.mixingCaused = true) := by
  simp [compensationClaim, CompensationRight, StatutoryReturnCause]

/-- 第758条第2款：任一法定原因足以满足原因要件。 -/
theorem compensation_each_cause (c : Case)
    (ho : c.endOwner = .lessor)
    (hi : c.cannotReturn = true) :
    (c.damageCaused = true → compensationClaim c = true) ∧
    (c.lossCaused = true → compensationClaim c = true) ∧
    (c.accessionCaused = true → compensationClaim c = true) ∧
    (c.mixingCaused = true → compensationClaim c = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    exact (compensation_iff c).mpr ⟨ho, hi, Or.inl h⟩
  · intro h
    exact (compensation_iff c).mpr ⟨ho, hi, Or.inr (Or.inl h)⟩
  · intro h
    exact (compensation_iff c).mpr
      ⟨ho, hi, Or.inr (Or.inr (Or.inl h))⟩
  · intro h
    exact (compensation_iff c).mpr
      ⟨ho, hi, Or.inr (Or.inr (Or.inr h))⟩

/-- 第758条第2款：不能返还未获确认时，本款请求权未获确认。 -/
theorem compensation_return_not_impossible (c : Case)
    (h : c.cannotReturn = false) :
    compensationClaim c = false := by
  simp [compensationClaim, CompensationRight, h]

/-- 第758条第2款：缺少法定因果关系时不得仅凭不能返还触发。 -/
theorem compensation_missing_cause (c : Case)
    (hd : c.damageCaused = false)
    (hl : c.lossCaused = false)
    (ha : c.accessionCaused = false)
    (hm : c.mixingCaused = false) :
    compensationClaim c = false := by
  simp [compensationClaim, CompensationRight,
    StatutoryReturnCause, hd, hl, ha, hm]

/-- 第758条第2款：归出租人所有的约定不可省略。 -/
theorem compensation_wrong_owner (c : Case)
    (h : c.endOwner ≠ .lessor) :
    compensationClaim c = false := by
  simp [compensationClaim, CompensationRight, h]

/-- 第758条第2款：合理补偿资格不取决于第1款金额字段。 -/
theorem compensation_amount_independent
    (c : Case) (rent fees value : Nat) :
    compensationClaim
      { c with unpaidRent := rent, otherFees := fees, recoveredValue := value } =
      compensationClaim c := by
  rfl

/-- 第758条两款：同一归属约定下，两种特定请求权不能同时成立。 -/
theorem rights_disjoint (c : Case) (amount : Nat)
    (h : refund c = some amount) :
    compensationClaim c = false := by
  have hr := (refund_some_iff c amount).mp h
  have ho : c.endOwner = .lessee := hr.1.1.1
  apply compensation_wrong_owner
  rw [ho]
  decide

/-! ## 边界与反例 -/

private def refundFixture : Case where
  endOwner := .lessee
  mostRentPaid := true
  unableToPayRemaining := true
  terminatedBecauseUnable := true
  recoveredFollowingTermination := true
  unpaidRent := 10000
  otherFees := 500
  recoveredValue := 10500

-- 等值：不能将严格超过放宽为大于等于。
example : refund refundFixture = none := by decide

-- 超过一分：恰好产生一分返还请求。
example :
    refund { refundFixture with recoveredValue := 10501 } =
      some 1 := by decide

-- 低于总欠款一分：虽然价值超过欠租，仍不触发。
example :
    refund { refundFixture with recoveredValue := 10499 } =
      none := by decide

-- 其他费用改变严格比较的结果。
example :
    refund { refundFixture with otherFees := 499 } =
      some 1 := by decide

-- 正差额不能替代已支付大部分租金。
example :
    refund { refundFixture with recoveredValue := 10501, mostRentPaid := false } =
      none := by decide

-- 单纯欠租不能替代无力支付。
example :
    refund { refundFixture with recoveredValue := 10501, unableToPayRemaining := false } =
      none := by decide

-- 收回不能替代因此解除合同。
example :
    refund { refundFixture with recoveredValue := 10501, terminatedBecauseUnable := false } =
      none := by decide

-- 解除不能替代实际收回。
example :
    refund { refundFixture with recoveredValue := 10501, recoveredFollowingTermination := false } =
      none := by decide

-- 未确定归属约定，不自动进入任一请求权路径。
example :
    refund { refundFixture with endOwner := .undetermined, recoveredValue := 10501 } =
      none := by decide

example :
    refund { refundFixture with endOwner := .lessor, recoveredValue := 10501 } =
      none := by decide

private def compensationFixture : Case where
  endOwner := .lessor
  cannotReturn := true

-- 四类原因分别足够，无须同时成立。
example :
    compensationClaim { compensationFixture with damageCaused := true } =
      true := by decide

example :
    compensationClaim { compensationFixture with lossCaused := true } =
      true := by decide

example :
    compensationClaim { compensationFixture with accessionCaused := true } =
      true := by decide

example :
    compensationClaim { compensationFixture with mixingCaused := true } =
      true := by decide

-- 多种原因共同成立不排除请求权。
example :
    compensationClaim { compensationFixture with damageCaused := true, mixingCaused := true } =
      true := by decide

-- 不能返还但无已确认法定原因。
example : compensationClaim compensationFixture = false := by decide

-- 不能返还这一结果未获确认。
example :
    compensationClaim { compensationFixture with cannotReturn := false, damageCaused := true } =
      false := by decide

-- 承租人归属约定不能代替出租人归属约定。
example :
    compensationClaim { compensationFixture with endOwner := .lessee, lossCaused := true } =
      false := by decide

example :
    compensationClaim { compensationFixture with endOwner := .undetermined, lossCaused := true } =
      false := by decide

end CnLaw.Semantics.FinanceLeaseResidual
