import Std

/-!
# 民法典第929—930条：委托合同双方的损失赔偿

法源：《中华人民共和国民法典》，2020年5月28日通过，
2021年1月1日起施行，第929条两款及第930条。
官方全文：https://www.court.gov.cn/zixun/xiangqing/233181.html
库内语料：corpus/civil_code_contracts.md。

相关规范：《最高人民法院关于适用〈中华人民共和国民法典〉
合同编通则若干问题的解释》，法释〔2023〕13号，
2023年12月5日起施行，第63条。
https://www.court.gov.cn/zixun/xiangqing/419382.html

分别核验：
1. 第929条第1款：有偿与无偿委托的不同过错门槛；
2. 第929条第2款：超越权限造成委托人损失；
3. 第930条：受托人处理委托事务时，因不可归责于自己的
   事由受到损失，向委托人请求赔偿。

适用域：委托合同关系及相关事实已经依法查明。
布尔值 false 表示对应事实已经否定，不表示缺证。
过错程度、权限范围、因果关系及可归责性均由外部核定。

金额以整数分表示，每个输入对应一项已经识别的损失。
同一项委托人损失即使同时符合两款，也不重复计算。
输出为本条路径下确认的损失金额，不是最终裁判金额。
零金额或负金额不产生正额赔偿请求。

不自动推定过错、因果关系或不可归责性；
不将不可归责于受托人等同于委托人存在过错；
不自动抵销双方请求，不判断第三人责任。
一般损害赔偿范围、减损、过失相抵等另行核定。
-/

namespace CnLaw.Semantics.MandateLoss

/-- 委托合同的有偿与无偿性质。 -/
inductive MandateKind where
  | paid
  | gratuitous
  deriving Repr, DecidableEq

/-- 第929条第1款作用域内已经核定的过错程度。 -/
inductive FaultDegree where
  | none
  | ordinary
  | gross
  | intentional
  deriving Repr, DecidableEq

/-- 委托人向受托人请求赔偿的单项损失事实。 -/
structure PrincipalLoss where
  kind : MandateKind
  agentFault : FaultDegree
  faultCausedLoss : Bool
  exceededAuthority : Bool
  excessCausedLoss : Bool
  lossCents : Int
  deriving Repr, DecidableEq

/-- 受托人向委托人请求赔偿的单项损失事实。
    不可归责与该事由致损分别核定。 -/
structure AgentLoss where
  handlingMandate : Bool
  causeNotAttributableToAgent : Bool
  eventCausedLoss : Bool
  lossCents : Int
  deriving Repr, DecidableEq

/-- 有偿委托包括普通、重大过失及故意；
    无偿委托限于重大过失或者故意。 -/
def faultQualifies : MandateKind → FaultDegree → Bool
  | _, .none => false
  | .paid, .ordinary => true
  | .gratuitous, .ordinary => false
  | _, .gross => true
  | _, .intentional => true

/-- 第929条第1款的过错及致损基础。 -/
def faultBasis (c : PrincipalLoss) : Bool :=
  faultQualifies c.kind c.agentFault && c.faultCausedLoss

/-- 第929条第2款独立的越权致损基础。
    不重复引入第1款的过错程度门槛。 -/
def excessBasis (c : PrincipalLoss) : Bool :=
  c.exceededAuthority && c.excessCausedLoss

/-- 委托人赔偿请求：存在正额损失且至少一条路径成立。 -/
def principalEligible (c : PrincipalLoss) : Bool :=
  decide (0 < c.lossCents) && (faultBasis c || excessBasis c)

/-- 受托人赔偿请求：处理委托事务、不可归责事由及其
    致损关系均已确认，并存在正额损失。 -/
def agentEligible (c : AgentLoss) : Bool :=
  decide (0 < c.lossCents) &&
    c.handlingMandate &&
    c.causeNotAttributableToAgent &&
    c.eventCausedLoss

/-- 第929条下同一损失仅计算一次。 -/
def principalClaimCents (c : PrincipalLoss) : Int :=
  if principalEligible c then c.lossCents else 0

/-- 第930条下受托人的独立损失请求金额。 -/
def agentClaimCents (c : AgentLoss) : Int :=
  if agentEligible c then c.lossCents else 0

/-- 两方向并列输出，既不合并也不自动抵销。 -/
def evaluate (p : PrincipalLoss) (a : AgentLoss) : Int × Int :=
  (principalClaimCents p, agentClaimCents a)

-- ============================================================
-- 一、第929条第1款：过错门槛
-- ============================================================

/-- 完整刻画有偿与无偿委托的过错门槛。 -/
theorem fault_qualifies_iff (k : MandateKind) (f : FaultDegree) :
    faultQualifies k f = true ↔
      (k = .paid ∧ f = .ordinary) ∨
      f = .gross ∨ f = .intentional := by
  cases k <;> cases f <;> decide

theorem paid_fault_iff (f : FaultDegree) :
    faultQualifies .paid f = true ↔ f ≠ .none := by
  cases f <;> decide

theorem gratuitous_fault_iff (f : FaultDegree) :
    faultQualifies .gratuitous f = true ↔
      f = .gross ∨ f = .intentional := by
  cases f <;> decide

/-- 过错达到门槛并不能代替过错致损因果关系。 -/
theorem fault_basis_iff (c : PrincipalLoss) :
    faultBasis c = true ↔
      ((c.kind = .paid ∧ c.agentFault = .ordinary) ∨
        c.agentFault = .gross ∨ c.agentFault = .intentional) ∧
      c.faultCausedLoss = true := by
  simp [faultBasis, Bool.and_eq_true, fault_qualifies_iff]

theorem fault_without_causation (c : PrincipalLoss)
    (h : c.faultCausedLoss = false) :
    faultBasis c = false := by
  simp [faultBasis, h]

-- ============================================================
-- 二、第929条第2款：独立越权路径
-- ============================================================

theorem excess_basis_iff (c : PrincipalLoss) :
    excessBasis c = true ↔
      c.exceededAuthority = true ∧ c.excessCausedLoss = true := by
  simp [excessBasis, Bool.and_eq_true]

/-- 越权路径不受合同有偿性及第1款过错程度变化影响。 -/
theorem excess_independent_of_fault_threshold
    (c : PrincipalLoss) (k : MandateKind)
    (f : FaultDegree) (causal : Bool) :
    excessBasis
      { c with kind := k, agentFault := f, faultCausedLoss := causal } =
      excessBasis c := by
  rfl

/-- 第1款路径不由越权及越权致损事实决定。 -/
theorem fault_independent_of_excess
    (c : PrincipalLoss) (exceeded causal : Bool) :
    faultBasis
      { c with exceededAuthority := exceeded, excessCausedLoss := causal } =
      faultBasis c := by
  rfl

theorem excess_without_causation (c : PrincipalLoss)
    (h : c.excessCausedLoss = false) :
    excessBasis c = false := by
  simp [excessBasis, h]

theorem no_excess_no_excess_basis (c : PrincipalLoss)
    (h : c.exceededAuthority = false) :
    excessBasis c = false := by
  simp [excessBasis, h]

-- ============================================================
-- 三、第929条两款的完整请求资格及金额
-- ============================================================

/-- 第929条代表定理：正额损失与两款独立致损路径的
    完整充要条件。 -/
theorem article929_iff (c : PrincipalLoss) :
    principalEligible c = true ↔
      0 < c.lossCents ∧
      ((((c.kind = .paid ∧ c.agentFault = .ordinary) ∨
          c.agentFault = .gross ∨ c.agentFault = .intentional) ∧
        c.faultCausedLoss = true) ∨
       (c.exceededAuthority = true ∧ c.excessCausedLoss = true)) := by
  simp [principalEligible, Bool.and_eq_true, Bool.or_eq_true,
    fault_basis_iff, excess_basis_iff]

/-- 任一路径成立且有正额损失，即确认该项损失金额。 -/
theorem principal_amount_when_eligible (c : PrincipalLoss)
    (h : principalEligible c = true) :
    principalClaimCents c = c.lossCents := by
  simp [principalClaimCents, h]

theorem principal_amount_when_ineligible (c : PrincipalLoss)
    (h : principalEligible c = false) :
    principalClaimCents c = 0 := by
  simp [principalClaimCents, h]

/-- 在另一路径任意取值时，越权致损仍足以确认请求。 -/
theorem causal_excess_sufficient (c : PrincipalLoss)
    (hl : 0 < c.lossCents)
    (he : c.exceededAuthority = true)
    (hc : c.excessCausedLoss = true) :
    principalClaimCents c = c.lossCents := by
  simp [principalClaimCents, principalEligible, excessBasis,
    hl, he, hc]

/-- 在越权路径任意取值时，符合第1款也足以确认请求。 -/
theorem causal_qualifying_fault_sufficient (c : PrincipalLoss)
    (hl : 0 < c.lossCents)
    (hf : faultQualifies c.kind c.agentFault = true)
    (hc : c.faultCausedLoss = true) :
    principalClaimCents c = c.lossCents := by
  simp [principalClaimCents, principalEligible, faultBasis,
    hl, hf, hc]

/-- 同一项损失同时满足两款时不叠加赔偿金额。 -/
theorem overlapping_bases_no_double_count (c : PrincipalLoss)
    (hl : 0 < c.lossCents)
    (hf : faultBasis c = true)
    (he : excessBasis c = true) :
    principalClaimCents c = c.lossCents := by
  simp [principalClaimCents, principalEligible, hl, hf, he]

/-- 两条因果关系均不存在时，即使存在过错和越权，
    仍不能依第929条确认该项损失。 -/
theorem principal_no_causation_no_claim (c : PrincipalLoss)
    (hf : c.faultCausedLoss = false)
    (he : c.excessCausedLoss = false) :
    principalClaimCents c = 0 := by
  simp [principalClaimCents, principalEligible,
    faultBasis, excessBasis, hf, he]

/-- 零额及负额输入不产生正额请求。 -/
theorem principal_nonpositive_loss (c : PrincipalLoss)
    (h : c.lossCents ≤ 0) :
    principalClaimCents c = 0 := by
  have hn : ¬ 0 < c.lossCents := by omega
  simp [principalClaimCents, principalEligible, hn]

/-- 金额永不为负；对于合法非负损失，不超过输入金额。 -/
theorem principal_amount_bounds (c : PrincipalLoss) :
    0 ≤ principalClaimCents c ∧
      (0 ≤ c.lossCents → principalClaimCents c ≤ c.lossCents) := by
  by_cases h : principalEligible c = true
  · have hp : 0 < c.lossCents := ((article929_iff c).mp h).1
    rw [principal_amount_when_eligible c h]
    constructor
    · omega
    · intro _
      exact Int.le_refl _
  · simp [principalClaimCents, h]

-- ============================================================
-- 四、第930条：受托人的反向损失请求
-- ============================================================

/-- 第930条代表定理：四个要件缺一不可。
    不增加委托人有过错或者合同有偿的条件。 -/
theorem article930_iff (c : AgentLoss) :
    agentEligible c = true ↔
      0 < c.lossCents ∧
      c.handlingMandate = true ∧
      c.causeNotAttributableToAgent = true ∧
      c.eventCausedLoss = true := by
  simp [agentEligible, Bool.and_eq_true, and_assoc]

theorem agent_amount_when_eligible (c : AgentLoss)
    (h : agentEligible c = true) :
    agentClaimCents c = c.lossCents := by
  simp [agentClaimCents, h]

theorem agent_amount_when_ineligible (c : AgentLoss)
    (h : agentEligible c = false) :
    agentClaimCents c = 0 := by
  simp [agentClaimCents, h]

/-- 不可归责事由成立、发生损失且有因果关系时，
    不需要另行输入委托人的过错。 -/
theorem nonattributable_event_sufficient (c : AgentLoss)
    (hl : 0 < c.lossCents)
    (hh : c.handlingMandate = true)
    (hn : c.causeNotAttributableToAgent = true)
    (hc : c.eventCausedLoss = true) :
    agentClaimCents c = c.lossCents := by
  simp [agentClaimCents, agentEligible, hl, hh, hn, hc]

theorem agent_outside_handling_no_claim (c : AgentLoss)
    (h : c.handlingMandate = false) :
    agentClaimCents c = 0 := by
  simp [agentClaimCents, agentEligible, h]

theorem attributable_to_agent_no_claim (c : AgentLoss)
    (h : c.causeNotAttributableToAgent = false) :
    agentClaimCents c = 0 := by
  simp [agentClaimCents, agentEligible, h]

/-- 存在不可归责事由不等于该事由造成了损失。 -/
theorem agent_no_causation_no_claim (c : AgentLoss)
    (h : c.eventCausedLoss = false) :
    agentClaimCents c = 0 := by
  simp [agentClaimCents, agentEligible, h]

theorem agent_nonpositive_loss (c : AgentLoss)
    (h : c.lossCents ≤ 0) :
    agentClaimCents c = 0 := by
  have hn : ¬ 0 < c.lossCents := by omega
  simp [agentClaimCents, agentEligible, hn]

theorem agent_amount_bounds (c : AgentLoss) :
    0 ≤ agentClaimCents c ∧
      (0 ≤ c.lossCents → agentClaimCents c ≤ c.lossCents) := by
  by_cases h : agentEligible c = true
  · have hp : 0 < c.lossCents := ((article930_iff c).mp h).1
    rw [agent_amount_when_eligible c h]
    constructor
    · omega
    · intro _
      exact Int.le_refl _
  · simp [agentClaimCents, h]

-- ============================================================
-- 五、双方请求相互独立
-- ============================================================

theorem principal_independent_of_agent_loss
    (p : PrincipalLoss) (a b : AgentLoss) :
    (evaluate p a).1 = (evaluate p b).1 := by
  rfl

theorem agent_independent_of_principal_loss
    (p q : PrincipalLoss) (a : AgentLoss) :
    (evaluate p a).2 = (evaluate q a).2 := by
  rfl

/-- 两个请求均成立时，分别保留各自金额。 -/
theorem simultaneous_claims_not_offset
    (p : PrincipalLoss) (a : AgentLoss)
    (hp : principalEligible p = true)
    (ha : agentEligible a = true) :
    evaluate p a = (p.lossCents, a.lossCents) := by
  simp [evaluate, principalClaimCents, agentClaimCents, hp, ha]

-- ============================================================
-- 六、非空全称见证及边界反例
-- ============================================================

def ordinaryCase (k : MandateKind) (n : Int) : PrincipalLoss :=
  ⟨k, .ordinary, true, false, false, n⟩

def excessCase (k : MandateKind) (n : Int) : PrincipalLoss :=
  ⟨k, .none, false, true, true, n⟩

def reverseCase (n : Int) : AgentLoss :=
  ⟨true, true, true, n⟩

/-- 任意正额损失，仅改变有偿性质即切换普通
    过失路径；不借助越权。 -/
theorem ordinary_negligence_paid_switch (n : Int)
    (h : 0 < n) :
    principalClaimCents (ordinaryCase .paid n) = n ∧
    principalClaimCents (ordinaryCase .gratuitous n) = 0 := by
  simp [ordinaryCase, principalClaimCents, principalEligible,
    faultBasis, excessBasis, faultQualifies, h]

/-- 对任意正额损失和委托性质，重大过失与故意
    在具备因果关系时均通过第1款门槛。 -/
theorem serious_fault_both_contract_kinds
    (k : MandateKind) (n : Int) (h : 0 < n) :
    principalClaimCents
      { ordinaryCase k n with agentFault := .gross } = n ∧
    principalClaimCents
      { ordinaryCase k n with agentFault := .intentional } = n := by
  cases k <;>
    simp [ordinaryCase, principalClaimCents, principalEligible,
      faultBasis, excessBasis, faultQualifies, h]

/-- 第2款独立路径的非空见证：
    无第1款过错时，越权致损仍产生请求。 -/
theorem excess_without_fault_witness
    (k : MandateKind) (n : Int) (h : 0 < n) :
    faultBasis (excessCase k n) = false ∧
    excessBasis (excessCase k n) = true ∧
    principalClaimCents (excessCase k n) = n := by
  cases k <;>
    simp [excessCase, faultBasis, excessBasis, faultQualifies,
      principalClaimCents, principalEligible, h]

/-- 存在越权但该行为没有造成损失的反例族。 -/
theorem excess_noncausal_counterexample
    (k : MandateKind) (n : Int) :
    principalClaimCents
      { excessCase k n with excessCausedLoss := false } = 0 := by
  cases k <;>
    simp [excessCase, principalClaimCents, principalEligible,
      faultBasis, excessBasis, faultQualifies]

/-- 第930条非空见证及单因素边界：
    正常成立、事由可归责、无因果、不在处理事务中。 -/
theorem reverse_claim_single_factor_boundaries
    (n : Int) (h : 0 < n) :
    agentClaimCents (reverseCase n) = n ∧
    agentClaimCents
      { reverseCase n with causeNotAttributableToAgent := false } = 0 ∧
    agentClaimCents
      { reverseCase n with eventCausedLoss := false } = 0 ∧
    agentClaimCents
      { reverseCase n with handlingMandate := false } = 0 := by
  simp [reverseCase, agentClaimCents, agentEligible, h]

/-- 两方向同时成立的非空全称见证。
    两项损失属于不同主体及各自的致损事由。 -/
theorem simultaneous_positive_claims_witness
    (n m : Int) (hn : 0 < n) (hm : 0 < m) :
    evaluate (excessCase .gratuitous n) (reverseCase m) = (n, m) := by
  simp [evaluate, excessCase, reverseCase,
    principalClaimCents, principalEligible, faultBasis,
    excessBasis, faultQualifies, agentClaimCents, agentEligible,
    hn, hm]

/-- 金额临界点：负一分、零分、一分。 -/
theorem principal_cent_boundaries (k : MandateKind) :
    principalClaimCents (excessCase k (-1)) = 0 ∧
    principalClaimCents (excessCase k 0) = 0 ∧
    principalClaimCents (excessCase k 1) = 1 := by
  cases k <;> decide

theorem agent_cent_boundaries :
    agentClaimCents (reverseCase (-1)) = 0 ∧
    agentClaimCents (reverseCase 0) = 0 ∧
    agentClaimCents (reverseCase 1) = 1 := by
  decide

end CnLaw.Semantics.MandateLoss
