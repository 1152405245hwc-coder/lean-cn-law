import Std

/-!
# CustodyClaims — 民法典第896条

法源：
* 《中华人民共和国民法典》第896条，两款。
  2020-05-28通过，2021-01-01施行。
  https://www.court.gov.cn/zixun/xiangqing/233181.html
* 第899、900、903条：一般返还义务及留置权背景。
* 《中华人民共和国民事诉讼法》2023年修正，第103—106条。
* 民事诉讼法司法解释2022年修正，第154—156、165—168条。
* 民事执行中查封、扣押、冻结财产的规定2020年修正。

本模块分别处理：
1. 第三人主张权利对返还义务的影响。
2. 依法采取保全或执行措施的法定例外。
3. 相关诉讼或扣押申请触发的及时通知义务。

不裁判第三人实体权利归属，不自行认定司法措施违法，
不推定返还义务提前到期，不将例外解释为债务消灭。
-/

namespace CnLaw.Semantics.CustodyClaims

/-- 针对同一保管物、同一评价时点的程序措施状态。
ineffective 指已经依法确认不具有当前适用效力，
包括依法解除、失效或者不涉及本保管物的措施。
存在事实或法律争议时使用 unresolved。 -/
inductive MeasureState where
  | absent
  | pending
  | ineffective
  | effective
  | unresolved
  deriving DecidableEq, Repr

/-- 第896条第1款的局部规范效果。
preserved 不表示无条件立即返还。
exception 不表示返还债务消灭。
outside 不表示其他法律规则允许返还。 -/
inductive ReturnEffect where
  | outside
  | preserved
  | exception
  | review
  deriving DecidableEq, Repr

/-- 不考虑第三人主张这一抗辩时，
一般返还义务的当前履行条件是否成立。
由第899、900、903条及其他适用规范独立认定。 -/
inductive ReturnBasis where
  | due
  | notEstablished
  | unresolved
  deriving DecidableEq, Repr

/-- 当前返还义务的局部评价结果。 -/
inductive PresentReturn where
  | outside
  | required
  | notEstablished
  | exception
  | review
  deriving DecidableEq, Repr

/-- 第896条第1款。

claim 表示第三人针对保管物的权利主张已经认定。
effective 表示依法采取、当前有效且适用于该保管物
的保全或执行措施。

单纯申请、尚未采取的措施以及已确认失效的措施，
均不构成本款法定例外。 -/
def returnEffect
    (claim : Bool)
    (preservation execution : MeasureState) :
    ReturnEffect :=
  if claim then
    if preservation == .effective ||
        execution == .effective then
      .exception
    else if preservation == .unresolved ||
        execution == .unresolved then
      .review
    else
      .preserved
  else
    .outside

/-- 第896条第2款。
诉讼限于本条语境下第三人对保管人提起的相关诉讼。
application 指第三人针对该保管物提出的扣押申请。
布尔值表示相应触发事实是否已经认定。

本函数只评价通知义务的触发，
不认定实际通知是否及时。 -/
def noticeRequired
    (suit application : Bool) : Bool :=
  suit || application

/-- 并列输出返还义务影响和通知义务触发结果。
两个规范路径不互相吞并。 -/
def assess
    (claim : Bool)
    (preservation execution : MeasureState)
    (suit application : Bool) :
    ReturnEffect × Bool :=
  (returnEffect claim preservation execution,
   noticeRequired suit application)

/-- 不从第896条推导一般返还条件已经成立。
例外状态也不代表永久免除返还债务。 -/
def presentReturn
    (claim : Bool)
    (preservation execution : MeasureState)
    (base : ReturnBasis) : PresentReturn :=
  match returnEffect claim preservation execution with
  | .outside => .outside
  | .exception => .exception
  | .review => .review
  | .preserved =>
    match base with
    | .due => .required
    | .notEstablished => .notEstablished
    | .unresolved => .review

/-- 第1款：权利主张已认定，且不存在已认定有效
或者尚待认定的措施时，第三人主张不阻却返还义务。 -/
theorem return_preserved_iff
    (claim : Bool)
    (p e : MeasureState) :
    returnEffect claim p e = .preserved ↔
      claim = true ∧
      p ≠ .effective ∧
      e ≠ .effective ∧
      p ≠ .unresolved ∧
      e ≠ .unresolved := by
  cases claim <;> cases p <;> cases e <;> decide

/-- 第1款：依法采取有效保全或者有效执行，
任何一路均足以构成本款例外。 -/
theorem return_exception_iff
    (claim : Bool)
    (p e : MeasureState) :
    returnEffect claim p e = .exception ↔
      claim = true ∧
      (p = .effective ∨ e = .effective) := by
  cases claim <;> cases p <;> cases e <;> decide

/-- 未确认任何有效措施，但至少一路效力未定时，
保留复核状态，不将未知当作没有措施。 -/
theorem return_review_iff
    (claim : Bool)
    (p e : MeasureState) :
    returnEffect claim p e = .review ↔
      claim = true ∧
      p ≠ .effective ∧
      e ≠ .effective ∧
      (p = .unresolved ∨ e = .unresolved) := by
  cases claim <;> cases p <;> cases e <;> decide

/-- 未认定第三人主张时，不适用第1款主张规则。
不因此产生一般返还许可。 -/
theorem return_outside_iff
    (claim : Bool)
    (p e : MeasureState) :
    returnEffect claim p e = .outside ↔
      claim = false := by
  cases claim <;> cases p <;> cases e <;> decide

/-- 第2款：相关诉讼与扣押申请是独立的择一条件。 -/
theorem notice_iff
    (suit application : Bool) :
    noticeRequired suit application = true ↔
      suit = true ∨ application = true := by
  cases suit <;> cases application <;> decide

/-- 第896条代表定理：覆盖两款的独立规范路径，
而非仅对某一具体样例给出计算结果。 -/
theorem art896_rules
    (claim : Bool)
    (p e : MeasureState)
    (suit application : Bool) :
    (returnEffect claim p e = .preserved ↔
      claim = true ∧
      p ≠ .effective ∧
      e ≠ .effective ∧
      p ≠ .unresolved ∧
      e ≠ .unresolved) ∧
    (returnEffect claim p e = .exception ↔
      claim = true ∧
      (p = .effective ∨ e = .effective)) ∧
    (noticeRequired suit application = true ↔
      suit = true ∨ application = true) := by
  exact
    ⟨return_preserved_iff claim p e,
     return_exception_iff claim p e,
     notice_iff suit application⟩

/-- 在权利主张与措施状态固定时，
单独改变诉讼或扣押申请只改变通知义务，
不改变第1款返还义务影响。 -/
theorem procedures_independent
    (claim : Bool)
    (p e : MeasureState) :
    assess claim p e false false =
      (returnEffect claim p e, false) ∧
    assess claim p e true false =
      (returnEffect claim p e, true) ∧
    assess claim p e false true =
      (returnEffect claim p e, true) ∧
    assess claim p e true true =
      (returnEffect claim p e, true) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 返还条件成立与否不因第三人主张规则而改变。
措施例外、待复核和条款适用域外分别保留。 -/
theorem present_return_rules
    (claim : Bool)
    (p e : MeasureState)
    (base : ReturnBasis) :
    (returnEffect claim p e = .preserved →
      presentReturn claim p e .due = .required ∧
      presentReturn claim p e .notEstablished =
        .notEstablished ∧
      presentReturn claim p e .unresolved = .review) ∧
    (returnEffect claim p e = .exception →
      presentReturn claim p e base = .exception) ∧
    (returnEffect claim p e = .review →
      presentReturn claim p e base = .review) ∧
    (returnEffect claim p e = .outside →
      presentReturn claim p e base = .outside) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    simp [presentReturn, h]
  · intro h
    simp [presentReturn, h]
  · intro h
    simp [presentReturn, h]
  · intro h
    simp [presentReturn, h]

/-- 关键反例与非空见证。
包括单改措施状态、单改程序事件及未知状态。 -/
theorem boundary_witnesses :
    assess true .absent .absent false false =
      (.preserved, false) ∧
    assess true .absent .absent true false =
      (.preserved, true) ∧
    assess true .absent .absent false true =
      (.preserved, true) ∧
    assess true .pending .absent false true =
      (.preserved, true) ∧
    assess true .effective .absent false true =
      (.exception, true) ∧
    assess true .pending .effective false true =
      (.exception, true) ∧
    assess true .ineffective .absent false true =
      (.preserved, true) ∧
    assess true .unresolved .absent false true =
      (.review, true) ∧
    assess true .unresolved .effective false true =
      (.exception, true) ∧
    assess true .effective .absent false false =
      (.exception, false) ∧
    assess false .absent .absent true false =
      (.outside, true) ∧
    assess false .effective .absent false false =
      (.outside, false) ∧
    assess true .absent .absent true true =
      (.preserved, true) := by
  decide

/-- 一般返还条件的单变量反例：
不因第896条保留返还义务而推定即时履行。 -/
theorem baseline_witnesses :
    presentReturn true .absent .absent .due =
      .required ∧
    presentReturn true .absent .absent .notEstablished =
      .notEstablished ∧
    presentReturn true .absent .absent .unresolved =
      .review := by
  decide

end CnLaw.Semantics.CustodyClaims
