import Init

/-!
# 附义务的遗嘱继承和遗赠

依据民法典第1144条及继承编解释（一）第29条，
均自2021年1月1日起施行。

分别投影规范要件、法院裁量、实际取消及取消后的承接。
不判断遗嘱效力、事实真伪、遗产份额及请求竞合顺序。
-/

namespace CnLaw.Semantics.Succession.TestamentaryObligations

inductive Fact where
  | yes
  | no
  | pending
  | conflict
  deriving DecidableEq, Repr

-- 确定否定阻断合取；确定肯定满足析取。
-- 其余情形保留矛盾或待核状态。
def meet : Fact → Fact → Fact
  | .no, _ => .no
  | _, .no => .no
  | .conflict, _ => .conflict
  | _, .conflict => .conflict
  | .pending, _ => .pending
  | _, .pending => .pending
  | .yes, .yes => .yes

def join : Fact → Fact → Fact
  | .yes, _ => .yes
  | _, .yes => .yes
  | .conflict, _ => .conflict
  | _, .conflict => .conflict
  | .pending, _ => .pending
  | _, .pending => .pending
  | .no, .no => .no

def neg : Fact → Fact
  | .yes => .no
  | .no => .yes
  | .pending => .pending
  | .conflict => .conflict

theorem meet_yes_iff (a b : Fact) :
    meet a b = .yes ↔ a = .yes ∧ b = .yes := by
  cases a <;> cases b <;> decide

theorem join_yes_iff (a b : Fact) :
    join a b = .yes ↔ a = .yes ∨ b = .yes := by
  cases a <;> cases b <;> decide

theorem neg_yes_iff (a : Fact) :
    neg a = .yes ↔ a = .no := by
  cases a <;> decide

theorem meet_no_left (a : Fact) :
    meet .no a = .no := by
  cases a <;> rfl

theorem meet_no_right (a : Fact) :
    meet a .no = .no := by
  cases a <;> rfl

inductive TransferKind where
  | testamentaryInheritance
  | legacy
  | outside
  deriving DecidableEq, Repr

def inScope : TransferKind → Fact
  | .testamentaryInheritance => .yes
  | .legacy => .yes
  | .outside => .no

theorem scope_yes_iff (k : TransferKind) :
    inScope k = .yes ↔
      k = .testamentaryInheritance ∨ k = .legacy := by
  cases k <;> decide

inductive CourtOutcome where
  | notYetRuled
  | declined
  | cancelled
  | unknown
  | conflicting
  deriving DecidableEq, Repr

def courtCancelled : CourtOutcome → Fact
  | .notYetRuled => .no
  | .declined => .no
  | .cancelled => .yes
  | .unknown => .pending
  | .conflicting => .conflict

theorem court_yes_iff (o : CourtOutcome) :
    courtCancelled o = .yes ↔ o = .cancelled := by
  cases o <;> decide

/-- 四种身份分别核定，允许重叠，不推定相互等同。
    requested 指该主体就当前遗产部分提出取消请求。 -/
structure ClaimFacts where
  requested : Fact
  interested : Fact
  relevantOrg : Fact
  beneficiary : Fact
  otherHeir : Fact
  deriving Repr

/-- 每个实例针对同一原取得人、同一遗产部分及相关义务。
    claimant 以外部确定的主体标识索引请求和身份。
    court 仅记录该部分的实际法院裁判状态。 -/
structure CaseFacts where
  kind : TransferKind
  attached : Fact
  performable : Fact
  performed : Fact
  justified : Fact
  court : CourtOutcome
  claimant : Nat → ClaimFacts

/-- 第1144条第一句：原继承人或受遗赠人的履行义务。
    可履行性不作为本句额外的成立要件。 -/
def duty (c : CaseFacts) : Fact :=
  meet (inScope c.kind) c.attached

/-- 两条取消规则共有的附义务、未履行和无正当理由。 -/
def defaultWithoutReason (c : CaseFacts) : Fact :=
  meet (duty c)
    (meet (neg c.performed) (neg c.justified))

/-- 第1144条第二句的请求主体及其实际请求。 -/
def request1144 (c : CaseFacts) (p : Nat) : Fact :=
  let r := c.claimant p
  meet r.requested (join r.interested r.relevantOrg)

/-- 解释（一）第29条的请求主体及其实际请求。 -/
def request29 (c : CaseFacts) (p : Nat) : Fact :=
  let r := c.claimant p
  meet r.requested (join r.beneficiary r.otherHeir)

/-- 法典文本投影：满足法院可以取消的条件。
    不表示必须取消或已经取消。 -/
def mayCancel1144 (c : CaseFacts) (p : Nat) : Fact :=
  meet (defaultWithoutReason c) (request1144 c p)

/-- 司法解释文本投影：独立保留可履行性和请求主体。 -/
def mayCancel29 (c : CaseFacts) (p : Nat) : Fact :=
  meet (defaultWithoutReason c)
    (meet c.performable (request29 c p))

/-- 实际取消仅作用于当前附义务部分。
    裁判事实独立于取消条件，不据模型推翻实际裁判。 -/
def actualCancellation (c : CaseFacts) : Fact :=
  meet (duty c) (courtCancelled c.court)

/-- 第29条取消后的承接路径。
    仅评价同一请求人的规范路径，不决定多人之间的分配。 -/
def successorPath29 (c : CaseFacts) (p : Nat) : Fact :=
  meet (actualCancellation c) (mayCancel29 c p)

structure Continuation where
  performAsWilled : Fact
  acceptBurdenedEstate : Fact
  deriving Repr

/-- 承接义务和接受遗产绑定于同一请求人。
    输出是规范承接路径，不是实际履行或物权取得事实。 -/
def continuation29 (c : CaseFacts) (p : Nat) : Continuation :=
  let s := successorPath29 c p
  ⟨s, s⟩

theorem duty_iff (c : CaseFacts) :
    duty c = .yes ↔
      (c.kind = .testamentaryInheritance ∨ c.kind = .legacy) ∧
      c.attached = .yes := by
  simp only [duty, meet_yes_iff, scope_yes_iff]

theorem default_iff (c : CaseFacts) :
    defaultWithoutReason c = .yes ↔
      duty c = .yes ∧
      c.performed = .no ∧ c.justified = .no := by
  simp only [defaultWithoutReason, meet_yes_iff, neg_yes_iff]

theorem request1144_iff (c : CaseFacts) (p : Nat) :
    request1144 c p = .yes ↔
      (c.claimant p).requested = .yes ∧
      ((c.claimant p).interested = .yes ∨
       (c.claimant p).relevantOrg = .yes) := by
  simp only [request1144, meet_yes_iff, join_yes_iff]

theorem request29_iff (c : CaseFacts) (p : Nat) :
    request29 c p = .yes ↔
      (c.claimant p).requested = .yes ∧
      ((c.claimant p).beneficiary = .yes ∨
       (c.claimant p).otherHeir = .yes) := by
  simp only [request29, meet_yes_iff, join_yes_iff]

theorem may_cancel1144_iff (c : CaseFacts) (p : Nat) :
    mayCancel1144 c p = .yes ↔
      (duty c = .yes ∧
       c.performed = .no ∧ c.justified = .no) ∧
      ((c.claimant p).requested = .yes ∧
       ((c.claimant p).interested = .yes ∨
        (c.claimant p).relevantOrg = .yes)) := by
  simp only [mayCancel1144, meet_yes_iff,
    default_iff, request1144_iff]

theorem may_cancel29_iff (c : CaseFacts) (p : Nat) :
    mayCancel29 c p = .yes ↔
      (duty c = .yes ∧
       c.performed = .no ∧ c.justified = .no) ∧
      c.performable = .yes ∧
      ((c.claimant p).requested = .yes ∧
       ((c.claimant p).beneficiary = .yes ∨
        (c.claimant p).otherHeir = .yes)) := by
  simp only [mayCancel29, meet_yes_iff,
    default_iff, request29_iff]

theorem actual_cancellation_iff (c : CaseFacts) :
    actualCancellation c = .yes ↔
      duty c = .yes ∧ c.court = .cancelled := by
  simp only [actualCancellation, meet_yes_iff, court_yes_iff]

theorem successor_path_iff (c : CaseFacts) (p : Nat) :
    successorPath29 c p = .yes ↔
      actualCancellation c = .yes ∧ mayCancel29 c p = .yes := by
  simp only [successorPath29, meet_yes_iff]

theorem continuation_coupled (c : CaseFacts) (p : Nat) :
    (continuation29 c p).performAsWilled = successorPath29 c p ∧
    (continuation29 c p).acceptBurdenedEstate = successorPath29 c p :=
  ⟨rfl, rfl⟩

/-- 法典的取消条件不额外依赖可履行性字段。 -/
theorem code_feasibility_independent
    (c : CaseFacts) (p : Nat) (f : Fact) :
    mayCancel1144 { c with performable := f } p =
      mayCancel1144 c p := rfl

theorem impossible_blocks29
    (c : CaseFacts) (p : Nat)
    (h : c.performable = .no) :
    mayCancel29 c p = .no ∧ successorPath29 c p = .no := by
  simp [mayCancel29, successorPath29, h,
    meet_no_left, meet_no_right]

theorem justified_blocks
    (c : CaseFacts) (p : Nat)
    (h : c.justified = .yes) :
    mayCancel1144 c p = .no ∧ mayCancel29 c p = .no ∧
    successorPath29 c p = .no := by
  simp [mayCancel1144, mayCancel29, successorPath29,
    defaultWithoutReason, h, neg, meet_no_left, meet_no_right]

theorem performed_blocks
    (c : CaseFacts) (p : Nat)
    (h : c.performed = .yes) :
    mayCancel1144 c p = .no ∧ mayCancel29 c p = .no ∧
    successorPath29 c p = .no := by
  simp [mayCancel1144, mayCancel29, successorPath29,
    defaultWithoutReason, h, neg, meet_no_left, meet_no_right]

theorem no_request_blocks
    (c : CaseFacts) (p : Nat)
    (h : (c.claimant p).requested = .no) :
    mayCancel1144 c p = .no ∧ mayCancel29 c p = .no ∧
    successorPath29 c p = .no := by
  simp [mayCancel1144, mayCancel29, successorPath29,
    request1144, request29, h, meet_no_left, meet_no_right]

theorem no_cancellation_before_ruling
    (c : CaseFacts) (p : Nat)
    (h : c.court = .notYetRuled ∨ c.court = .declined) :
    actualCancellation c = .no ∧ successorPath29 c p = .no := by
  cases h with
  | inl h =>
    simp [actualCancellation, successorPath29, courtCancelled,
      h, meet_no_left, meet_no_right]
  | inr h =>
    simp [actualCancellation, successorPath29, courtCancelled,
      h, meet_no_left, meet_no_right]

/-- 未附义务部分不受本专题取消规则波及。 -/
theorem unburdened_unaffected
    (c : CaseFacts) (p : Nat) (h : c.attached = .no) :
    duty c = .no ∧
    mayCancel1144 c p = .no ∧ mayCancel29 c p = .no ∧
    actualCancellation c = .no ∧ successorPath29 c p = .no := by
  have hd : duty c = .no := by
    simp [duty, h, meet_no_right]
  simp [mayCancel1144, mayCancel29, defaultWithoutReason,
    actualCancellation, successorPath29, hd, meet_no_left]

/-- 其他主体记录的变化不影响当前请求人的判断。 -/
theorem other_claimants_irrelevant
    (c : CaseFacts) (p : Nat) (rs : Nat → ClaimFacts)
    (h : rs p = c.claimant p) :
    mayCancel1144 { c with claimant := rs } p = mayCancel1144 c p ∧
    mayCancel29 { c with claimant := rs } p = mayCancel29 c p ∧
    successorPath29 { c with claimant := rs } p = successorPath29 c p := by
  simp [mayCancel1144, mayCancel29, defaultWithoutReason, duty,
    request1144, request29, successorPath29, actualCancellation, h]

-- 封闭见证：默认满足两条规范的取消条件，但尚未裁判。
private def baseCase : CaseFacts :=
  ⟨.testamentaryInheritance, .yes, .yes, .no, .no,
    .notYetRuled, fun _ => ⟨.yes, .yes, .no, .yes, .no⟩⟩

private def cancelledCase : CaseFacts :=
  { baseCase with court := .cancelled }

private def orgOnly : CaseFacts :=
  { cancelledCase with claimant := fun _ =>
      ⟨.yes, .no, .yes, .no, .no⟩ }

private def heirOnly : CaseFacts :=
  { cancelledCase with claimant := fun _ =>
      ⟨.yes, .no, .no, .no, .yes⟩ }

private def splitClaimants : CaseFacts :=
  { cancelledCase with claimant := fun p =>
      if p = 0 then ⟨.no, .yes, .no, .yes, .no⟩
      else ⟨.yes, .no, .no, .no, .no⟩ }

theorem both_transfer_kinds :
    duty baseCase = .yes ∧
    duty { baseCase with kind := .legacy } = .yes ∧
    mayCancel1144 { baseCase with kind := .legacy } 0 = .yes ∧
    mayCancel29 { baseCase with kind := .legacy } 0 = .yes ∧
    duty { baseCase with kind := .outside } = .no := by
  decide

theorem permission_not_cancellation :
    mayCancel1144 baseCase 0 = .yes ∧
    mayCancel29 baseCase 0 = .yes ∧
    actualCancellation baseCase = .no ∧
    successorPath29 baseCase 0 = .no ∧
    actualCancellation { baseCase with court := .declined } = .no := by
  decide

theorem actual_cancellation_enables_continuation :
    actualCancellation cancelledCase = .yes ∧
    (continuation29 cancelledCase 0).performAsWilled = .yes ∧
    (continuation29 cancelledCase 0).acceptBurdenedEstate = .yes := by
  decide

/-- 同一输入上的文本投影差异，不预断规范冲突。 -/
theorem feasibility_projection_difference :
    mayCancel1144 { baseCase with performable := .no } 0 = .yes ∧
    mayCancel29 { baseCase with performable := .no } 0 = .no := by
  decide

/-- 仅有有关组织身份不自动产生第29条承接路径。 -/
theorem organization_only_difference :
    mayCancel1144 orgOnly 0 = .yes ∧
    mayCancel29 orgOnly 0 = .no ∧
    actualCancellation orgOnly = .yes ∧
    successorPath29 orgOnly 0 = .no := by
  decide

/-- 独立身份输入的形式边界，非现实身份互斥的断言。 -/
theorem other_heir_projection_difference :
    mayCancel1144 heirOnly 0 = .no ∧
    mayCancel29 heirOnly 0 = .yes ∧
    successorPath29 heirOnly 0 = .yes := by
  decide

theorem split_claimants_cannot_combine :
    request1144 splitClaimants 0 = .no ∧
    request1144 splitClaimants 1 = .no ∧
    request29 splitClaimants 0 = .no ∧
    request29 splitClaimants 1 = .no ∧
    successorPath29 splitClaimants 0 = .no ∧
    successorPath29 splitClaimants 1 = .no := by
  decide

theorem missing_evidence_boundaries :
    mayCancel1144 { baseCase with justified := .pending } 0 = .pending ∧
    mayCancel29 { baseCase with performed := .pending } 0 = .pending ∧
    mayCancel1144 { baseCase with performable := .pending } 0 = .yes ∧
    mayCancel29 { baseCase with performable := .pending } 0 = .pending ∧
    actualCancellation { baseCase with court := .unknown } = .pending ∧
    successorPath29 { baseCase with court := .unknown } 0 = .pending := by
  decide

theorem conflicting_evidence_boundaries :
    mayCancel1144 { baseCase with justified := .conflict } 0 = .conflict ∧
    mayCancel29 { baseCase with performable := .conflict } 0 = .conflict ∧
    actualCancellation { baseCase with court := .conflicting } = .conflict ∧
    successorPath29 { baseCase with court := .conflicting } 0 = .conflict := by
  decide

theorem request_evidence_boundaries :
    request1144
      { baseCase with claimant := fun _ =>
          ⟨.pending, .yes, .no, .yes, .no⟩ } 0 = .pending ∧
    request29
      { baseCase with claimant := fun _ =>
          ⟨.yes, .no, .no, .pending, .no⟩ } 0 = .pending ∧
    request29
      { baseCase with claimant := fun _ =>
          ⟨.yes, .no, .no, .conflict, .no⟩ } 0 = .conflict := by
  decide

theorem actual_ruling_independent_of_permission :
    actualCancellation { cancelledCase with justified := .yes } = .yes ∧
    mayCancel1144 { cancelledCase with justified := .yes } 0 = .no ∧
    mayCancel29 { cancelledCase with justified := .yes } 0 = .no := by
  decide

theorem attached_part_only :
    actualCancellation cancelledCase = .yes ∧
    actualCancellation { cancelledCase with attached := .no } = .no ∧
    successorPath29 { cancelledCase with attached := .no } 0 = .no := by
  decide

end CnLaw.Semantics.Succession.TestamentaryObligations
