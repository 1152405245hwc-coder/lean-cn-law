import Init
import CnLaw.Kernel.Interpretation

/-!
# 继承通知、遗产保管与缺席继承人保护

依据2021年1月1日起施行的《民法典》第1150、1151条及
继承编解释（一）第30、43条。

事实采用肯定、否定、待核、矛盾四值。
矛盾证据优先显露；缺证不等于否定。
第1150条替代通知的多人混合情形保留两种解释。
不涉及遗产管理人选任、具体分配、扣减数额或事实认定。
-/

namespace CnLaw.Semantics.EstateNoticeCustody

inductive Fact where
  | yes
  | no
  | pending
  | conflict
  deriving Repr, DecidableEq

def both : Fact → Fact → Fact
  | .conflict, _ => .conflict
  | _, .conflict => .conflict
  | .no, _ => .no
  | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .pending

def either : Fact → Fact → Fact
  | .conflict, _ => .conflict
  | _, .conflict => .conflict
  | .yes, _ => .yes
  | _, .yes => .yes
  | .no, .no => .no
  | _, _ => .pending

def negate : Fact → Fact
  | .yes => .no
  | .no => .yes
  | .pending => .pending
  | .conflict => .conflict

private theorem both_yes (a b : Fact) :
    both a b = .yes ↔ a = .yes ∧ b = .yes := by
  cases a <;> cases b <;> decide

private theorem either_yes (a b : Fact) :
    either a b = .yes ↔
      a ≠ .conflict ∧ b ≠ .conflict ∧
        (a = .yes ∨ b = .yes) := by
  cases a <;> cases b <;> decide

private theorem negate_yes (a : Fact) :
    negate a = .yes ↔ a = .no := by
  cases a <;> decide

private theorem any3_yes (a b c : Fact) :
    either a (either b c) = .yes ↔
      a ≠ .conflict ∧ b ≠ .conflict ∧ c ≠ .conflict ∧
        (a = .yes ∨ b = .yes ∨ c = .yes) := by
  cases a <;> cases b <;> cases c <;> decide

/-! ## 第1150条：继承通知 -/

/-- 继承人候选记录；通知能力针对本次核验的通知范围。 -/
structure NoticeCandidate where
  isHeir : Fact
  knowsDeath : Fact
  canNotify : Fact
  deriving Repr, DecidableEq

/-- 通知对象身份相对于具体通知人分别核定。 -/
structure NoticeRecipient where
  otherHeir : Fact
  willExecutor : Fact
  deriving Repr, DecidableEq

def knownHeir (c : NoticeCandidate) : Fact :=
  both c.isHeir c.knowsDeath

def capableHeir (c : NoticeCandidate) : Fact :=
  both (knownHeir c) c.canNotify

def unableHeir (c : NoticeCandidate) : Fact :=
  both (knownHeir c) (negate c.canNotify)

/-- 尚未开始继承却已确认继承人知悉实际死亡，显露矛盾。 -/
def noticePhase (started known : Fact) : Fact :=
  match started, known with
  | _, .conflict => .conflict
  | .no, .yes => .conflict
  | s, _ => s

private theorem phase_yes (s k : Fact) :
    noticePhase s k = .yes ↔
      s = .yes ∧ k ≠ .conflict := by
  cases s <;> cases k <;> decide

def afterDeath (started known : Fact) : Fact :=
  both (noticePhase started known) known

private theorem afterDeath_yes (s k : Fact) :
    afterDeath s k = .yes ↔
      s = .yes ∧ k = .yes := by
  cases s <;> cases k <;> decide

def noticeTarget (r : NoticeRecipient) : Fact :=
  either r.otherHeir r.willExecutor

/-- 第1150条第一句：及时通知义务。
通知能力另行影响替代通知，不直接否定本句义务。 -/
def primaryNotice (started : Fact) (c : NoticeCandidate)
    (r : NoticeRecipient) : Fact :=
  both (afterDeath started (knownHeir c)) (noticeTarget r)

theorem notice_target_iff (r : NoticeRecipient) :
    noticeTarget r = .yes ↔
      r.otherHeir ≠ .conflict ∧
      r.willExecutor ≠ .conflict ∧
      (r.otherHeir = .yes ∨ r.willExecutor = .yes) := by
  simp only [noticeTarget, either_yes]

theorem primary_notice_iff (s : Fact) (c : NoticeCandidate)
    (r : NoticeRecipient) :
    primaryNotice s c r = .yes ↔
      (s = .yes ∧ (c.isHeir = .yes ∧ c.knowsDeath = .yes)) ∧
        noticeTarget r = .yes := by
  simp only [primaryNotice, both_yes, afterDeath_yes, knownHeir]

/-- 名单完整性未确认时，不得从未列出候选人推定其不存在。 -/
def unlisted : Fact → Fact
  | .yes => .no
  | .conflict => .conflict
  | _ => .pending

def census (test : NoticeCandidate → Fact)
    (complete : Fact) (cs : List NoticeCandidate) : Fact :=
  cs.foldr (fun c acc => either (test c) acc) (unlisted complete)

def knownCensus (complete : Fact) (cs : List NoticeCandidate) : Fact :=
  census knownHeir complete cs

def capableCensus (complete : Fact) (cs : List NoticeCandidate) : Fact :=
  census capableHeir complete cs

def unableCensus (complete : Fact) (cs : List NoticeCandidate) : Fact :=
  census unableHeir complete cs

/-- 第1150条第二句的两种解释。
collective：不存在知情且能通知的继承人。
individual：无人知情，或至少一名知情继承人不能通知。
二者在多人混合事实中可能分歧。 -/
inductive FallbackReading where
  | collective
  | individual
  deriving Repr, DecidableEq

def fallbackNotice (reading : FallbackReading)
    (started complete : Fact) (cs : List NoticeCandidate) : Fact :=
  let known := knownCensus complete cs
  let ground :=
    match reading with
    | .collective => negate (capableCensus complete cs)
    | .individual => either (negate known) (unableCensus complete cs)
  both (noticePhase started known) ground

theorem fallback_collective_iff (s complete : Fact)
    (cs : List NoticeCandidate) :
    fallbackNotice .collective s complete cs = .yes ↔
      (s = .yes ∧ knownCensus complete cs ≠ .conflict) ∧
        capableCensus complete cs = .no := by
  simp only [fallbackNotice, both_yes, phase_yes, negate_yes]

private theorem individual_ground_yes (k u : Fact) :
    either (negate k) u = .yes ↔
      k ≠ .conflict ∧ u ≠ .conflict ∧
        (k = .no ∨ u = .yes) := by
  cases k <;> cases u <;> decide

theorem fallback_individual_iff (s complete : Fact)
    (cs : List NoticeCandidate) :
    fallbackNotice .individual s complete cs = .yes ↔
      (s = .yes ∧ knownCensus complete cs ≠ .conflict) ∧
      (knownCensus complete cs ≠ .conflict ∧
        unableCensus complete cs ≠ .conflict ∧
        (knownCensus complete cs = .no ∨
          unableCensus complete cs = .yes)) := by
  simp only [fallbackNotice, both_yes, phase_yes, individual_ground_yes]

/-- 法定替代主体资格，不建立三类主体间的先后顺位。 -/
structure Substitute where
  formerWorkUnit : Fact
  residenceResidentsCommittee : Fact
  residenceVillagersCommittee : Fact
  deriving Repr, DecidableEq

def eligibleSubstitute (a : Substitute) : Fact :=
  either a.formerWorkUnit
    (either a.residenceResidentsCommittee a.residenceVillagersCommittee)

/-- 肯定表示属于本次已触发的法定替代通知路径，
并非认定所有合格单位必须同时分别通知。 -/
def substituteRoute (fallback : Fact) (a : Substitute) : Fact :=
  both fallback (eligibleSubstitute a)

theorem substitute_route_iff (f : Fact) (a : Substitute) :
    substituteRoute f a = .yes ↔
      f = .yes ∧
      (a.formerWorkUnit ≠ .conflict ∧
        a.residenceResidentsCommittee ≠ .conflict ∧
        a.residenceVillagersCommittee ≠ .conflict ∧
        (a.formerWorkUnit = .yes ∨
          a.residenceResidentsCommittee = .yes ∨
          a.residenceVillagersCommittee = .yes)) := by
  simp only [substituteRoute, both_yes, eligibleSubstitute, any3_yes]

theorem mixed_notice_readings :
    let a : NoticeCandidate := ⟨.yes, .yes, .yes⟩
    let b : NoticeCandidate := ⟨.yes, .yes, .no⟩
    let r : NoticeRecipient := ⟨.yes, .no⟩
    let e : NoticeRecipient := ⟨.no, .yes⟩
    primaryNotice .yes a r = .yes ∧
    primaryNotice .yes b e = .yes ∧
    fallbackNotice .collective .yes .yes [a, b] = .no ∧
    fallbackNotice .individual .yes .yes [a, b] = .yes := by
  decide

theorem notice_boundaries :
    let unaware : NoticeCandidate := ⟨.yes, .no, .yes⟩
    let unable : NoticeCandidate := ⟨.yes, .yes, .no⟩
    let uncertain : NoticeCandidate := ⟨.yes, .yes, .pending⟩
    let r : NoticeRecipient := ⟨.yes, .no⟩
    fallbackNotice .collective .yes .yes [unaware] = .yes ∧
    fallbackNotice .individual .yes .yes [unaware] = .yes ∧
    fallbackNotice .collective .yes .yes [unable] = .yes ∧
    fallbackNotice .individual .yes .yes [unable] = .yes ∧
    fallbackNotice .collective .yes .yes [uncertain] = .pending ∧
    fallbackNotice .individual .yes .yes [uncertain] = .pending ∧
    fallbackNotice .collective .yes .pending [] = .pending ∧
    fallbackNotice .individual .yes .pending [] = .pending ∧
    fallbackNotice .collective .yes .yes [] = .yes ∧
    fallbackNotice .collective .no .yes [unaware] = .no ∧
    fallbackNotice .collective .no .yes [unable] = .conflict ∧
    primaryNotice .no unable r = .conflict ∧
    primaryNotice .pending unable r = .pending := by
  decide

theorem substitute_boundaries :
    substituteRoute .yes ⟨.yes, .no, .no⟩ = .yes ∧
    substituteRoute .yes ⟨.no, .yes, .no⟩ = .yes ∧
    substituteRoute .yes ⟨.no, .no, .yes⟩ = .yes ∧
    substituteRoute .yes ⟨.no, .no, .no⟩ = .no ∧
    substituteRoute .yes ⟨.no, .pending, .no⟩ = .pending ∧
    substituteRoute .yes ⟨.yes, .conflict, .no⟩ = .conflict ∧
    substituteRoute .no ⟨.yes, .no, .no⟩ = .no := by
  decide

/-! ## 第1151条：妥善保管与普遍禁令 -/

/-- 不以继承人或遗产管理人身份为保管义务前提。 -/
def custodyDuty (holdsEstate : Fact) : Fact :=
  holdsEstate

def custodyBreach (holdsEstate properlyKept : Fact) : Fact :=
  both holdsEstate (negate properlyKept)

theorem custody_duty_iff (h : Fact) :
    custodyDuty h = .yes ↔ h = .yes := by
  rfl

theorem custody_breach_iff (h p : Fact) :
    custodyBreach h p = .yes ↔
      h = .yes ∧ p = .no := by
  simp only [custodyBreach, both_yes, negate_yes]

/-- 对每一种行为分别核定发生事实及故意，
不把一种行为的故意移用于另一种行为。 -/
structure ActEvidence where
  occurred : Fact
  intent : Fact
  deriving Repr, DecidableEq

structure Conduct where
  heir : Fact
  conceal : ActEvidence
  appropriate : ActEvidence
  grab : ActEvidence
  deriving Repr, DecidableEq

/-- 第1151条普遍禁令的行为触发状态；
适用于任何组织或个人，不附加继承人身份或故意条件。 -/
def violation1151 (c : Conduct) : Fact :=
  either c.appropriate.occurred c.grab.occurred

theorem prohibition_violation_iff (c : Conduct) :
    violation1151 c = .yes ↔
      c.appropriate.occurred ≠ .conflict ∧
      c.grab.occurred ≠ .conflict ∧
      (c.appropriate.occurred = .yes ∨ c.grab.occurred = .yes) := by
  simp only [violation1151, either_yes]

/-! ## 继承编解释（一）第30条：逐人保留与确定保管主体 -/

structure CourtHeir where
  knownByCourt : Fact
  canNotify : Fact
  deriving Repr, DecidableEq

structure Protection where
  reserveShare : Fact
  determineKeeper : Fact
  deriving Repr, DecidableEq

/-- 保留应继承遗产与确定保管人或者保管单位同时触发。
不计算具体份额，不指定具体保管主体。 -/
def protection30 (hearing partition : Fact) (p : CourtHeir) : Protection :=
  let duty := both (both hearing partition)
    (both p.knownByCourt (negate p.canNotify))
  ⟨duty, duty⟩

theorem court_protection_iff (h p : Fact) (c : CourtHeir) :
    ((protection30 h p c).reserveShare = .yes ↔
      (h = .yes ∧ p = .yes) ∧
        (c.knownByCourt = .yes ∧ c.canNotify = .no)) ∧
    ((protection30 h p c).determineKeeper = .yes ↔
      (h = .yes ∧ p = .yes) ∧
        (c.knownByCourt = .yes ∧ c.canNotify = .no)) := by
  constructor <;> simp only [protection30, both_yes, negate_yes]

theorem court_per_heir_boundaries :
    let a : CourtHeir := ⟨.yes, .no⟩
    let b : CourtHeir := ⟨.yes, .yes⟩
    let c : CourtHeir := ⟨.yes, .pending⟩
    let d : CourtHeir := ⟨.yes, .conflict⟩
    ([a, b, c, d].map (protection30 .yes .yes)) =
      [⟨.yes, .yes⟩, ⟨.no, .no⟩,
       ⟨.pending, .pending⟩, ⟨.conflict, .conflict⟩] ∧
    protection30 .yes .no a = ⟨.no, .no⟩ ∧
    protection30 .no .yes a = ⟨.no, .no⟩ ∧
    protection30 .yes .pending a = ⟨.pending, .pending⟩ := by
  decide

/-! ## 继承编解释（一）第43条：酌减裁量 -/

def intentionalAct (a : ActEvidence) : Fact :=
  both a.occurred a.intent

theorem intentional_act_iff (a : ActEvidence) :
    intentionalAct a = .yes ↔
      a.occurred = .yes ∧ a.intent = .yes := by
  simp only [intentionalAct, both_yes]

/-- .yes 仅表示法院可酌减，不表示必须减少、
自动扣减或丧失继承权。 -/
def reductionDiscretion43 (c : Conduct) : Fact :=
  both c.heir
    (either (intentionalAct c.conceal)
      (either (intentionalAct c.appropriate) (intentionalAct c.grab)))

theorem reduction_discretion_iff (c : Conduct) :
    reductionDiscretion43 c = .yes ↔
      c.heir = .yes ∧
      (intentionalAct c.conceal ≠ .conflict ∧
        intentionalAct c.appropriate ≠ .conflict ∧
        intentionalAct c.grab ≠ .conflict ∧
        ((c.conceal.occurred = .yes ∧ c.conceal.intent = .yes) ∨
         (c.appropriate.occurred = .yes ∧ c.appropriate.intent = .yes) ∨
         (c.grab.occurred = .yes ∧ c.grab.intent = .yes))) := by
  simp only [reductionDiscretion43, both_yes, any3_yes,
    intentional_act_iff]

theorem custody_boundaries :
    custodyDuty .pending = .pending ∧
    custodyDuty .conflict = .conflict ∧
    custodyBreach .yes .pending = .pending ∧
    custodyBreach .yes .no = .yes ∧
    custodyBreach .no .no = .no := by
  decide

theorem prohibition_discretion_counterexamples :
    let noneAct : ActEvidence := ⟨.no, .no⟩
    let deliberate : ActEvidence := ⟨.yes, .yes⟩
    let unclear : ActEvidence := ⟨.yes, .pending⟩
    let disputed : ActEvidence := ⟨.yes, .conflict⟩
    let outsider : Conduct := ⟨.no, noneAct, deliberate, noneAct⟩
    let concealment : Conduct := ⟨.yes, deliberate, noneAct, noneAct⟩
    let uncertain : Conduct := ⟨.yes, noneAct, unclear, noneAct⟩
    let contested : Conduct := ⟨.yes, noneAct, disputed, noneAct⟩
    let separate : Conduct :=
      ⟨.yes, ⟨.no, .yes⟩, ⟨.yes, .no⟩, noneAct⟩
    let grabbing : Conduct := ⟨.yes, noneAct, noneAct, deliberate⟩
    violation1151 outsider = .yes ∧
    reductionDiscretion43 outsider = .no ∧
    violation1151 concealment = .no ∧
    reductionDiscretion43 concealment = .yes ∧
    violation1151 uncertain = .yes ∧
    reductionDiscretion43 uncertain = .pending ∧
    reductionDiscretion43 contested = .conflict ∧
    violation1151 separate = .yes ∧
    reductionDiscretion43 separate = .no ∧
    violation1151 grabbing = .yes ∧
    reductionDiscretion43 grabbing = .yes := by
  decide

/-! ## 第1150条第二句：多解释内核接入与未核验候选隔离 -/

/-- 两种候选解释共享的事实输入，保留原四值及名单完整性。 -/
structure FallbackCase where
  started : Fact
  complete : Fact
  candidates : List NoticeCandidate
  deriving Repr, DecidableEq

/-- 共同适用域：继承已经开始。
不额外限制名单完整性、知情人数、通知能力或证据一致性。 -/
def fallbackDomain (c : FallbackCase) : Prop :=
  c.started = .yes

/-- 集体口径：未核验的文义对照假设，不代表有权解释。 -/
def collectiveCandidate : CnLaw.Interpretation.Candidate FallbackCase :=
  { id := "civil-code-1150-collective"
    provisionId := "civil-code-1150"
    methods := [.literal]
    basis := {
      kind := .counterfactualOrDraft
      sourceTitle := "民法典第1150条第二句：集体口径对照假设"
      scopeNote := "未经法学复核，不代表立法解释或司法解释。" }
    status := .unverified
    applies := fallbackDomain
    holds := fun c =>
      fallbackNotice .collective c.started c.complete c.candidates = .yes }

/-- 个体口径：未核验的文义对照假设，不代表有权解释。 -/
def individualCandidate : CnLaw.Interpretation.Candidate FallbackCase :=
  { id := "civil-code-1150-individual"
    provisionId := "civil-code-1150"
    methods := [.literal]
    basis := {
      kind := .counterfactualOrDraft
      sourceTitle := "民法典第1150条第二句：个体口径对照假设"
      scopeNote := "未经法学复核，不代表立法解释或司法解释。" }
    status := .unverified
    applies := fallbackDomain
    holds := fun c =>
      fallbackNotice .individual c.started c.complete c.candidates = .yes }

/-- 两种解释具有完全相同的适用域。 -/
theorem fallback_same_domain (c : FallbackCase) :
    collectiveCandidate.applies c ↔ individualCandidate.applies c := by
  rfl

/-- 两名知情继承人中，一名能够通知，另一名不能通知。 -/
def mixedFallbackCase : FallbackCase :=
  ⟨.yes, .yes, [⟨.yes, .yes, .yes⟩, ⟨.yes, .yes, .no⟩]⟩

/-- 混合见证产生确定的相反结果，而非把缺证或矛盾视为否定。 -/
theorem fallback_mixed_opposite :
    fallbackNotice .collective mixedFallbackCase.started
      mixedFallbackCase.complete mixedFallbackCase.candidates = .no ∧
    fallbackNotice .individual mixedFallbackCase.started
      mixedFallbackCase.complete mixedFallbackCase.candidates = .yes := by
  decide

/-- 在双方共同适用域内存在真实语义分歧见证。
仅证明候选模型之间的分歧，不证明现行法律存在冲突。 -/
theorem fallback_candidates_disagree :
    CnLaw.Interpretation.DisagreeOn
      (fun c => collectiveCandidate.applies c ∧
        individualCandidate.applies c)
      collectiveCandidate.holds individualCandidate.holds := by
  refine ⟨mixedFallbackCase, ⟨rfl, rfl⟩, Or.inr ⟨?_, ?_⟩⟩
  · exact fallback_mixed_opposite.2
  · intro h
    change fallbackNotice .collective mixedFallbackCase.started
      mixedFallbackCase.complete mixedFallbackCase.candidates = .yes at h
    rw [fallback_mixed_opposite.1] at h
    cases h

/-- 两种候选均未经核验，不得进入现行可接受规则集。 -/
theorem fallback_candidates_not_current :
    collectiveCandidate.status.inCurrentRuleSet = false ∧
    individualCandidate.status.inCurrentRuleSet = false := by
  constructor <;> rfl

end CnLaw.Semantics.EstateNoticeCustody
