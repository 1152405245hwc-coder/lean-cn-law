import Std
import CnLaw.Kernel.Interpretation

/-!
# PropertyRenewal

PRC Civil Code, Articles 947–948.
Adopted on 2020-05-28; effective from 2021-01-01.

S1: renewal decision, renewal duty, refusal notice and agreed period.
S2: indefinite continuation, termination right and termination notice.

Official source:
https://www.court.gov.cn/zixun/xiangqing/233181.html

Evidence-sensitive executable model.
No determination of voting validity, contractual validity,
termination remedies, handover duties or property service fees.
-/

namespace CnLaw.Semantics.PropertyRenewal

/-- Established, disproved, or insufficiently established. -/
inductive Evidence where
  | yes
  | no
  | unknown
  deriving DecidableEq, Repr

/-- Conjunction with explicit preservation of missing evidence. -/
def both : Evidence → Evidence → Evidence
  | .no, _ => .no
  | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .unknown

def negE : Evidence → Evidence
  | .yes => .no
  | .no => .yes
  | .unknown => .unknown

/-- Exact temporal relation to expiry, independently established. -/
inductive Phase where
  | before
  | atExpiry
  | after
  | unknown
  deriving DecidableEq, Repr

def beforeE : Phase → Evidence
  | .before => .yes
  | .unknown => .unknown
  | _ => .no

def afterE : Phase → Evidence
  | .after => .yes
  | .unknown => .unknown
  | _ => .no

/-- Alternative reading for the endpoint of an agreed notice period. -/
def beforeOrAtE : Phase → Evidence
  | .before => .yes
  | .atExpiry => .yes
  | .after => .no
  | .unknown => .unknown

/--
The agreed period is assumed to have been independently established
as legally applicable. Missing contractual evidence is not equivalent
to an established absence of an alternative agreement.
-/
inductive NoticePeriod where
  | statutory
  | agreed (days : Nat)
  | unknown
  deriving DecidableEq, Repr

def refusalDays : NoticePeriod → Option Int
  | .statutory => some 90
  | .agreed days => some (Int.ofNat days)
  | .unknown => none

/--
Signed day interval, calculated externally under applicable
time-computation rules. Negative values represent reversed chronology.
-/
def leadCheck (lead required : Option Int) : Evidence :=
  match lead, required with
  | some l, some r =>
      if r ≤ l then .yes else .no
  | _, _ => .unknown

def Enough (lead required : Option Int) : Prop :=
  match lead, required with
  | some l, some r => r ≤ l
  | _, _ => False

private theorem both_yes (a b : Evidence) :
    both a b = .yes ↔ a = .yes ∧ b = .yes := by
  cases a <;> cases b <;> decide

private theorem neg_yes (a : Evidence) :
    negE a = .yes ↔ a = .no := by
  cases a <;> decide

private theorem before_yes (p : Phase) :
    beforeE p = .yes ↔ p = .before := by
  cases p <;> decide

private theorem after_yes (p : Phase) :
    afterE p = .yes ↔ p = .after := by
  cases p <;> decide

private theorem lead_yes (l r : Option Int) :
    leadCheck l r = .yes ↔ Enough l r := by
  cases l with
  | none => simp [leadCheck, Enough]
  | some d =>
    cases r with
    | none => simp [leadCheck, Enough]
    | some n =>
      by_cases h : n ≤ d
      · simp [leadCheck, Enough, h]
      · simp [leadCheck, Enough, h]

/-! ## S1 — Article 947 -/

structure RenewalCase where
  lawfulJointRenewal : Evidence
  decisionPhase : Phase
  renewedWithOriginal : Evidence
  renewalPhase : Phase
  deriving Repr

/-- Paragraph 1: the duty to renew before expiry. -/
def renewalDuty (c : RenewalCase) : Evidence :=
  both c.lawfulJointRenewal (beforeE c.decisionPhase)

/--
Whether the paragraph 1 duty and its timely performance
are both established. This is not a contract-validity ruling.
-/
def renewalCompleted (c : RenewalCase) : Evidence :=
  both (renewalDuty c)
    (both c.renewedWithOriginal (beforeE c.renewalPhase))

structure RefusalCase where
  providerRefuses : Evidence
  refusalPhase : Phase
  writtenNotice : Evidence
  ownersOrCommittee : Evidence
  noticePhase : Phase
  noticeLeadDays : Option Int
  period : NoticePeriod
  deriving Repr

/-- Paragraph 2: refusal before expiry triggers the notice duty. -/
def refusalDuty (c : RefusalCase) : Evidence :=
  both c.providerRefuses (beforeE c.refusalPhase)

/-- Written notice, proper recipient and applicable minimum period. -/
def refusalNoticeCore (c : RefusalCase) : Evidence :=
  both c.writtenNotice
    (both c.ownersOrCommittee
      (leadCheck c.noticeLeadDays (refusalDays c.period)))

/-- Strict reading: notice must also precede expiry. -/
def refusalNotice (c : RefusalCase) : Evidence :=
  both (refusalDuty c)
    (both (beforeE c.noticePhase) (refusalNoticeCore c))

/--
Only an independently applicable zero-day period with zero actual
lead may admit notice exactly at expiry. Phase and lead must refer
to the same event. Resolve conflicting evidence before evaluation.

This is a candidate interpretation, not a finding that a zero-day
notice clause is necessarily lawful.
-/
def refusalNoticeAlternative (c : RefusalCase) : Evidence :=
  if c.period = .agreed 0 ∧ c.noticeLeadDays = some 0 then
    both (refusalDuty c)
      (both (beforeOrAtE c.noticePhase) (refusalNoticeCore c))
  else
    refusalNotice c

theorem art947_strict_outside_zero (c : RefusalCase)
    (h : ¬ (c.period = .agreed 0 ∧ c.noticeLeadDays = some 0)) :
    refusalNoticeAlternative c = refusalNotice c := by
  simp [refusalNoticeAlternative, h]

/--
Universal characterization of all principal Article 947 checks.
The renewal and refusal tracks are deliberately independent.
-/
theorem art947_s1 (r : RenewalCase) (f : RefusalCase) :
    (renewalDuty r = .yes ↔
      r.lawfulJointRenewal = .yes ∧
      r.decisionPhase = .before) ∧
    (renewalCompleted r = .yes ↔
      (r.lawfulJointRenewal = .yes ∧
        r.decisionPhase = .before) ∧
      (r.renewedWithOriginal = .yes ∧
        r.renewalPhase = .before)) ∧
    (refusalDuty f = .yes ↔
      f.providerRefuses = .yes ∧
      f.refusalPhase = .before) ∧
    (refusalNotice f = .yes ↔
      (f.providerRefuses = .yes ∧
        f.refusalPhase = .before) ∧
      (f.noticePhase = .before ∧
        (f.writtenNotice = .yes ∧
          (f.ownersOrCommittee = .yes ∧
            Enough f.noticeLeadDays
              (refusalDays f.period))))) := by
  simp [renewalDuty, renewalCompleted,
    refusalDuty, refusalNotice, refusalNoticeCore,
    both_yes, before_yes, lead_yes]

/-- An established applicable agreement replaces the 90-day default. -/
theorem art947_agreed_period (days : Nat) (lead : Int) :
    leadCheck (some lead) (refusalDays (.agreed days)) = .yes ↔
      Int.ofNat days ≤ lead := by
  rw [lead_yes]
  rfl

/-- Missing period evidence cannot establish period compliance. -/
theorem art947_unknown_period (lead : Option Int) :
    leadCheck lead (refusalDays .unknown) = .unknown := by
  cases lead <;> rfl

/-! ## S2 — Article 948 -/

structure ContinuationCase where
  observationPhase : Phase
  lawfulRenewalDecision : Evidence
  lawfulReplacementDecision : Evidence
  continuedService : Evidence
  deriving Repr

/--
Paragraph 1: the original contract continues with an indefinite term.

This describes formation of the statutory continuation status at
the relevant observation point, not its irreversible persistence.
-/
def indefiniteContinuation (c : ContinuationCase) : Evidence :=
  both (afterE c.observationPhase)
    (both (negE c.lawfulRenewalDecision)
      (both (negE c.lawfulReplacementDecision)
        c.continuedService))

structure TerminationCase where
  indefiniteAtExercise : Evidence
  byContractParty : Evidence
  writtenNotice : Evidence
  notifiedCounterparty : Evidence
  noticeLeadDays : Option Int
  deriving Repr

/-- Paragraph 2: either party may exercise the termination right. -/
def terminationRight (c : TerminationCase) : Evidence :=
  both c.indefiniteAtExercise c.byContractParty

/--
Compliance with the express 60-day written-notice requirement.

The proposed termination date is used for the interval calculation.
This function does not determine the actual legal termination date.
-/
def terminationNotice (c : TerminationCase) : Evidence :=
  both (terminationRight c)
    (both c.writtenNotice
      (both c.notifiedCounterparty
        (leadCheck c.noticeLeadDays (some 60))))

/-- Universal characterization of all principal Article 948 checks. -/
theorem art948_s2 (c : ContinuationCase) (t : TerminationCase) :
    (indefiniteContinuation c = .yes ↔
      c.observationPhase = .after ∧
      (c.lawfulRenewalDecision = .no ∧
        (c.lawfulReplacementDecision = .no ∧
          c.continuedService = .yes))) ∧
    (terminationRight t = .yes ↔
      t.indefiniteAtExercise = .yes ∧
      t.byContractParty = .yes) ∧
    (terminationNotice t = .yes ↔
      (t.indefiniteAtExercise = .yes ∧
        t.byContractParty = .yes) ∧
      (t.writtenNotice = .yes ∧
        (t.notifiedCounterparty = .yes ∧
          Enough t.noticeLeadDays (some 60)))) := by
  simp [indefiniteContinuation, terminationRight,
    terminationNotice, both_yes, after_yes,
    neg_yes, lead_yes]

/--
Missing evidence about a lawful renewal decision cannot be
treated as established absence of such a decision.
-/
theorem art948_missing_renewal_decision
    (c : ContinuationCase)
    (hp : c.observationPhase = .after)
    (hr : c.lawfulRenewalDecision = .unknown)
    (hn : c.lawfulReplacementDecision = .no)
    (hs : c.continuedService = .yes) :
    indefiniteContinuation c = .unknown := by
  simp [indefiniteContinuation, hp, hr, hn, hs,
    afterE, negE, both]

/--
Missing evidence about a lawful replacement decision is also
preserved independently.
-/
theorem art948_missing_replacement_decision
    (c : ContinuationCase)
    (hp : c.observationPhase = .after)
    (hr : c.lawfulRenewalDecision = .no)
    (hn : c.lawfulReplacementDecision = .unknown)
    (hs : c.continuedService = .yes) :
    indefiniteContinuation c = .unknown := by
  simp [indefiniteContinuation, hp, hr, hn, hs,
    afterE, negE, both]

/-! ## Universal notice-period boundaries -/

/-- Inclusive minimum-period comparison over exact integers. -/
theorem notice_period_boundary (n : Int) :
    leadCheck (some (n - 1)) (some n) = .no ∧
    leadCheck (some n) (some n) = .yes ∧
    leadCheck (some (n + 1)) (some n) = .yes := by
  have h₁ : ¬ n ≤ n - 1 := by omega
  have h₂ : n ≤ n + 1 := by omega
  simp [leadCheck, h₁, h₂]

/-- Missing date evidence cannot satisfy a known notice period. -/
theorem notice_missing_date (n : Int) :
    leadCheck none (some n) = .unknown := by
  rfl

/-! ## Executable regression witnesses -/

def renewalBase : RenewalCase :=
  { lawfulJointRenewal := .yes
    decisionPhase := .before
    renewedWithOriginal := .yes
    renewalPhase := .before }

def refusalBase : RefusalCase :=
  { providerRefuses := .yes
    refusalPhase := .before
    writtenNotice := .yes
    ownersOrCommittee := .yes
    noticePhase := .before
    noticeLeadDays := some 90
    period := .statutory }

def continuationBase : ContinuationCase :=
  { observationPhase := .after
    lawfulRenewalDecision := .no
    lawfulReplacementDecision := .no
    continuedService := .yes }

def terminationBase : TerminationCase :=
  { indefiniteAtExercise := .yes
    byContractParty := .yes
    writtenNotice := .yes
    notifiedCounterparty := .yes
    noticeLeadDays := some 60 }

/- S1: renewal decision, signature and timing. -/

example : renewalDuty renewalBase = .yes := by decide

example : renewalCompleted renewalBase = .yes := by decide

example :
    renewalDuty
      { renewalBase with lawfulJointRenewal := .no } = .no := by
  decide

example :
    renewalDuty
      { renewalBase with lawfulJointRenewal := .unknown } =
      .unknown := by
  decide

example :
    renewalDuty
      { renewalBase with decisionPhase := .atExpiry } = .no := by
  decide

example :
    renewalCompleted
      { renewalBase with renewedWithOriginal := .no } = .no := by
  decide

example :
    renewalCompleted
      { renewalBase with renewalPhase := .atExpiry } = .no := by
  decide

example :
    renewalDuty
      { renewalBase with renewedWithOriginal := .no } = .yes := by
  decide

/- S1: statutory 90-day boundary and independent notice conditions. -/

example : refusalNotice refusalBase = .yes := by decide

example :
    refusalNotice
      { refusalBase with noticeLeadDays := some 89 } = .no := by
  decide

example :
    refusalNotice
      { refusalBase with noticeLeadDays := some 91 } = .yes := by
  decide

example :
    refusalNotice
      { refusalBase with writtenNotice := .no } = .no := by
  decide

example :
    refusalNotice
      { refusalBase with ownersOrCommittee := .no } = .no := by
  decide

example :
    refusalNotice
      { refusalBase with ownersOrCommittee := .unknown } =
      .unknown := by
  decide

example :
    refusalDuty
      { refusalBase with refusalPhase := .atExpiry } = .no := by
  decide

example :
    refusalNotice
      { refusalBase with noticeLeadDays := none } = .unknown := by
  decide

example :
    refusalNotice
      { refusalBase with period := .unknown } = .unknown := by
  decide

/- S1: change only the applicable contractual period. -/

def thirtyDayNotice : RefusalCase :=
  { refusalBase with noticeLeadDays := some 30 }

example : refusalNotice thirtyDayNotice = .no := by decide

example :
    refusalNotice
      { thirtyDayNotice with period := .agreed 30 } = .yes := by
  decide

example :
    refusalNotice
      { thirtyDayNotice with period := .agreed 31 } = .no := by
  decide

example :
    refusalNotice
      { refusalBase with period := .agreed 120 } = .no := by
  decide

/--
The owners' renewal decision and the provider's refusal can
coexist as facts. Neither erases the other statutory track.
-/
theorem art947_parallel_duties :
    renewalDuty renewalBase = .yes ∧
    refusalDuty refusalBase = .yes ∧
    refusalNotice refusalBase = .yes := by
  decide

def zeroDayEndpoint : RefusalCase :=
  { refusalBase with
    period := .agreed 0
    noticeLeadDays := some 0
    noticePhase := .atExpiry }

/--
第947条第二款待复核的解释分歧：物业服务人已于届满前表示不续聘，另约零日且该约定适用时，恰逢届满时点的书面通知是否及时？

Explicit divergence between strict-before-expiry and
agreed-period endpoint readings.

Applicability of the zero-day agreement remains external.
-/
theorem art947_endpoint_interpretation_difference :
    refusalNotice zeroDayEndpoint = .no ∧
    refusalNoticeAlternative zeroDayEndpoint = .yes := by
  decide

/-- Inconsistent raw records cannot establish timely notice at expiry.
These checks do not resolve which underlying evidence is accurate. -/
theorem art947_inconsistent_endpoint :
    refusalNoticeAlternative
      { refusalBase with
        noticePhase := .atExpiry
        noticeLeadDays := some 90
        period := .statutory } = .no ∧
    refusalNoticeAlternative
      { refusalBase with
        noticePhase := .atExpiry
        noticeLeadDays := some 15
        period := .agreed 15 } = .no ∧
    refusalNoticeAlternative
      { zeroDayEndpoint with noticeLeadDays := some 1 } = .no := by
  decide

open CnLaw.Interpretation

/-- Compare paragraph 2 only when refusal before expiry and the
applicability of an agreed notice period have been established. -/
def agreedNoticeDomain (c : RefusalCase) : Prop :=
  refusalDuty c = .yes ∧ ∃ days, c.period = .agreed days

def strictNoticeCandidate : Candidate RefusalCase where
  id := "property-renewal-strict-notice"
  provisionId := "cn_03_001:947"
  methods := [.literal]
  basis := {
    kind := .counterfactualOrDraft
    sourceTitle := "Art. 947 para. 2: the agreement changes only the lead time"
    scopeNote := "Unverified reading for legal review."
  }
  status := .unverified
  applies := agreedNoticeDomain
  holds := fun c => refusalNotice c = .yes

def endpointNoticeCandidate : Candidate RefusalCase where
  id := "property-renewal-endpoint-notice"
  provisionId := "cn_03_001:947"
  methods := [.literal]
  basis := {
    kind := .counterfactualOrDraft
    sourceTitle := "Art. 947 para. 2: the agreed period may include expiry"
    scopeNote := "The validity of the clause must be assessed separately."
  }
  status := .unverified
  applies := agreedNoticeDomain
  holds := fun c => refusalNoticeAlternative c = .yes

/-- Only affirmative notice compliance is compared, not the validity of
the agreed period, the refusal or any resulting termination. -/
theorem art947_endpoint_disagreement :
    DisagreeOn agreedNoticeDomain strictNoticeCandidate.holds
      endpointNoticeCandidate.holds := by
  obtain ⟨strict, endpoint⟩ := art947_endpoint_interpretation_difference
  refine ⟨zeroDayEndpoint, ⟨rfl, 0, rfl⟩, Or.inr ⟨endpoint, ?_⟩⟩
  change ¬ refusalNotice zeroDayEndpoint = .yes
  rw [strict]
  decide

theorem art947_candidates_not_current :
    strictNoticeCandidate.isCurrent = false ∧
    endpointNoticeCandidate.isCurrent = false :=
  ⟨rfl, rfl⟩

example :
    refusalNoticeAlternative
      { zeroDayEndpoint with noticePhase := .after } = .no := by
  decide

/- S2: expiry, decisions and actual continued service. -/

example :
    indefiniteContinuation continuationBase = .yes := by
  decide

example :
    indefiniteContinuation
      { continuationBase with observationPhase := .atExpiry } =
      .no := by
  decide

example :
    indefiniteContinuation
      { continuationBase with observationPhase := .unknown } =
      .unknown := by
  decide

example :
    indefiniteContinuation
      { continuationBase with lawfulRenewalDecision := .yes } =
      .no := by
  decide

example :
    indefiniteContinuation
      { continuationBase with lawfulReplacementDecision := .yes } =
      .no := by
  decide

example :
    indefiniteContinuation
      { continuationBase with continuedService := .no } = .no := by
  decide

example :
    indefiniteContinuation
      { continuationBase with continuedService := .unknown } =
      .unknown := by
  decide

example :
    indefiniteContinuation
      { continuationBase with lawfulRenewalDecision := .unknown } =
      .unknown := by
  decide

example :
    indefiniteContinuation
      { continuationBase with
        lawfulReplacementDecision := .unknown } = .unknown := by
  decide

/- S2: termination right and the distinct 60-day requirement. -/

example : terminationRight terminationBase = .yes := by decide

example : terminationNotice terminationBase = .yes := by decide

example :
    terminationNotice
      { terminationBase with noticeLeadDays := some 59 } = .no := by
  decide

example :
    terminationNotice
      { terminationBase with noticeLeadDays := some 61 } = .yes := by
  decide

example :
    terminationNotice
      { terminationBase with writtenNotice := .no } = .no := by
  decide

example :
    terminationNotice
      { terminationBase with notifiedCounterparty := .no } = .no := by
  decide

example :
    terminationRight
      { terminationBase with byContractParty := .no } = .no := by
  decide

example :
    terminationNotice
      { terminationBase with indefiniteAtExercise := .no } = .no := by
  decide

example :
    terminationNotice
      { terminationBase with indefiniteAtExercise := .unknown } =
      .unknown := by
  decide

example :
    terminationNotice
      { terminationBase with noticeLeadDays := none } = .unknown := by
  decide

/--
Insufficient notice does not negate the statutory termination
right. Its effect on the actual termination date remains open.
-/
theorem art948_right_notice_separation :
    terminationRight
      { terminationBase with noticeLeadDays := some 59 } = .yes ∧
    terminationNotice
      { terminationBase with noticeLeadDays := some 59 } = .no := by
  decide

/-! ## Cross-scenario separation -/

/--
A defective refusal notice does not by itself establish
indefinite continuation. Article 948 has separate conditions.
-/
theorem art947_art948_independence :
    refusalNotice
      { refusalBase with noticeLeadDays := some 89 } = .no ∧
    indefiniteContinuation
      { continuationBase with continuedService := .no } = .no := by
  decide

/--
An earlier compliant refusal notice is not itself an express
exclusion in the Article 948 continuation predicate.
-/
theorem art948_prior_refusal_not_automatic_bar :
    refusalNotice refusalBase = .yes ∧
    indefiniteContinuation continuationBase = .yes := by
  decide

/-! ## Local kernel dependency audit commands -/


end CnLaw.Semantics.PropertyRenewal
