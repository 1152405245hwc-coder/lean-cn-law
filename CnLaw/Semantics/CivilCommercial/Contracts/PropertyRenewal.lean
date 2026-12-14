import Std
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Shared.ActionVocabulary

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

open CnLaw

/-! ## Versioned statutory sources
The edition is the Civil Code adopted on 2020-05-28, effective 2021-01-01.
The quotations are the four paragraphs, not paraphrases. -/

@[legal_source] def sourceArt947p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 947, "1"⟩
  quotation := "物业服务期限届满前，业主依法共同决定续聘的，应当与原物业服务人在合同期限届满前续订物业服务合同。"

@[legal_source] def sourceArt947p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 947, "2"⟩
  quotation := "物业服务期限届满前，物业服务人不同意续聘的，应当在合同期限届满前九十日书面通知业主或者业主委员会，但是合同对通知期限另有约定的除外。"

@[legal_source] def sourceArt948p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 948, "1"⟩
  quotation := "物业服务期限届满后，业主没有依法作出续聘或者另聘物业服务人的决定，物业服务人继续提供物业服务的，原物业服务合同继续有效，但是服务期限为不定期。"

@[legal_source] def sourceArt948p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 948, "2"⟩
  quotation := "当事人可以随时解除不定期物业服务合同，但是应当提前六十日书面通知对方。"

/-- Established, disproved, or insufficiently established. -/
@[legal_auxiliary "通用三值证据状态，不是法定行为或法定列举"]
inductive Evidence where
  | yes
  | no
  | unknown
  deriving DecidableEq, Repr

/-- Conjunction with explicit preservation of missing evidence. -/
@[legal_auxiliary "通用三值合取，不确定具体法律条件"]
def both : Evidence → Evidence → Evidence
  | .no, _ => .no
  | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .unknown

@[legal_auxiliary "通用三值否定，不确定具体法律条件"]
def negE : Evidence → Evidence
  | .yes => .no
  | .no => .yes
  | .unknown => .unknown

/-- Exact temporal relation to expiry, independently established. -/
@[legal_model, legal_non_action]
inductive Phase where
  | before
  | atExpiry
  | after
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "届满时点的边界对照，不是法条明列的时间条件"] Phase.atExpiry
attribute [legal_auxiliary "时间证据不足，不是法定时间条件"] Phase.unknown

@[legal_model]
def beforeE : Phase → Evidence
  | .before => .yes
  | .unknown => .unknown
  | _ => .no

@[legal_model]
def afterE : Phase → Evidence
  | .after => .yes
  | .unknown => .unknown
  | _ => .no

/-- Alternative reading for the endpoint of an agreed notice period. -/
@[legal_model]
def beforeOrAtE : Phase → Evidence
  | .before => .yes
  | .atExpiry => .yes
  | .after => .no
  | .unknown => .unknown

/-- The two express temporal conditions in the two articles. The exact
expiry point and missing chronology are model boundaries, not listed terms. -/
@[legal_model] def expiryPhaseBinding : LegalModel (List Phase) where
  reading := {
    source := sourceArt947p1
    methods := [.literal]
    conclusion := "届满前与届满后是两条分别明示的时间条件。"
    scopeNote := "只映射明示时间条件；恰逢届满与时间不明仍由原模型分别处理。"
    supporting := [⟨sourceArt948p1, .relatedProvision, "第948条第一款规定届满后条件。"⟩]
    externalFacts := ["实际届满时点及决定、通知或继续服务的时间。"] }
  expected := [.before, .after]

@[legal_model] def expiryPhaseMapping : LegalModel.EnumerationMapping expiryPhaseBinding where
  entries := [("届满前", [.before]), ("届满后", [.after])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- The statutory default and the contractual exception are categories,
not a statutory enumeration of allowed contractual day counts. -/
@[legal_model, legal_non_action] inductive NoticePeriodBasis where
  | statutory | agreed
  deriving DecidableEq, Repr

@[legal_model] def refusalPeriodBinding : LegalModel (List NoticePeriodBasis) where
  reading := {
    source := sourceArt947p2
    methods := [.literal]
    conclusion := "九十日为默认期间；依法适用的另约期间替代默认期间。"
    scopeNote := "只映射法定默认与另约例外两类，不把任何具体另约日数解释成原文明列。"
    externalFacts := ["是否适用另约以及具体约定日数。"] }
  expected := [.statutory, .agreed]

@[legal_model] def refusalPeriodMapping : LegalModel.EnumerationMapping refusalPeriodBinding where
  entries := [("九十日", [.statutory]), ("合同对通知期限另有约定", [.agreed])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/--
The agreed period is assumed to have been independently established
as legally applicable. Missing contractual evidence is not equivalent
to an established absence of an alternative agreement.
-/
@[legal_model, legal_non_action]
inductive NoticePeriod where
  | statutory
  | agreed (days : Nat)
  | unknown
  deriving DecidableEq, Repr

-- Only the missing-evidence constructor is not a statutory category.
-- Both substantive constructor heads are covered by representative input
-- projections below; their payloads are not statutory day counts.
attribute [legal_auxiliary "适用期间尚未核定的证据状态，不是法定明列词"] NoticePeriod.unknown

/-- The statutory categories are distinct from their externally established
payloads. Unknown evidence has no statutory category. -/
@[legal_model] def NoticePeriod.basis : NoticePeriod → Option NoticePeriodBasis
  | .statutory => some .statutory
  | .agreed _ => some .agreed
  | .unknown => none

/-- Source-bound representative input projections, not a decoder of legal
notice periods. The agreed 30 input is the existing thirtyDayNotice regression
witness; Article 947 does not prescribe that payload. The second component is
computed by the same basis projection used by refusalDays. -/
@[legal_model] def refusalPeriodInputBinding :
    LegalModel (List (NoticePeriod × Option NoticePeriodBasis)) where
  reading := {
    source := sourceArt947p2
    methods := [.literal]
    conclusion := "九十日对应法定默认期间；合同对通知期限另有约定对应适用另约期间这一类别。"
    scopeNote := "原构造器代表输入与其类别投影成对展示；agreed 30 取自原回归，仅为见证，不是法定、推定或默认日数。法定词项的类别解码仍使用 refusalPeriodMapping。"
    externalFacts := ["另约是否依法适用及实际约定日数须独立认定，不从代表输入或词项解码取得。"] }
  expected := [(.statutory, NoticePeriod.basis .statutory),
    (.agreed 30, NoticePeriod.basis (.agreed 30))]

@[legal_model] def refusalPeriodInputMapping :
    LegalModel.EnumerationMapping refusalPeriodInputBinding where
  entries := [("九十日", [(.statutory, some .statutory)]),
    ("合同对通知期限另有约定", [(.agreed 30, some .agreed)])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model]
def refusalDays (p : NoticePeriod) : Option Int :=
  match p.basis with
  | some .statutory => some 90
  | some .agreed =>
    match p with
    | .agreed days => some (Int.ofNat days)
    | _ => none
  | none => none

@[legal_model] def refusalDaysBinding : LegalModel (NoticePeriod → Option Int) :=
  ⟨refusalPeriodBinding.reading, refusalDays⟩

/-- The representative slice projects onto exactly the statutory categories.
Every agreed payload projects to the same category as the existing sample,
but the bound calculation always returns the actual input days. -/
theorem art947_period_input_projection (days : Nat) :
    refusalPeriodInputBinding.expected =
      [(.statutory, some .statutory),
        (.agreed 30, NoticePeriod.basis (.agreed days))] ∧
    refusalPeriodInputBinding.expected.map Prod.snd =
      refusalPeriodBinding.expected.map some ∧
    NoticePeriod.basis (.agreed days) = some .agreed ∧
    refusalDaysBinding.expected (.agreed days) = some (Int.ofNat days) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Lock the exact representative pairs and source terms in the kernel.
The generic decoder of this mapping returns representative pairs only;
it is not used to obtain a case input or an applicable period. -/
example : refusalPeriodInputMapping.entries =
    [("九十日", [(.statutory, some .statutory)]),
      ("合同对通知期限另有约定", [(.agreed 30, some .agreed)])] := rfl

example : NoticePeriod.basis .statutory = some .statutory := rfl
example (days : Nat) : NoticePeriod.basis (.agreed days) = some .agreed := rfl
example : NoticePeriod.basis .unknown = none := rfl

example : refusalDays .statutory = some 90 := rfl
example (days : Nat) : refusalDays (.agreed days) = some (Int.ofNat days) := rfl
example : refusalDays .unknown = none := rfl

/-- The original constructors and pattern matching remain available. The
actual source-bound calculation agrees with the original on every input. -/
example (p : NoticePeriod) : refusalDays p =
    (match p with
    | .statutory => some 90
    | .agreed days => some (Int.ofNat days)
    | .unknown => none) := by
  cases p <;> rfl

/-- Compatibility witness using the original inductive eliminator itself. -/
example (p : NoticePeriod) :
    NoticePeriod.rec (motive := fun _ => Option Int)
      (some 90) (fun days => some (Int.ofNat days)) none p = refusalDays p := by
  cases p <;> rfl

/--
Signed day interval, calculated externally under applicable
time-computation rules. Negative values represent reversed chronology.
-/
@[legal_auxiliary "通用整数期间比较，不选择任何法定期间"]
def leadCheck (lead required : Option Int) : Evidence :=
  match lead, required with
  | some l, some r =>
      if r ≤ l then .yes else .no
  | _, _ => .unknown

@[legal_auxiliary "通用整数比较命题，不选择任何法定期间"]
def Enough (lead required : Option Int) : Prop :=
  match lead, required with
  | some l, some r => r ≤ l
  | _, _ => False

@[legal_auxiliary "三值合取的纯逻辑引理"]
private theorem both_yes (a b : Evidence) :
    both a b = .yes ↔ a = .yes ∧ b = .yes := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定的纯逻辑引理"]
private theorem neg_yes (a : Evidence) :
    negE a = .yes ↔ a = .no := by
  cases a <;> decide

private theorem before_yes (p : Phase) :
    beforeE p = .yes ↔ p = .before := by
  cases p <;> decide

private theorem after_yes (p : Phase) :
    afterE p = .yes ↔ p = .after := by
  cases p <;> decide

@[legal_auxiliary "整数比较的通用逻辑引理"]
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

@[legal_model]
structure RenewalCase where
  lawfulJointRenewal : Evidence
  decisionPhase : Phase
  renewedWithOriginal : Evidence
  renewalPhase : Phase
  deriving Repr

/-- Paragraph 1: the duty to renew before expiry. -/
@[legal_model]
def renewalDuty (c : RenewalCase) : Evidence :=
  both c.lawfulJointRenewal (beforeE c.decisionPhase)

/--
Whether the paragraph 1 duty and its timely performance
are both established. This is not a contract-validity ruling.
-/
@[legal_model]
def renewalCompleted (c : RenewalCase) : Evidence :=
  both (renewalDuty c)
    (both c.renewedWithOriginal (beforeE c.renewalPhase))

/-- The two express recipient classes, not two actions. -/
@[legal_model, legal_non_action] inductive RefusalRecipient where
  | owners | committee
  deriving DecidableEq, Repr

@[legal_model] def refusalRecipientBinding : LegalModel (List RefusalRecipient) where
  reading := {
    source := sourceArt947p2
    methods := [.literal]
    conclusion := "书面拒续通知的明列对象为业主或者业主委员会。"
    scopeNote := "不将或者解释为必须同时通知；实际对象身份及通知事实需外部认定。"
    externalFacts := ["通知是否到达相应业主或业主委员会。"] }
  expected := [.owners, .committee]

@[legal_model] def refusalRecipientMapping : LegalModel.EnumerationMapping refusalRecipientBinding where
  entries := [("业主", [.owners]), ("业主委员会", [.committee])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- Optional typed refinement of the original combined recipient evidence.
One established listed recipient suffices; unknown is not a negative fact. -/
@[legal_model] def refusalRecipientEvidence (e : RefusalRecipient → Evidence) : Evidence :=
  negE (refusalRecipientBinding.expected.foldr (fun r rest => both (negE (e r)) rest) .yes)

@[legal_model]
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
@[legal_model]
def refusalDuty (c : RefusalCase) : Evidence :=
  both c.providerRefuses (beforeE c.refusalPhase)

/-- Written notice, proper recipient and applicable minimum period. -/
@[legal_model]
def refusalNoticeCore (c : RefusalCase) : Evidence :=
  both c.writtenNotice
    (both c.ownersOrCommittee
      (leadCheck c.noticeLeadDays (refusalDays c.period)))

/-- The actual notice core uses the original payload, never the
representative 30-day input. This holds for every case and every day count. -/
theorem art947_agreed_notice_actual_days (c : RefusalCase) (days : Nat) :
    refusalNoticeCore { c with period := .agreed days } =
      both c.writtenNotice
        (both c.ownersOrCommittee
          (leadCheck c.noticeLeadDays (some (Int.ofNat days)))) := rfl

/-- Strict reading: notice must also precede expiry. -/
@[legal_model]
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
@[legal_model]
def refusalNoticeAlternative (c : RefusalCase) : Evidence :=
  if c.period = .agreed 0 ∧ c.noticeLeadDays = some 0 then
    both (refusalDuty c)
      (both (beforeOrAtE c.noticePhase) (refusalNoticeCore c))
  else
    refusalNotice c

/-- Evaluate the existing strict judgment from separately established
recipient evidence, without changing the existing case interface. -/
@[legal_model] def refusalNoticeForRecipients (c : RefusalCase)
    (e : RefusalRecipient → Evidence) : Evidence :=
  refusalNotice { c with ownersOrCommittee := refusalRecipientEvidence e }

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

/-- The two distinct subjects of the owners' decision in Article 948(1). -/
@[legal_model, legal_action] inductive SelectionAction where
  | renew | replace
  deriving DecidableEq, Repr

@[legal_model] def selectionActionBinding : LegalModel (List SelectionAction) where
  reading := {
    source := sourceArt948p1
    methods := [.literal]
    conclusion := "分别核对续聘与另聘物业服务人的决定，二者均无方进入继续服务路径。"
    scopeNote := "明列决定内容；不认定表决效力，也不把两类选聘决定合并。"
    externalFacts := ["两类依法决定是否存在。"] }
  expected := [.renew, .replace]

@[legal_model] def selectionActionMapping : LegalModel.EnumerationMapping selectionActionBinding where
  entries := [("续聘", [.renew]), ("另聘物业服务人", [.replace])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- The shared vocabulary abstracts appointment only; the local distinction
between reappointing the incumbent and appointing another remains intact. -/
@[legal_model] def selectionSharedAction : SelectionAction → List CnLaw.Semantics.Shared.ActionVocabulary.Action
  | .renew => [.appoint]
  | .replace => [.appoint]

@[legal_model] def selectionSharedActionBinding :
    LegalModel (SelectionAction → List CnLaw.Semantics.Shared.ActionVocabulary.Action) where
  reading := {
    source := sourceArt948p1
    methods := [.literal]
    conclusion := "续聘及另聘均具有选聘行为成分，具体对象由本地类型分别表示。"
    scopeNote := "共享抽象不表示两种决定相同，不推出任何新增权限或有效性。" }
  expected := selectionSharedAction

@[legal_model]
structure ContinuationCase where
  observationPhase : Phase
  lawfulRenewalDecision : Evidence
  lawfulReplacementDecision : Evidence
  continuedService : Evidence
  deriving Repr

/-- Each typed action reads the original, independent evidence field. -/
@[legal_model] def selectionEvidence (c : ContinuationCase) : SelectionAction → Evidence
  | .renew => c.lawfulRenewalDecision
  | .replace => c.lawfulReplacementDecision

/--
Paragraph 1: the original contract continues with an indefinite term.

This describes formation of the statutory continuation status at
the relevant observation point, not its irreversible persistence.
-/
@[legal_model]
def indefiniteContinuation (c : ContinuationCase) : Evidence :=
  both (afterE c.observationPhase)
    (selectionActionBinding.expected.foldr
      (fun a rest => both (negE (selectionEvidence c a)) rest)
      c.continuedService)

/-- The typed decision enumeration computes exactly the original judgment. -/
example (c : ContinuationCase) :
    indefiniteContinuation c =
      both (afterE c.observationPhase)
        (both (negE c.lawfulRenewalDecision)
          (both (negE c.lawfulReplacementDecision) c.continuedService)) := rfl

@[legal_model]
structure TerminationCase where
  indefiniteAtExercise : Evidence
  byContractParty : Evidence
  writtenNotice : Evidence
  notifiedCounterparty : Evidence
  noticeLeadDays : Option Int
  deriving Repr

/-- Paragraph 2: either party may exercise the termination right. -/
@[legal_model]
def terminationRight (c : TerminationCase) : Evidence :=
  both c.indefiniteAtExercise c.byContractParty

/--
Compliance with the express 60-day written-notice requirement.

The proposed termination date is used for the interval calculation.
This function does not determine the actual legal termination date.
-/
@[legal_model]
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
  simp [indefiniteContinuation, selectionActionBinding, selectionEvidence, terminationRight,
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
  simp [indefiniteContinuation, selectionActionBinding, selectionEvidence, hp, hr, hn, hs,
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
  simp [indefiniteContinuation, selectionActionBinding, selectionEvidence, hp, hr, hn, hs,
    afterE, negE, both]

/-! ## Source-bound executable judgments
The readings describe the existing judgments, not acceptance of a candidate. -/

@[legal_model] def renewalBinding : LegalModel ((RenewalCase → Evidence) × (RenewalCase → Evidence)) where
  reading := {
    source := sourceArt947p1
    methods := [.literal]
    conclusion := "届满前依法共同决定续聘触发续订要求；届满前与原物业实际续订单独核验。"
    scopeNote := "不判断强制缔约、表决效力或合同效力；拒续义务另行判断。"
    supporting := [⟨sourceArt947p2, .relatedProvision, "同条第二款的拒续通知义务与续订要求分别核验。"⟩]
    externalFacts := ["依法共同决定、原物业身份、续订事实与相应时间。"] }
  expected := (renewalDuty, renewalCompleted)

@[legal_model] def refusalBinding : LegalModel
    ((RefusalCase → Evidence) × (RefusalCase → Evidence) × (RefusalCase → Evidence) ×
      (RefusalCase → (RefusalRecipient → Evidence) → Evidence)) where
  reading := {
    source := sourceArt947p2
    methods := [.literal]
    conclusion := "届满前拒续触发书面通知义务；严格读法要求届满前、对象适格及达到适用期间。"
    scopeNote := "严格读法为待复核解释，不以通知不满足推定合同续订或解除效果。"
    assumptions := ["期间按外部认定的整数日比较，时点与日数指向同一通知。"]
    externalFacts := ["拒续时点、书面形式、对象、送达时点及适用的约定期间。"] }
  expected := (refusalDuty, refusalNoticeCore, refusalNotice, refusalNoticeForRecipients)

@[legal_model] def continuationBinding : LegalModel (ContinuationCase → Evidence) where
  reading := {
    source := sourceArt948p1
    methods := [.literal]
    conclusion := "届满后两类依法决定均无且原物业继续服务，原合同继续有效且期限不定。"
    scopeNote := "仅判断不定期继续形成，不判断其永久存续或第950条过渡服务。"
    externalFacts := ["届满时间、两类决定及原物业实际继续提供服务。"] }
  expected := indefiniteContinuation

@[legal_model] def terminationBinding : LegalModel
    ((TerminationCase → Evidence) × (TerminationCase → Evidence)) where
  reading := {
    source := sourceArt948p2
    methods := [.literal]
    conclusion := "不定期物业合同当事人的解除权与提前六十日书面通知对方的要求分别判断。"
    scopeNote := "核验60日文本基准，不认定不足通知的法律效果、实际解除日或另约效力。"
    externalFacts := ["行使时合同状态、当事人身份、书面形式、对方及拟解除提前日数。"] }
  expected := (terminationRight, terminationNotice)

/-! ## Universal notice-period boundaries -/

/-- Inclusive minimum-period comparison over exact integers. -/
@[legal_auxiliary "任意整数阈值的算术边界，不选择法定期限"]
theorem notice_period_boundary (n : Int) :
    leadCheck (some (n - 1)) (some n) = .no ∧
    leadCheck (some n) (some n) = .yes ∧
    leadCheck (some (n + 1)) (some n) = .yes := by
  have h₁ : ¬ n ≤ n - 1 := by omega
  have h₂ : n ≤ n + 1 := by omega
  simp [leadCheck, h₁, h₂]

/-- Missing date evidence cannot satisfy a known notice period. -/
@[legal_auxiliary "通用期间输入缺证的计算性质，不选择法定期限"]
theorem notice_missing_date (n : Int) :
    leadCheck none (some n) = .unknown := by
  rfl

/-! ## Executable regression witnesses -/

@[legal_auxiliary "合成续聘回归事实，不是法律规则"]
def renewalBase : RenewalCase :=
  { lawfulJointRenewal := .yes
    decisionPhase := .before
    renewedWithOriginal := .yes
    renewalPhase := .before }

@[legal_auxiliary "合成拒续回归事实，不是法律规则"]
def refusalBase : RefusalCase :=
  { providerRefuses := .yes
    refusalPhase := .before
    writtenNotice := .yes
    ownersOrCommittee := .yes
    noticePhase := .before
    noticeLeadDays := some 90
    period := .statutory }

@[legal_auxiliary "合成继续服务回归事实，不是法律规则"]
def continuationBase : ContinuationCase :=
  { observationPhase := .after
    lawfulRenewalDecision := .no
    lawfulReplacementDecision := .no
    continuedService := .yes }

@[legal_auxiliary "合成解除通知回归事实，不是法律规则"]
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

@[legal_auxiliary "合成30日通知事实，不是法定期间"]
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

/-- Identical category projections do not make different agreed periods
interchangeable in the actual notice judgment. -/
example :
    NoticePeriod.basis (.agreed 0) = NoticePeriod.basis (.agreed 30) ∧
    NoticePeriod.basis (.agreed 30) = NoticePeriod.basis (.agreed 31) ∧
    refusalDays (.agreed 0) = some 0 ∧
    refusalDays (.agreed 30) = some 30 ∧
    refusalDays (.agreed 31) = some 31 ∧
    refusalNotice { thirtyDayNotice with period := .agreed 0 } = .yes ∧
    refusalNotice { thirtyDayNotice with period := .agreed 30 } = .yes ∧
    refusalNotice { thirtyDayNotice with period := .agreed 31 } = .no ∧
    NoticePeriod.basis .unknown = none ∧
    refusalNotice { thirtyDayNotice with period := .unknown } = .unknown := by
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

@[legal_auxiliary "合成解释分歧见证，不认定零日约定有效"]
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
@[legal_model]
def agreedNoticeDomain (c : RefusalCase) : Prop :=
  refusalDuty c = .yes ∧ ∃ days, c.period = .agreed days

@[legal_model]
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

@[legal_model]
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

/-- Bind the original unverified candidate objects and their actual
applicability/holding predicates without changing their status. -/
@[legal_model] def strictNoticeCandidateBinding : LegalModel (Candidate RefusalCase) where
  reading := {
    source := sourceArt947p2
    methods := [.literal]
    conclusion := "严格候选解释：另约只改变提前日数，通知仍须在届满前。"
    scopeNote := "限已确认届满前拒续且另约期间适用的共同域；未采纳。"
    externalFacts := ["另约适用性及同一通知的时点和提前日数。"] }
  expected := strictNoticeCandidate

@[legal_model] def endpointNoticeCandidateBinding : LegalModel
    (Candidate RefusalCase × (RefusalCase → Evidence)) where
  reading := {
    source := sourceArt947p2
    methods := [.literal]
    conclusion := "端点候选解释：仅适用另约零日且实际提前零日时可包含恰逢届满。"
    scopeNote := "限共同适用域；其他输入仍采用严格读法；未采纳，不认定零日约定有效。"
    assumptions := ["通知时点与提前日数须来自同一事件，冲突证据须先复核。"]
    externalFacts := ["另约零日依法适用及实际通知时间。"] }
  expected := (endpointNoticeCandidate, refusalNoticeAlternative)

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

/-- Boundary comparison for both readings on a consistent zero-day agreement.
The before case has a positive lead and the after case has a negative lead. -/
example :
    refusalNotice { zeroDayEndpoint with noticePhase := .before, noticeLeadDays := some 1 } = .yes ∧
    refusalNoticeAlternative { zeroDayEndpoint with noticePhase := .before, noticeLeadDays := some 1 } = .yes ∧
    refusalNotice zeroDayEndpoint = .no ∧
    refusalNoticeAlternative zeroDayEndpoint = .yes ∧
    refusalNotice { zeroDayEndpoint with noticePhase := .after, noticeLeadDays := some (-1) } = .no ∧
    refusalNoticeAlternative
      { zeroDayEndpoint with noticePhase := .after, noticeLeadDays := some (-1) } = .no := by
  decide

/-- Typed recipient refinement retains the original strict notice judgment. -/
example : refusalNoticeForRecipients refusalBase (fun r => match r with
    | .owners => .yes
    | .committee => .no) = .yes := by decide
example : refusalNoticeForRecipients refusalBase (fun r => match r with
    | .owners => .no
    | .committee => .yes) = .yes := by decide
example : refusalNoticeForRecipients refusalBase (fun _ => .no) = .no := by decide
example : refusalNoticeForRecipients refusalBase (fun r => match r with
    | .owners => .unknown
    | .committee => .no) = .unknown := by decide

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
