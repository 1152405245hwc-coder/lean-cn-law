import Std
import CnLaw.Kernel.Interpretation

/-!
# Commission possession, safekeeping and disposal

PRC Civil Code, Articles 953 and 954.
Adopted 2020-05-28; effective 2021-01-01.
Official source:
https://www.court.gov.cn/zixun/xiangqing/233181.html

The scope is an established commission contract.
Article 953 concerns possession and proper safekeeping.
Article 954 concerns conditions existing at delivery and
two alternative statutory grounds for disposal.

Findings are externally established legal facts.
Unknown evidence is not treated as a negative finding.
No monetary award or fixed contact deadline is inferred.
-/

namespace CnLaw.Semantics.CommissionDisposal

/-- A finding is established, negated, or unresolved. -/
inductive Finding where
  | no
  | unknown
  | yes
  deriving DecidableEq, Repr

/-- Consent concerns the particular proposed disposal.
Explicit refusal is distinguished from absence of consent. -/
inductive Consent where
  | granted
  | refused
  | notObtained
  | unknown
  deriving DecidableEq, Repr

def andF (a b : Finding) : Finding :=
  match a with
  | .no => .no
  | .yes => b
  | .unknown =>
    match b with
    | .no => .no
    | _ => .unknown

def orF (a b : Finding) : Finding :=
  match a with
  | .yes => .yes
  | .no => b
  | .unknown =>
    match b with
    | .yes => .yes
    | _ => .unknown

def notF (a : Finding) : Finding :=
  match a with
  | .yes => .no
  | .no => .yes
  | .unknown => .unknown

def consentFinding (c : Consent) : Finding :=
  match c with
  | .granted => .yes
  | .refused => .no
  | .notObtained => .no
  | .unknown => .unknown

theorem andF_yes_iff (a b : Finding) :
    andF a b = .yes ↔
      a = .yes ∧ b = .yes := by
  cases a <;> cases b <;> decide

theorem orF_yes_iff (a b : Finding) :
    orF a b = .yes ↔
      a = .yes ∨ b = .yes := by
  cases a <;> cases b <;> decide

theorem notF_yes_iff (a : Finding) :
    notF a = .yes ↔ a = .no := by
  cases a <;> decide

theorem consent_yes_iff (c : Consent) :
    consentFinding c = .yes ↔
      c = .granted := by
  cases c <;> decide

/-- Article 953: possession triggers the safekeeping duty.

Possession and proper care concern the relevant period
under examination, not necessarily the present moment.
-/
def careDuty (possesses : Finding) : Finding :=
  possesses

/-- Nonperformance of the Article 953 duty.
This is not a determination of damages or final liability.
-/
def careBreach (possesses properCare : Finding) : Finding :=
  andF possesses (notF properCare)

/-- Article 954: actual delivery and at least one of the
three conditions existing at delivery.

A later-arising defect alone does not establish this
particular statutory ground.
-/
def qualifies
    (delivered defectAtDelivery rotProneAtDelivery
      deteriorationProneAtDelivery : Finding) : Finding :=
  andF delivered
    (orF defectAtDelivery
      (orF rotProneAtDelivery deteriorationProneAtDelivery))

/-- Article 954: textual two-route construction.

The consent route and the reasonable-disposal route
are alternative grounds.

`cannotContactTimely` is an externally established
inability to contact the principal in time. Mere failure
to obtain consent is insufficient to establish it.

`reasonableDisposal` concerns the particular disposal
under examination, not merely the existence of urgency.

A negative result excludes only this Article 954 ground.
A positive result is not a finding of overall validity.
-/
def disposal
    (delivered defectAtDelivery rotProneAtDelivery
      deteriorationProneAtDelivery : Finding)
    (consent : Consent)
    (cannotContactTimely reasonableDisposal : Finding) :
    Finding :=
  andF
    (qualifies delivered defectAtDelivery
      rotProneAtDelivery deteriorationProneAtDelivery)
    (orF (consentFinding consent)
      (andF cannotContactTimely reasonableDisposal))

/-- Review-sensitive alternative.

Where an express refusal remains relevant and the
textual construction would otherwise permit disposal,
reserve the effect of that refusal for legal review.

This is an interpretive alternative, not a purported
additional express requirement of Article 954.
-/
def refusalAware
    (delivered defectAtDelivery rotProneAtDelivery
      deteriorationProneAtDelivery : Finding)
    (consent : Consent)
    (cannotContactTimely reasonableDisposal : Finding) :
    Finding :=
  let result := disposal delivered defectAtDelivery
    rotProneAtDelivery deteriorationProneAtDelivery
    consent cannotContactTimely reasonableDisposal
  match consent with
  | .refused =>
    match result with
    | .yes => .unknown
    | _ => result
  | _ => result

/-- Representative universal theorem for Article 953. -/
theorem art953_iff (p k : Finding) :
    (careDuty p = .yes ↔ p = .yes) ∧
    (careBreach p k = .yes ↔
      p = .yes ∧ k = .no) := by
  simp [careDuty, careBreach, andF_yes_iff, notF_yes_iff]

/-- Representative universal theorem for Article 954. -/
theorem art954_iff
    (d a b c : Finding) (s : Consent)
    (u r : Finding) :
    disposal d a b c s u r = .yes ↔
      d = .yes ∧
      (a = .yes ∨ b = .yes ∨ c = .yes) ∧
      (s = .granted ∨
        (u = .yes ∧ r = .yes)) := by
  simp only [disposal, qualifies, andF_yes_iff,
    orF_yes_iff, consent_yes_iff, and_assoc]

/-- Absence of possession excludes the specific
Article 953 duty and its nonperformance. -/
theorem no_possession (k : Finding) :
    careDuty .no = .no ∧
    careBreach .no k = .no :=
  ⟨rfl, rfl⟩

/-- The duty persists even where it has been performed. -/
theorem care_performance_boundary :
    careDuty .yes = .yes ∧
    careBreach .yes .yes = .no ∧
    careBreach .yes .no = .yes ∧
    careBreach .yes .unknown = .unknown :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Consent independently supplies the Article 954
authorization route for a qualifying delivery. -/
theorem consent_route
    (d a b c u r : Finding)
    (h : qualifies d a b c = .yes) :
    disposal d a b c .granted u r = .yes := by
  simp [disposal, h, consentFinding, orF, andF]

/-- With a qualifying delivery and no obtained consent,
both emergency-route findings remain necessary. -/
theorem emergency_route
    (d a b c u r : Finding)
    (h : qualifies d a b c = .yes) :
    disposal d a b c .notObtained u r =
      andF u r := by
  simp [disposal, h, consentFinding, orF, andF]

/-- Each delivery condition is independently sufficient
for the material-condition component. -/
theorem delivery_alternatives :
    qualifies .yes .yes .no .no = .yes ∧
    qualifies .yes .no .yes .no = .yes ∧
    qualifies .yes .no .no .yes = .yes :=
  ⟨rfl, rfl, rfl⟩

/-- Neither consent nor inability to contact the principal
substitutes for the qualifying delivery conditions. -/
theorem delivery_boundary
    (a b c u r : Finding) (s : Consent) :
    disposal .no a b c s u r = .no ∧
    disposal .yes .no .no .no s u r = .no :=
  ⟨rfl, rfl⟩

/-- Changing only the inability to contact, with all
other facts fixed, changes the emergency permission. -/
theorem contact_boundary :
    disposal .yes .yes .no .no
      .notObtained .yes .yes = .yes ∧
    disposal .yes .yes .no .no
      .notObtained .no .yes = .no ∧
    disposal .yes .yes .no .no
      .notObtained .unknown .yes = .unknown :=
  ⟨rfl, rfl, rfl⟩

/-- Inability to contact does not excuse an unreasonable
disposal under the emergency route. -/
theorem reasonableness_boundary :
    disposal .yes .yes .no .no
      .notObtained .yes .yes = .yes ∧
    disposal .yes .yes .no .no
      .notObtained .yes .no = .no ∧
    disposal .yes .yes .no .no
      .notObtained .yes .unknown = .unknown :=
  ⟨rfl, rfl, rfl⟩

/-- Timely contact without consent does not establish
Article 954 permission merely because disposal is useful.
-/
theorem consent_boundary :
    disposal .yes .yes .no .no
      .granted .no .no = .yes ∧
    disposal .yes .yes .no .no
      .notObtained .no .no = .no ∧
    disposal .yes .yes .no .no
      .unknown .no .no = .unknown :=
  ⟨rfl, rfl, rfl⟩

/-- Unknown evidence remains unresolved where it is
material, but need not defeat an independent sufficient
statutory route. -/
theorem unknown_boundary :
    careDuty .unknown = .unknown ∧
    careBreach .unknown .no = .unknown ∧
    disposal .unknown .yes .no .no
      .granted .no .no = .unknown ∧
    disposal .yes .unknown .no .no
      .granted .no .no = .unknown ∧
    disposal .yes .yes .no .no
      .unknown .yes .yes = .yes ∧
    disposal .yes .yes .no .no
      .granted .yes .unknown = .yes :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Disposal permission and a safekeeping breach
can coexist. Permission does not erase the breach. -/
theorem permission_with_breach :
    disposal .yes .yes .no .no
      .notObtained .yes .yes = .yes ∧
    careDuty .yes = .yes ∧
    careBreach .yes .no = .yes :=
  ⟨rfl, rfl, rfl⟩

/-- The two interpretations coincide for non-refusal
consent states. Only express refusal triggers the
additional review-sensitive branch. -/
theorem refusal_other
    (d a b c u r : Finding) (s : Consent)
    (h : s ≠ .refused) :
    refusalAware d a b c s u r =
      disposal d a b c s u r := by
  cases s with
  | granted => rfl
  | refused => exact (h rfl).elim
  | notObtained => rfl
  | unknown => rfl

/-- Universal characterization of the interpretive
difference for an express refusal. -/
theorem refusal_review
    (d a b c u r : Finding)
    (h : disposal d a b c .refused u r = .yes) :
    refusalAware d a b c .refused u r =
      .unknown := by
  simp [refusalAware, h]

/-- Concrete non-vacuous witness of the difference.
Only the consent/refusal state changes between the
ordinary emergency scenario and the disputed one.
-/
theorem refusal_boundary :
    disposal .yes .yes .no .no
      .refused .yes .yes = .yes ∧
    refusalAware .yes .yes .no .no
      .refused .yes .yes = .unknown ∧
    refusalAware .yes .yes .no .no
      .notObtained .yes .yes = .yes :=
  ⟨rfl, rfl, rfl⟩

open CnLaw.Interpretation

/-- Keep the full three-valued record when comparing grounds for permission. -/
structure DisposalFacts where
  delivered : Finding
  defect : Finding
  rotProne : Finding
  deteriorationProne : Finding
  consent : Consent
  cannotContactTimely : Finding
  reasonable : Finding
  deriving Repr

/-- Shared comparison domain only. The original functions still handle
negative and unresolved delivery conditions. -/
def qualifyingDelivery (f : DisposalFacts) : Prop :=
  qualifies f.delivered f.defect f.rotProne f.deteriorationProne = .yes

/-- The proposition asks only whether permission can be affirmed.
Its negation does not establish a prohibition. -/
def textualCandidate : Candidate DisposalFacts where
  id := "commission-disposal-textual"
  provisionId := "cn_03_001:954"
  methods := [.literal]
  basis := {
    kind := .counterfactualOrDraft
    sourceTitle := "Art. 954 independent routes to permission"
    scopeNote := "Analytical comparison pending legal review."
  }
  status := .unverified
  applies := qualifyingDelivery
  holds := fun f => disposal f.delivered f.defect f.rotProne f.deteriorationProne
    f.consent f.cannotContactTimely f.reasonable = .yes

def refusalCandidate : Candidate DisposalFacts where
  id := "commission-disposal-refusal"
  provisionId := "cn_03_001:954"
  methods := [.systematic]
  basis := {
    kind := .counterfactualOrDraft
    sourceTitle := "Art. 954 read with Arts. 922 and 960 on instructions"
    scopeNote := "Review the continuing effect of a prior express refusal."
  }
  status := .unverified
  applies := qualifyingDelivery
  holds := fun f => refusalAware f.delivered f.defect f.rotProne f.deteriorationProne
    f.consent f.cannotContactTimely f.reasonable = .yes

/-- A relevant earlier refusal followed by an inability to contact in time.
The alternative result is explicitly unresolved, not a negative finding. -/
theorem refusal_disagreement :
    DisagreeOn qualifyingDelivery textualCandidate.holds refusalCandidate.holds := by
  refine ⟨⟨.yes, .yes, .no, .no, .refused, .yes, .yes⟩, rfl,
    Or.inl ⟨refusal_boundary.1, ?_⟩⟩
  change ¬ refusalAware .yes .yes .no .no .refused .yes .yes = .yes
  rw [refusal_boundary.2.1]
  decide

theorem candidates_not_current :
    textualCandidate.isCurrent = false ∧ refusalCandidate.isCurrent = false :=
  ⟨rfl, rfl⟩

end CnLaw.Semantics.CommissionDisposal
