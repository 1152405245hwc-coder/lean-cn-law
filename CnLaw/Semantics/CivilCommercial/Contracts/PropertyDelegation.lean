import Std

/-!
# Property service delegation and performance
Civil Code of the PRC, Articles 941–943.
Effective from 2021-01-01.

S1: Special-service delegation and prohibited total delegation.
S2: Common-property maintenance, safety, unlawful conduct,
    disclosure and organizational reporting.

This module evaluates externally established facts.
It does not determine damages, joint liability, contract invalidity,
administrative enforcement powers or disputed evidentiary standards.
-/

namespace CnLaw.Semantics.PropertyDelegation

/-- An established affirmative, negative or unresolved finding. -/
inductive Fact where
  | yes
  | no
  | unknown
  deriving Repr, DecidableEq

/-- Three-valued conjunction: established failure dominates uncertainty. -/
def both : Fact → Fact → Fact
  | .no, _ => .no
  | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .unknown

def conjoin : List Fact → Fact
  | [] => .yes
  | x :: xs => both x (conjoin xs)

theorem both_yes_iff (a b : Fact) :
    both a b = .yes ↔ a = .yes ∧ b = .yes := by
  cases a <;> cases b <;> decide

/-- Conditional duty assessment, distinct from affirmative compliance. -/
inductive DutyCheck where
  | met
  | unmet
  | undetermined
  | notTriggered
  deriving Repr, DecidableEq

def checkWhen : Fact → Fact → DutyCheck
  | .no, _ => .notTriggered
  | .unknown, _ => .undetermined
  | .yes, .yes => .met
  | .yes, .no => .unmet
  | .yes, .unknown => .undetermined

theorem checkWhen_met_iff (trigger performance : Fact) :
    checkWhen trigger performance = .met ↔
      trigger = .yes ∧ performance = .yes := by
  cases trigger <;> cases performance <;> decide

theorem checkWhen_boundary (performance : Fact) :
    checkWhen .no performance = .notTriggered ∧
    checkWhen .unknown performance = .undetermined := by
  constructor <;> rfl

/-! ## S1 — Article 941 -/

/-- Recipient of the particular delegated service under examination. -/
inductive Recipient where
  | professionalOrganization
  | otherThirdParty
  | notThirdParty
  | unknown
  deriving Repr, DecidableEq

def thirdParty : Recipient → Fact
  | .professionalOrganization => .yes
  | .otherThirdParty => .yes
  | .notThirdParty => .no
  | .unknown => .unknown

/--
Arrangement-wide finding concerning all services which the
property service provider is obliged to provide.

The two prohibited forms already include delegation to third parties.
Classification is external; no percentage threshold is imposed.
-/
inductive OverallArrangement where
  | notTotalDelegation
  | totalDelegation
  | splitTotalDelegation
  | unknown
  deriving Repr, DecidableEq

/--
Whether Article 941 paragraph 1 establishes the provider's
responsibility to owners for the particular delegated matter.

specialPart includes the finding that the matter is a partial
specialized service within the property service area.

A negative result does not exclude other grounds of responsibility.
-/
def responsibilityToOwners
    (specialPart : Fact) (recipient : Recipient) : Fact :=
  both specialPart (thirdParty recipient)

/-- Whether the overall arrangement falls under Article 941 paragraph 2. -/
def totalDelegationProhibited : OverallArrangement → Fact
  | .notTotalDelegation => .no
  | .totalDelegation => .yes
  | .splitTotalDelegation => .yes
  | .unknown => .unknown

/--
The particular-service responsibility and arrangement-wide prohibition
are independent statutory inquiries.
-/
theorem art941_rules
    (specialPart : Fact)
    (recipient : Recipient)
    (arrangement : OverallArrangement) :
    (responsibilityToOwners specialPart recipient = .yes ↔
      specialPart = .yes ∧
      (recipient = .professionalOrganization ∨
       recipient = .otherThirdParty)) ∧
    (totalDelegationProhibited arrangement = .yes ↔
      arrangement = .totalDelegation ∨
      arrangement = .splitTotalDelegation) := by
  cases specialPart <;> cases recipient <;>
    cases arrangement <;> decide

/-- A prohibited overall arrangement does not erase the particular duty. -/
theorem art941_split_preserves_responsibility
    (recipient : Recipient) :
    thirdParty recipient = .yes →
      responsibilityToOwners .yes recipient = .yes ∧
      totalDelegationProhibited .splitTotalDelegation = .yes := by
  cases recipient <;> decide

/-- Single-variable comparisons and unresolved-evidence boundaries. -/
theorem art941_cases :
    responsibilityToOwners .yes .professionalOrganization = .yes ∧
    responsibilityToOwners .yes .otherThirdParty = .yes ∧
    responsibilityToOwners .yes .notThirdParty = .no ∧
    responsibilityToOwners .no .professionalOrganization = .no ∧
    responsibilityToOwners .unknown .professionalOrganization = .unknown ∧
    responsibilityToOwners .yes .unknown = .unknown ∧
    totalDelegationProhibited .notTotalDelegation = .no ∧
    totalDelegationProhibited .totalDelegation = .yes ∧
    totalDelegationProhibited .splitTotalDelegation = .yes ∧
    totalDelegationProhibited .unknown = .unknown := by
  decide

/-! ## S2a — Article 942 paragraph 1 -/

/--
Each field records whether the corresponding obligation has been
adequately addressed according to the agreement, property use
and applicable law.

A finding of no applicable work for a particular service category
must be externally justified; missing evidence is unknown.
Safety concerns reasonable measures, not guaranteed outcomes.
-/
structure ServiceEvidence where
  repair : Fact
  upkeep : Fact
  cleaning : Fact
  greening : Fact
  commonPropertyOperation : Fact
  basicOrder : Fact
  personalSafety : Fact
  propertySafety : Fact
  deriving Repr, DecidableEq

def safetyMeasures (s : ServiceEvidence) : Fact :=
  both s.personalSafety s.propertySafety

def serviceCheck (s : ServiceEvidence) : Fact :=
  conjoin [
    s.repair,
    s.upkeep,
    s.cleaning,
    s.greening,
    s.commonPropertyOperation,
    s.basicOrder,
    s.personalSafety,
    s.propertySafety
  ]

theorem art942_safety (s : ServiceEvidence) :
    safetyMeasures s = .yes ↔
      s.personalSafety = .yes ∧ s.propertySafety = .yes := by
  simp [safetyMeasures, both_yes_iff]

/-! ## S2b — Article 942 paragraph 2 -/

structure ViolationEvidence where
  inServiceArea : Fact
  coveredViolation : Fact
  timelyReasonableStopping : Fact
  reportToCompetentAuthority : Fact
  assistHandling : Fact
  deriving Repr, DecidableEq

/--
coveredViolation concerns conduct violating applicable laws or
regulations, including public security, environmental protection
and fire safety requirements.

It is not limited to those three examples.
-/
def violationTrigger (v : ViolationEvidence) : Fact :=
  both v.inServiceArea v.coveredViolation

def stoppingCheck (v : ViolationEvidence) : DutyCheck :=
  checkWhen (violationTrigger v) v.timelyReasonableStopping

def authorityReportCheck (v : ViolationEvidence) : DutyCheck :=
  checkWhen (violationTrigger v) v.reportToCompetentAuthority

def assistanceCheck (v : ViolationEvidence) : DutyCheck :=
  checkWhen (violationTrigger v) v.assistHandling

def violationResponse (v : ViolationEvidence) : DutyCheck :=
  checkWhen (violationTrigger v)
    (conjoin [
      v.timelyReasonableStopping,
      v.reportToCompetentAuthority,
      v.assistHandling
    ])

/-- The three response duties have distinct performance conditions. -/
theorem art942_individual (v : ViolationEvidence) :
    (stoppingCheck v = .met ↔
      v.inServiceArea = .yes ∧
      v.coveredViolation = .yes ∧
      v.timelyReasonableStopping = .yes) ∧
    (authorityReportCheck v = .met ↔
      v.inServiceArea = .yes ∧
      v.coveredViolation = .yes ∧
      v.reportToCompetentAuthority = .yes) ∧
    (assistanceCheck v = .met ↔
      v.inServiceArea = .yes ∧
      v.coveredViolation = .yes ∧
      v.assistHandling = .yes) := by
  simp [stoppingCheck, authorityReportCheck, assistanceCheck,
    violationTrigger, checkWhen_met_iff, both_yes_iff, and_assoc]

/-- Representative theorem covering both paragraphs of Article 942. -/
theorem art942_rules
    (s : ServiceEvidence) (v : ViolationEvidence) :
    (serviceCheck s = .yes ↔
      s.repair = .yes ∧
      s.upkeep = .yes ∧
      s.cleaning = .yes ∧
      s.greening = .yes ∧
      s.commonPropertyOperation = .yes ∧
      s.basicOrder = .yes ∧
      s.personalSafety = .yes ∧
      s.propertySafety = .yes) ∧
    (violationResponse v = .met ↔
      v.inServiceArea = .yes ∧
      v.coveredViolation = .yes ∧
      v.timelyReasonableStopping = .yes ∧
      v.reportToCompetentAuthority = .yes ∧
      v.assistHandling = .yes) := by
  simp [serviceCheck, violationResponse, violationTrigger,
    conjoin, both_yes_iff, checkWhen_met_iff, and_assoc]

/-- No applicable violation must not be reported as affirmative compliance. -/
theorem art942_response_boundary (v : ViolationEvidence) :
    violationResponse { v with inServiceArea := .no } =
      .notTriggered ∧
    violationResponse { v with coveredViolation := .no } =
      .notTriggered := by
  cases v.inServiceArea <;> simp [violationResponse, violationTrigger, both, checkWhen]

def completeService : ServiceEvidence :=
  ⟨.yes, .yes, .yes, .yes, .yes, .yes, .yes, .yes⟩

def completeResponse : ViolationEvidence :=
  ⟨.yes, .yes, .yes, .yes, .yes⟩

theorem art942_service_cases :
    serviceCheck completeService = .yes ∧
    serviceCheck
      { completeService with repair := .no } = .no ∧
    serviceCheck
      { completeService with personalSafety := .no } = .no ∧
    safetyMeasures
      { completeService with propertySafety := .no } = .no ∧
    safetyMeasures
      { completeService with personalSafety := .unknown } = .unknown ∧
    serviceCheck
      { completeService with basicOrder := .unknown } = .unknown := by
  decide

theorem art942_response_cases :
    violationResponse completeResponse = .met ∧
    violationResponse
      { completeResponse with timelyReasonableStopping := .no } =
        .unmet ∧
    violationResponse
      { completeResponse with reportToCompetentAuthority := .no } =
        .unmet ∧
    violationResponse
      { completeResponse with assistHandling := .no } =
        .unmet ∧
    authorityReportCheck
      { completeResponse with timelyReasonableStopping := .no } =
        .met ∧
    stoppingCheck
      { completeResponse with reportToCompetentAuthority := .no } =
        .met ∧
    violationResponse
      { completeResponse with inServiceArea := .no } =
        .notTriggered ∧
    violationResponse
      { completeResponse with coveredViolation := .no } =
        .notTriggered ∧
    violationResponse
      { completeResponse with coveredViolation := .unknown } =
        .undetermined ∧
    violationResponse
      { completeResponse with assistHandling := .unknown } =
        .undetermined := by
  decide

/-! ## S2c — Article 943 -/

/--
The statutory information categories are open-ended.
otherApplicableInformation preserves the residual category.

Each field records adequacy of the actual information supplied
through the particular channel being examined.
-/
structure InformationEvidence where
  serviceItems : Fact
  responsiblePersonnel : Fact
  qualityRequirements : Fact
  feeItems : Fact
  feeStandards : Fact
  performance : Fact
  maintenanceFundUse : Fact
  commonPropertyOperation : Fact
  commonPropertyRevenue : Fact
  otherApplicableInformation : Fact
  deriving Repr, DecidableEq

def informationComplete (i : InformationEvidence) : Fact :=
  conjoin [
    i.serviceItems,
    i.responsiblePersonnel,
    i.qualityRequirements,
    i.feeItems,
    i.feeStandards,
    i.performance,
    i.maintenanceFundUse,
    i.commonPropertyOperation,
    i.commonPropertyRevenue,
    i.otherApplicableInformation
  ]

theorem art943_information (i : InformationEvidence) :
    informationComplete i = .yes ↔
      i.serviceItems = .yes ∧
      i.responsiblePersonnel = .yes ∧
      i.qualityRequirements = .yes ∧
      i.feeItems = .yes ∧
      i.feeStandards = .yes ∧
      i.performance = .yes ∧
      i.maintenanceFundUse = .yes ∧
      i.commonPropertyOperation = .yes ∧
      i.commonPropertyRevenue = .yes ∧
      i.otherApplicableInformation = .yes := by
  simp [informationComplete, conjoin, both_yes_iff]

structure DisclosureEvidence where
  periodic : Fact
  reasonableMethod : Fact
  information : InformationEvidence
  deriving Repr, DecidableEq

structure OrganizationReportEvidence where
  recipientRequired : Fact
  periodic : Fact
  information : InformationEvidence
  deriving Repr, DecidableEq

/-- Disclosure to owners, not reporting to an owners' organization. -/
def ownerDisclosure (d : DisclosureEvidence) : Fact :=
  both d.periodic
    (both d.reasonableMethod (informationComplete d.information))

/--
recipientRequired is an external legal finding for the particular
organization. Nonexistence alone does not establish a negative finding.

No automatic substitute recipient or exemption is created here.
-/
def organizationReport (r : OrganizationReportEvidence) : DutyCheck :=
  checkWhen r.recipientRequired
    (both r.periodic (informationComplete r.information))

/--
The owners' assembly and owners' committee are evaluated separately,
using their respective evidence records.
-/
theorem art943_rules
    (d : DisclosureEvidence)
    (assembly committee : OrganizationReportEvidence) :
    (ownerDisclosure d = .yes ↔
      d.periodic = .yes ∧
      d.reasonableMethod = .yes ∧
      informationComplete d.information = .yes) ∧
    (organizationReport assembly = .met ↔
      assembly.recipientRequired = .yes ∧
      assembly.periodic = .yes ∧
      informationComplete assembly.information = .yes) ∧
    (organizationReport committee = .met ↔
      committee.recipientRequired = .yes ∧
      committee.periodic = .yes ∧
      informationComplete committee.information = .yes) := by
  simp [ownerDisclosure, organizationReport, checkWhen_met_iff,
    both_yes_iff]

/-- An unresolved recipient obligation cannot count as completed reporting. -/
theorem art943_recipient_boundary
    (r : OrganizationReportEvidence) :
    organizationReport { r with recipientRequired := .unknown } =
      .undetermined ∧
    organizationReport { r with recipientRequired := .no } =
      .notTriggered := by
  constructor <;> rfl

def completeInformation : InformationEvidence :=
  ⟨.yes, .yes, .yes, .yes, .yes,
   .yes, .yes, .yes, .yes, .yes⟩

def completeDisclosure : DisclosureEvidence :=
  ⟨.yes, .yes, completeInformation⟩

def completeOrganizationReport : OrganizationReportEvidence :=
  ⟨.yes, .yes, completeInformation⟩

theorem art943_information_cases :
    informationComplete completeInformation = .yes ∧
    informationComplete
      { completeInformation with feeItems := .no } = .no ∧
    informationComplete
      { completeInformation with feeStandards := .no } = .no ∧
    informationComplete
      { completeInformation with commonPropertyRevenue := .no } = .no ∧
    informationComplete
      { completeInformation with maintenanceFundUse := .unknown } =
        .unknown ∧
    informationComplete
      { completeInformation with otherApplicableInformation := .unknown } =
        .unknown := by
  decide

theorem art943_channel_cases :
    ownerDisclosure completeDisclosure = .yes ∧
    ownerDisclosure
      { completeDisclosure with periodic := .no } = .no ∧
    ownerDisclosure
      { completeDisclosure with reasonableMethod := .no } = .no ∧
    ownerDisclosure
      { completeDisclosure with reasonableMethod := .unknown } = .unknown ∧
    organizationReport completeOrganizationReport = .met ∧
    organizationReport
      { completeOrganizationReport with periodic := .no } = .unmet ∧
    organizationReport
      { completeOrganizationReport with periodic := .unknown } =
        .undetermined ∧
    organizationReport
      { completeOrganizationReport with information :=
        { completeInformation with commonPropertyRevenue := .no } } =
        .unmet ∧
    organizationReport
      { completeOrganizationReport with recipientRequired := .unknown } =
        .undetermined ∧
    organizationReport
      { completeOrganizationReport with recipientRequired := .no } =
        .notTriggered := by
  decide

/-! ## Kernel dependency audit -/


end CnLaw.Semantics.PropertyDelegation
