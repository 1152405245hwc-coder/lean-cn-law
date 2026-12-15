import Std
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Shared.ActionVocabulary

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

open CnLaw.LawSource CnLaw.Interpretation
open CnLaw.Semantics.Shared.ActionVocabulary (Action)

/-- An established affirmative, negative or unresolved finding. -/
@[legal_auxiliary "Generic evidence truth status, not a statutory enumeration."]
inductive Fact where
  | yes
  | no
  | unknown
  deriving Repr, DecidableEq

/-- Three-valued conjunction: established failure dominates uncertainty. -/
@[legal_auxiliary "Generic three-valued conjunction, not a legal judgment."]
def both : Fact → Fact → Fact
  | .no, _ => .no
  | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .unknown

@[legal_auxiliary "Generic finite conjunction, not a legal judgment."]
def conjoin : List Fact → Fact
  | [] => .yes
  | x :: xs => both x (conjoin xs)

@[legal_auxiliary "Logical property of generic three-valued conjunction."]
theorem both_yes_iff (a b : Fact) :
    both a b = .yes ↔ a = .yes ∧ b = .yes := by
  cases a <;> cases b <;> decide

/-- Conditional duty assessment, distinct from affirmative compliance. -/
@[legal_auxiliary "Generic conditional assessment status, not a statutory enumeration."]
inductive DutyCheck where
  | met
  | unmet
  | undetermined
  | notTriggered
  deriving Repr, DecidableEq

@[legal_auxiliary "Generic conditional evaluation of supplied findings."]
def checkWhen : Fact → Fact → DutyCheck
  | .no, _ => .notTriggered
  | .unknown, _ => .undetermined
  | .yes, .yes => .met
  | .yes, .no => .unmet
  | .yes, .unknown => .undetermined

@[legal_auxiliary "Logical property of generic conditional evaluation."]
theorem checkWhen_met_iff (trigger performance : Fact) :
    checkWhen trigger performance = .met ↔
      trigger = .yes ∧ performance = .yes := by
  cases trigger <;> cases performance <;> decide

@[legal_auxiliary "Logical boundary of generic conditional evaluation."]
theorem checkWhen_boundary (performance : Fact) :
    checkWhen .no performance = .notTriggered ∧
    checkWhen .unknown performance = .undetermined := by
  constructor <;> rfl

/-! ## S1 — Article 941 -/

/-- Recipient of the particular delegated service under examination. -/
@[legal_model, legal_non_action]
inductive Recipient where
  | professionalOrganization
  | otherThirdParty
  | notThirdParty
  | unknown
  deriving Repr, DecidableEq

@[legal_model]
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
@[legal_model, legal_action]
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
@[legal_model]
def responsibilityToOwners
    (specialPart : Fact) (recipient : Recipient) : Fact :=
  both specialPart (thirdParty recipient)

/-- Whether the overall arrangement falls under Article 941 paragraph 2. -/
@[legal_model]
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
@[legal_model]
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

@[legal_model]
def safetyMeasures (s : ServiceEvidence) : Fact :=
  both s.personalSafety s.propertySafety

@[legal_model]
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

@[legal_model]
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
@[legal_model]
def violationTrigger (v : ViolationEvidence) : Fact :=
  both v.inServiceArea v.coveredViolation

@[legal_model]
def stoppingCheck (v : ViolationEvidence) : DutyCheck :=
  checkWhen (violationTrigger v) v.timelyReasonableStopping

@[legal_model]
def authorityReportCheck (v : ViolationEvidence) : DutyCheck :=
  checkWhen (violationTrigger v) v.reportToCompetentAuthority

@[legal_model]
def assistanceCheck (v : ViolationEvidence) : DutyCheck :=
  checkWhen (violationTrigger v) v.assistHandling

@[legal_model]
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

@[legal_auxiliary "Synthetic all-affirmative regression fixture, not a legal rule."]
def completeService : ServiceEvidence :=
  ⟨.yes, .yes, .yes, .yes, .yes, .yes, .yes, .yes⟩

@[legal_auxiliary "Synthetic all-affirmative regression fixture, not a legal rule."]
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
@[legal_model]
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

@[legal_model]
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

@[legal_model]
structure DisclosureEvidence where
  periodic : Fact
  reasonableMethod : Fact
  information : InformationEvidence
  deriving Repr, DecidableEq

@[legal_model]
structure OrganizationReportEvidence where
  recipientRequired : Fact
  periodic : Fact
  information : InformationEvidence
  deriving Repr, DecidableEq

/-- Disclosure to owners, not reporting to an owners' organization. -/
@[legal_model]
def ownerDisclosure (d : DisclosureEvidence) : Fact :=
  both d.periodic
    (both d.reasonableMethod (informationComplete d.information))

/--
recipientRequired is an external legal finding for the particular
organization. Nonexistence alone does not establish a negative finding.

No automatic substitute recipient or exemption is created here.
-/
@[legal_model]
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

@[legal_auxiliary "Synthetic all-affirmative regression fixture, not a legal rule."]
def completeInformation : InformationEvidence :=
  ⟨.yes, .yes, .yes, .yes, .yes,
   .yes, .yes, .yes, .yes, .yes⟩

@[legal_auxiliary "Synthetic all-affirmative regression fixture, not a legal rule."]
def completeDisclosure : DisclosureEvidence :=
  ⟨.yes, .yes, completeInformation⟩

@[legal_auxiliary "Synthetic all-affirmative regression fixture, not a legal rule."]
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

/-! ## Source-bound architecture (Civil Code, edition 2020-05-28, effective 2021-01-01)

The original evaluators and proof statements above are unchanged. The source
lists below are executable slices, not new prerequisites for those evaluators.
The shared action vocabulary is descriptive, not an authorization or remedy.
-/

attribute [legal_auxiliary "Non-third-party contrast; not a listed recipient."] Recipient.notThirdParty
attribute [legal_auxiliary "Unresolved recipient identity; not a listed recipient."] Recipient.unknown
attribute [legal_auxiliary "Negative arrangement finding; not a prohibited action."] OverallArrangement.notTotalDelegation
attribute [legal_auxiliary "Unresolved arrangement finding; not a prohibited action."] OverallArrangement.unknown

@[legal_source] def source941First : SourceText :=
  ⟨⟨.registered "cn_03_001", "2020-05-28", .ordinary 941, "1"⟩,
   "物业服务人将物业服务区域内的部分专项服务事项委托给专业性服务组织或者其他第三人的，应当就该部分专项服务事项向业主负责。"⟩

@[legal_source] def source941Second : SourceText :=
  ⟨⟨.registered "cn_03_001", "2020-05-28", .ordinary 941, "2"⟩,
   "物业服务人不得将其应当提供的全部物业服务转委托给第三人，或者将全部物业服务支解后分别转委托给第三人。"⟩

@[legal_source] def source942First : SourceText :=
  ⟨⟨.registered "cn_03_001", "2020-05-28", .ordinary 942, "1"⟩,
   "物业服务人应当按照约定和物业的使用性质，妥善维修、养护、清洁、绿化和经营管理物业服务区域内的业主共有部分，维护物业服务区域内的基本秩序，采取合理措施保护业主的人身、财产安全。"⟩

@[legal_source] def source942Second : SourceText :=
  ⟨⟨.registered "cn_03_001", "2020-05-28", .ordinary 942, "2"⟩,
   "对物业服务区域内违反有关治安、环保、消防等法律法规的行为，物业服务人应当及时采取合理措施制止、向有关行政主管部门报告并协助处理。"⟩

@[legal_source] def source943 : SourceText :=
  ⟨⟨.registered "cn_03_001", "2020-05-28", .ordinary 943, "1"⟩,
   "物业服务人应当定期将服务的事项、负责人员、质量要求、收费项目、收费标准、履行情况，以及维修资金使用情况、业主共有部分的经营与收益情况等以合理方式向业主公开并向业主大会、业主委员会报告。"⟩

@[legal_source] def source285First : SourceText :=
  ⟨⟨.registered "cn_03_001", "2020-05-28", .ordinary 285, "1"⟩,
   "物业服务企业或者其他管理人根据业主的委托，依照本法第三编有关物业服务合同的规定管理建筑区划内的建筑物及其附属设施，接受业主的监督，并及时答复业主对物业服务情况提出的询问。"⟩

def reading941First : Reading SourceText where
  source := source941First
  methods := [.literal, .systematic]
  conclusion := "The provider remains responsible to owners for delegated partial specialized services, regardless of either listed third-party recipient category."
  scopeNote := "Article 941(1), without a finding of valid outsourcing, joint liability, or damages; paragraph 2 is independently checked."
  supporting := [⟨source941Second, .relatedProvision, "The whole-arrangement prohibition remains distinct from retained responsibility."⟩]
  assumptions := ["SpecialPart and recipient classification are independent of the overall arrangement."]
  externalFacts := ["Scope of the particular service and actual third-party identity; contractual and sector-specific requirements."]

def reading941Second : Reading SourceText where
  source := source941Second
  methods := [.literal, .systematic]
  conclusion := "Both total and split-total transfer of required services to third parties are prohibited."
  scopeNote := "Article 941(2); classification does not decide contract invalidity or other liability."
  supporting := [⟨source941First, .relatedProvision, "The particular delegated matter remains subject to the responsibility inquiry."⟩]
  assumptions := ["No outsourcing percentage or contract-count threshold."]
  externalFacts := ["Complete required service scope, allocation of work and substantive duties retained by the provider."]

def reading942First : Reading SourceText where
  source := source942First
  methods := [.literal, .systematic]
  conclusion := "Assess each maintenance and order obligation and reasonable measures for both personal and property safety."
  scopeNote := "Article 942(1), not an outcome guarantee; paragraph 2 has its own trigger and duties."
  supporting := [⟨source942Second, .relatedProvision, "Unlawful conduct response is a distinct conditional assessment."⟩]
  assumptions := ["Each supplied finding concerns appropriate treatment of the obligation, not just existence of a work record."]
  externalFacts := ["Agreement, property use, applicable law, foreseeable risk, control and adequacy of measures."]

def reading942Second : Reading SourceText where
  source := source942Second
  methods := [.literal, .systematic]
  conclusion := "For covered unlawful conduct in the service area, stopping measures, administrative reporting and assistance are separately assessed."
  scopeNote := "Article 942(2); public security, environmental protection and fire safety are open examples, not a closed trigger or a grant of enforcement authority."
  supporting := [⟨source942First, .relatedProvision, "Ordinary maintenance and reasonable safety measures remain independently applicable."⟩]
  assumptions := ["The three response findings are independent; absence of a trigger is not completed performance.", "Domain-specific findings concern actual violations of applicable laws or regulations, not mere domain membership. Any established covered violation suffices; a negative aggregate finding requires negative findings for all listed domains and other applicable violations."]
  externalFacts := ["Location, legal violation, timely and reasonable stopping measures, competent authority and feasibility of assistance.", "Independent legal findings for the listed domains and for other applicable violations; absence of an assessment is unknown, not negative."]

def reading943 : Reading SourceText where
  source := source943
  methods := [.literal, .systematic]
  conclusion := "Periodic reasonable disclosure to owners and reporting to the two owners organizations are distinct channels with the listed information and other applicable information."
  scopeNote := "Article 943; no fixed reporting interval, automatic substitute recipient, fee withholding or damages conclusion."
  supporting := [⟨source285First, .relatedProvision,
    "Owner supervision and timely replies provide context; this model does not decide the separate reply duty under Article 285."⟩]
  assumptions := ["The combined operation and revenue phrase is split into two evidence fields; the list remains open.", "Reporting periodicity and recipient applicability are externally assessed; the same channel cannot substitute for another."]
  externalFacts := ["Actual information, access, periodicity, method, recipient obligations and possible alternatives where organizations do not exist."]

@[legal_model] def specialResponsibilityModel : LegalModel (Fact → Recipient → Fact) :=
  ⟨reading941First, responsibilityToOwners⟩

@[legal_model] def thirdPartyModel : LegalModel (Recipient → Fact) :=
  ⟨reading941First, thirdParty⟩

@[legal_model] def totalProhibitionModel : LegalModel (OverallArrangement → Fact) :=
  ⟨reading941Second, totalDelegationProhibited⟩

@[legal_model] def delegationRecipients : LegalModel (List Recipient) :=
  ⟨reading941First, [.professionalOrganization, .otherThirdParty]⟩

@[legal_model] def delegationRecipientsMapping : LegalModel.EnumerationMapping delegationRecipients where
  entries := [
    ("专业性服务组织", [.professionalOrganization]),
    ("其他第三人", [.otherThirdParty])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := List.Perm.refl _

@[legal_model] def prohibitedArrangements : LegalModel (List OverallArrangement) :=
  ⟨reading941Second, [.totalDelegation, .splitTotalDelegation]⟩

@[legal_model] def prohibitedArrangementsMapping : LegalModel.EnumerationMapping prohibitedArrangements where
  entries := [
    ("将其应当提供的全部物业服务转委托给第三人", [.totalDelegation]),
    ("将全部物业服务支解后分别转委托给第三人", [.splitTotalDelegation])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := List.Perm.refl _

@[legal_model] def arrangementActionAdapter : LegalModel (OverallArrangement → List Action) :=
  ⟨reading941Second, fun
    | .totalDelegation => [.assign]
    | .splitTotalDelegation => [.divide, .assign]
    | .notTotalDelegation => []
    | .unknown => []⟩

theorem art941_bound_slices :
    delegationRecipients.expected.map (responsibilityToOwners .yes) = [.yes, .yes] ∧
    prohibitedArrangements.expected.map totalDelegationProhibited = [.yes, .yes] := by
  decide

@[legal_model] def servicePerformanceModel : LegalModel (ServiceEvidence → Fact) :=
  ⟨reading942First, serviceCheck⟩

@[legal_model] def safetyMeasuresModel : LegalModel (ServiceEvidence → Fact) :=
  ⟨reading942First, safetyMeasures⟩

@[legal_model, legal_action]
inductive ServiceAction where
  | repair
  | upkeep
  | cleaning
  | greening
  | operation
  | maintainOrder
  | protectSafety
  deriving Repr, DecidableEq

@[legal_model] def serviceActions : LegalModel (List ServiceAction) :=
  ⟨reading942First, [.repair, .upkeep, .cleaning, .greening, .operation, .maintainOrder, .protectSafety]⟩

@[legal_model] def serviceActionsMapping : LegalModel.EnumerationMapping serviceActions where
  entries := [
    ("维修", [.repair]),
    ("养护", [.upkeep]),
    ("清洁", [.cleaning]),
    ("绿化", [.greening]),
    ("经营管理", [.operation]),
    ("维护物业服务区域内的基本秩序", [.maintainOrder]),
    ("采取合理措施保护", [.protectSafety])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := List.Perm.refl _

@[legal_model] def serviceActionAdapter : LegalModel (ServiceAction → List Action) :=
  ⟨reading942First, fun
    | .repair => [.manage]
    | .upkeep => [.manage]
    | .cleaning => [.manage]
    | .greening => [.manage]
    | .operation => [.manage]
    | .maintainOrder => [.manage]
    | .protectSafety => [.takeMeasure, .protect]⟩

@[legal_model] def serviceActionEvidence (s : ServiceEvidence) : ServiceAction → Fact
  | .repair => s.repair
  | .upkeep => s.upkeep
  | .cleaning => s.cleaning
  | .greening => s.greening
  | .operation => s.commonPropertyOperation
  | .maintainOrder => s.basicOrder
  | .protectSafety => safetyMeasures s

@[legal_model] def serviceActionEvidenceModel : LegalModel (ServiceEvidence → ServiceAction → Fact) :=
  ⟨reading942First, serviceActionEvidence⟩

@[legal_model, legal_non_action]
inductive SafetyInterest where
  | personal
  | property
  deriving Repr, DecidableEq

@[legal_model] def safetyInterests : LegalModel (List SafetyInterest) :=
  ⟨reading942First, [.personal, .property]⟩

@[legal_model] def safetyInterestsMapping : LegalModel.EnumerationMapping safetyInterests where
  entries := [
    ("人身", [.personal]),
    ("财产", [.property])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := List.Perm.refl _

@[legal_model] def safetyInterestEvidence (s : ServiceEvidence) : SafetyInterest → Fact
  | .personal => s.personalSafety
  | .property => s.propertySafety

@[legal_model] def safetyInterestEvidenceModel : LegalModel (ServiceEvidence → SafetyInterest → Fact) :=
  ⟨reading942First, safetyInterestEvidence⟩

theorem art942_service_slice (s : ServiceEvidence) :
    conjoin (serviceActions.expected.map (serviceActionEvidence s)) = serviceCheck s := by
  cases s with
  | mk repair upkeep cleaning greening operation order personal property =>
    cases personal <;> cases property <;> rfl

theorem art942_safety_slice (s : ServiceEvidence) :
    conjoin (safetyInterests.expected.map (safetyInterestEvidence s)) = safetyMeasures s := by
  cases s with
  | mk repair upkeep cleaning greening operation order personal property =>
    cases personal <;> cases property <;> rfl

@[legal_model, legal_non_action]
inductive ViolationDomain where
  | publicSecurity
  | environmentalProtection
  | fireSafety
  deriving Repr, DecidableEq

@[legal_model] def listedViolationDomains : LegalModel (List ViolationDomain) :=
  ⟨reading942Second, [.publicSecurity, .environmentalProtection, .fireSafety]⟩

@[legal_model] def listedViolationDomainsMapping : LegalModel.EnumerationMapping listedViolationDomains where
  entries := [
    ("治安", [.publicSecurity]),
    ("环保", [.environmentalProtection]),
    ("消防", [.fireSafety])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := List.Perm.refl _

/--
External findings of actual violations of applicable laws or regulations for
one conduct under examination. A field is not a finding of domain membership.
The residual field covers other applicable unlawful conduct under the open
list in Article 942(2). Unassessed matters remain unknown; a negative finding
requires an externally established absence of a covered violation in its scope.
-/
@[legal_model]
structure ViolationDomainFindings where
  publicSecurity : Fact
  environmentalProtection : Fact
  fireSafety : Fact
  otherApplicable : Fact
  deriving Repr, DecidableEq

/-- Read the external legal finding for each expressly listed domain. -/
@[legal_model] def domainViolationFinding (d : ViolationDomainFindings) : ViolationDomain → Fact
  | .publicSecurity => d.publicSecurity
  | .environmentalProtection => d.environmentalProtection
  | .fireSafety => d.fireSafety

@[legal_model] def domainViolationFindingModel : LegalModel (ViolationDomainFindings → ViolationDomain → Fact) :=
  ⟨reading942Second, domainViolationFinding⟩

/--
Existential three-valued assessment of covered unlawful conduct. The mapped
list supplies the explicit domains; the residual finding preserves openness.
A positive finding suffices even if another domain remains unresolved. A
negative result requires all four negative findings. Domain labels alone
supply no affirmative finding.
-/
@[legal_model] def domainCoveredViolation (d : ViolationDomainFindings) : Fact :=
  let findings := listedViolationDomains.expected.map (domainViolationFinding d) ++
    [d.otherApplicable]
  if Fact.yes ∈ findings then .yes
  else if Fact.unknown ∈ findings then .unknown
  else .no

@[legal_model] def domainCoveredViolationModel : LegalModel (ViolationDomainFindings → Fact) :=
  ⟨reading942Second, domainCoveredViolation⟩

/--
Replace only the aggregate violation finding with the domain-based assessment.
The original location and three performance findings are kept unchanged.
The supplied aggregate in v is not a second prerequisite or override.
-/
@[legal_model] def violationEvidenceForDomains (v : ViolationEvidence)
    (d : ViolationDomainFindings) : ViolationEvidence :=
  { v with coveredViolation := domainCoveredViolation d }

@[legal_model] def violationEvidenceForDomainsModel : LegalModel (ViolationEvidence → ViolationDomainFindings → ViolationEvidence) :=
  ⟨reading942Second, violationEvidenceForDomains⟩

/-- Domain-based entry point invoking the original Article 942(2) evaluator. -/
@[legal_model] def violationResponseForDomains (v : ViolationEvidence)
    (d : ViolationDomainFindings) : DutyCheck :=
  violationResponse (violationEvidenceForDomains v d)

@[legal_model] def violationResponseForDomainsModel : LegalModel (ViolationEvidence → ViolationDomainFindings → DutyCheck) :=
  ⟨reading942Second, violationResponseForDomains⟩

/-- The bridge preserves the original response conditions, using the new finding. -/
theorem art942_domain_response_iff (v : ViolationEvidence) (d : ViolationDomainFindings) :
    violationResponseForDomains v d = .met ↔
      v.inServiceArea = .yes ∧
      domainCoveredViolation d = .yes ∧
      v.timelyReasonableStopping = .yes ∧
      v.reportToCompetentAuthority = .yes ∧
      v.assistHandling = .yes := by
  simp [violationResponseForDomains, violationEvidenceForDomains,
    violationResponse, violationTrigger, conjoin, both_yes_iff,
    checkWhen_met_iff, and_assoc]

/-- Equal aggregate findings preserve every response outcome, not only .met. -/
theorem art942_domain_response_preserved (v : ViolationEvidence)
    (d : ViolationDomainFindings) (h : domainCoveredViolation d = v.coveredViolation) :
    violationResponseForDomains v d = violationResponse v := by
  simp [violationResponseForDomains, violationEvidenceForDomains,
    violationResponse, violationTrigger, h]

/--
Every original input remains representable. This existential witness is a
logical test of the open residual, not an actual finding about any domain.
-/
theorem art942_domain_legacy_coverage (v : ViolationEvidence) :
    ∃ d : ViolationDomainFindings,
      domainCoveredViolation d = v.coveredViolation ∧
      violationResponseForDomains v d = violationResponse v := by
  have h : ∀ f : Fact, domainCoveredViolation ⟨.no, .no, .no, f⟩ = f := by
    intro f
    cases f <;> decide
  exact ⟨⟨.no, .no, .no, v.coveredViolation⟩, h v.coveredViolation,
    art942_domain_response_preserved v _ (h v.coveredViolation)⟩

/-- Each typed domain selects its own external finding, not its mere label. -/
theorem art942_domain_selection_cases :
    domainViolationFinding ⟨.no, .yes, .unknown, .no⟩ .publicSecurity = .no ∧
    domainViolationFinding ⟨.no, .yes, .unknown, .no⟩ .environmentalProtection = .yes ∧
    domainViolationFinding ⟨.no, .yes, .unknown, .no⟩ .fireSafety = .unknown := by
  decide

/--
Single-finding contrasts reach the original response; other applicable
violations, unresolved findings, location and independent duties remain visible.
-/
theorem art942_domain_response_cases :
    violationResponseForDomains completeResponse ⟨.no, .no, .no, .no⟩ = .notTriggered ∧
    violationResponseForDomains completeResponse ⟨.yes, .no, .no, .no⟩ = .met ∧
    violationResponseForDomains completeResponse ⟨.no, .yes, .no, .no⟩ = .met ∧
    violationResponseForDomains completeResponse ⟨.no, .no, .yes, .no⟩ = .met ∧
    violationResponseForDomains completeResponse ⟨.no, .no, .no, .yes⟩ = .met ∧
    violationResponseForDomains completeResponse ⟨.unknown, .no, .no, .no⟩ = .undetermined ∧
    violationResponseForDomains completeResponse ⟨.no, .unknown, .no, .no⟩ = .undetermined ∧
    violationResponseForDomains completeResponse ⟨.no, .no, .unknown, .no⟩ = .undetermined ∧
    violationResponseForDomains completeResponse ⟨.no, .no, .no, .unknown⟩ = .undetermined ∧
    violationResponseForDomains completeResponse ⟨.yes, .unknown, .no, .no⟩ = .met ∧
    violationResponseForDomains completeResponse ⟨.unknown, .unknown, .unknown, .yes⟩ = .met ∧
    violationResponseForDomains { completeResponse with coveredViolation := .no }
      ⟨.no, .no, .no, .yes⟩ = .met ∧
    violationResponseForDomains { completeResponse with inServiceArea := .no }
      ⟨.no, .no, .no, .yes⟩ = .notTriggered ∧
    violationResponseForDomains { completeResponse with inServiceArea := .unknown }
      ⟨.no, .no, .no, .yes⟩ = .undetermined ∧
    violationResponseForDomains { completeResponse with timelyReasonableStopping := .no }
      ⟨.no, .no, .no, .yes⟩ = .unmet ∧
    violationResponseForDomains { completeResponse with reportToCompetentAuthority := .no }
      ⟨.no, .no, .no, .yes⟩ = .unmet ∧
    violationResponseForDomains { completeResponse with assistHandling := .no }
      ⟨.no, .no, .no, .yes⟩ = .unmet ∧
    violationResponseForDomains { completeResponse with assistHandling := .unknown }
      ⟨.no, .no, .no, .yes⟩ = .undetermined := by
  decide

@[legal_model] def violationResponseModel : LegalModel (ViolationEvidence → DutyCheck) :=
  ⟨reading942Second, violationResponse⟩

@[legal_model] def violationTriggerModel : LegalModel (ViolationEvidence → Fact) :=
  ⟨reading942Second, violationTrigger⟩

@[legal_model, legal_action]
inductive ResponseAction where
  | stop
  | report
  | assist
  deriving Repr, DecidableEq

@[legal_model] def responseActions : LegalModel (List ResponseAction) :=
  ⟨reading942Second, [.stop, .report, .assist]⟩

@[legal_model] def responseActionsMapping : LegalModel.EnumerationMapping responseActions where
  entries := [
    ("及时采取合理措施制止", [.stop]),
    ("向有关行政主管部门报告", [.report]),
    ("协助处理", [.assist])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := List.Perm.refl _

@[legal_model] def responseActionAdapter : LegalModel (ResponseAction → List Action) :=
  ⟨reading942Second, fun
    | .stop => [.takeMeasure]
    | .report => [.report]
    | .assist => [.assist]⟩

@[legal_model] def responseActionCheck (v : ViolationEvidence) : ResponseAction → DutyCheck
  | .stop => stoppingCheck v
  | .report => authorityReportCheck v
  | .assist => assistanceCheck v

@[legal_model] def responseActionCheckModel : LegalModel (ViolationEvidence → ResponseAction → DutyCheck) :=
  ⟨reading942Second, responseActionCheck⟩

@[legal_model] def responseActionEvidence (v : ViolationEvidence) : ResponseAction → Fact
  | .stop => v.timelyReasonableStopping
  | .report => v.reportToCompetentAuthority
  | .assist => v.assistHandling

@[legal_model] def responseActionEvidenceModel : LegalModel (ViolationEvidence → ResponseAction → Fact) :=
  ⟨reading942Second, responseActionEvidence⟩

theorem art942_response_slice (v : ViolationEvidence) :
    checkWhen (violationTrigger v)
      (conjoin (responseActions.expected.map (responseActionEvidence v))) =
      violationResponse v ∧
    responseActions.expected.map (responseActionCheck v) =
      [stoppingCheck v, authorityReportCheck v, assistanceCheck v] := by
  constructor <;> rfl

@[legal_model, legal_non_action]
inductive InformationItem where
  | serviceItems
  | responsiblePersonnel
  | qualityRequirements
  | feeItems
  | feeStandards
  | performance
  | maintenanceFundUse
  | commonPropertyOperation
  | commonPropertyRevenue
  deriving Repr, DecidableEq

@[legal_model] def listedInformation : LegalModel (List InformationItem) :=
  ⟨reading943, [.serviceItems, .responsiblePersonnel, .qualityRequirements, .feeItems, .feeStandards, .performance, .maintenanceFundUse, .commonPropertyOperation, .commonPropertyRevenue]⟩

@[legal_model] def listedInformationMapping : LegalModel.EnumerationMapping listedInformation where
  entries := [
    ("服务的事项", [.serviceItems]),
    ("负责人员", [.responsiblePersonnel]),
    ("质量要求", [.qualityRequirements]),
    ("收费项目", [.feeItems]),
    ("收费标准", [.feeStandards]),
    ("履行情况", [.performance]),
    ("维修资金使用情况", [.maintenanceFundUse]),
    ("业主共有部分的经营与收益情况", [.commonPropertyOperation, .commonPropertyRevenue])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := List.Perm.refl _

@[legal_model] def informationItemEvidence (i : InformationEvidence) : InformationItem → Fact
  | .serviceItems => i.serviceItems
  | .responsiblePersonnel => i.responsiblePersonnel
  | .qualityRequirements => i.qualityRequirements
  | .feeItems => i.feeItems
  | .feeStandards => i.feeStandards
  | .performance => i.performance
  | .maintenanceFundUse => i.maintenanceFundUse
  | .commonPropertyOperation => i.commonPropertyOperation
  | .commonPropertyRevenue => i.commonPropertyRevenue

@[legal_model] def informationItemEvidenceModel : LegalModel (InformationEvidence → InformationItem → Fact) :=
  ⟨reading943, informationItemEvidence⟩

@[legal_model] def informationCompletenessModel : LegalModel (InformationEvidence → Fact) :=
  ⟨reading943, informationComplete⟩

@[legal_model, legal_non_action]
inductive DisclosureChannel where
  | owners
  | assembly
  | committee
  deriving Repr, DecidableEq

@[legal_model] def disclosureChannels : LegalModel (List DisclosureChannel) :=
  ⟨reading943, [.owners, .assembly, .committee]⟩

@[legal_model] def disclosureChannelsMapping : LegalModel.EnumerationMapping disclosureChannels where
  entries := [
    ("业主", [.owners]),
    ("业主大会", [.assembly]),
    ("业主委员会", [.committee])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := List.Perm.refl _

@[legal_model, legal_action]
inductive DisclosureAction where
  | publish
  | report
  deriving Repr, DecidableEq

@[legal_model] def disclosureActions : LegalModel (List DisclosureAction) :=
  ⟨reading943, [.publish, .report]⟩

@[legal_model] def disclosureActionsMapping : LegalModel.EnumerationMapping disclosureActions where
  entries := [
    ("公开", [.publish]),
    ("报告", [.report])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := List.Perm.refl _

@[legal_model] def disclosureActionAdapter : LegalModel (DisclosureAction → List Action) :=
  ⟨reading943, fun
    | .publish => [.publish]
    | .report => [.report]⟩

@[legal_model] def channelAction : DisclosureChannel → DisclosureAction
  | .owners => .publish
  | .assembly => .report
  | .committee => .report

@[legal_model] def channelActionModel : LegalModel (DisclosureChannel → DisclosureAction) :=
  ⟨reading943, channelAction⟩

@[legal_model] def ownerDisclosureModel : LegalModel (DisclosureEvidence → Fact) :=
  ⟨reading943, ownerDisclosure⟩

@[legal_model] def organizationReportModel : LegalModel (OrganizationReportEvidence → DutyCheck) :=
  ⟨reading943, organizationReport⟩

@[legal_model] def disclosureChannelCheck (d : DisclosureEvidence)
    (assembly committee : OrganizationReportEvidence) : DisclosureChannel → DutyCheck
  | .owners => checkWhen .yes (ownerDisclosure d)
  | .assembly => organizationReport assembly
  | .committee => organizationReport committee

@[legal_model] def disclosureChannelCheckModel : LegalModel (DisclosureEvidence → OrganizationReportEvidence → OrganizationReportEvidence → DisclosureChannel → DutyCheck) :=
  ⟨reading943, disclosureChannelCheck⟩

theorem art943_information_slice (i : InformationEvidence) :
    conjoin (listedInformation.expected.map (informationItemEvidence i) ++
      [i.otherApplicableInformation]) = informationComplete i := by
  rfl

theorem art943_channel_slice (d : DisclosureEvidence)
    (assembly committee : OrganizationReportEvidence) :
    disclosureChannels.expected.map channelAction = [.publish, .report, .report] ∧
    disclosureChannels.expected.map (disclosureChannelCheck d assembly committee) =
      [checkWhen .yes (ownerDisclosure d), organizationReport assembly,
        organizationReport committee] := by
  constructor <;> rfl

/-- Owner disclosure and assembly reporting do not discharge committee reporting. -/
theorem art943_independent_channel_case :
    disclosureChannelCheck completeDisclosure completeOrganizationReport
      { completeOrganizationReport with periodic := .no } .owners = .met ∧
    disclosureChannelCheck completeDisclosure completeOrganizationReport
      { completeOrganizationReport with periodic := .no } .assembly = .met ∧
    disclosureChannelCheck completeDisclosure completeOrganizationReport
      { completeOrganizationReport with periodic := .no } .committee = .unmet ∧
    disclosureChannelCheck completeDisclosure completeOrganizationReport
      { completeOrganizationReport with periodic := .unknown } .committee = .undetermined := by
  decide

@[legal_model] def art941RuleStatementModel : LegalModel Prop where
  reading := reading941First
  expected := ∀ (specialPart : Fact)
    (recipient : Recipient)
    (arrangement : OverallArrangement),
    (responsibilityToOwners specialPart recipient = .yes ↔
      specialPart = .yes ∧
      (recipient = .professionalOrganization ∨
       recipient = .otherThirdParty)) ∧
    (totalDelegationProhibited arrangement = .yes ↔
      arrangement = .totalDelegation ∨
      arrangement = .splitTotalDelegation)

theorem art941_bound_rule_statement : art941RuleStatementModel.expected :=
  art941_rules

@[legal_model] def art942RuleStatementModel : LegalModel Prop where
  reading := reading942First
  expected := ∀ (s : ServiceEvidence) (v : ViolationEvidence),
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
      v.assistHandling = .yes)

theorem art942_bound_rule_statement : art942RuleStatementModel.expected :=
  art942_rules

@[legal_model] def art943RuleStatementModel : LegalModel Prop where
  reading := reading943
  expected := ∀ (d : DisclosureEvidence)
    (assembly committee : OrganizationReportEvidence),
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
      informationComplete committee.information = .yes)

theorem art943_bound_rule_statement : art943RuleStatementModel.expected :=
  art943_rules

/-! ## Kernel dependency audit -/


end CnLaw.Semantics.PropertyDelegation
