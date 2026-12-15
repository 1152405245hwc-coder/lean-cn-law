## Handover after termination of construction contracts and preservation of evidence before withdrawal

- Lean module: `CnLaw/Semantics/CivilCommercial/Contracts/ConstructionHandover.lean`
- Namespace: `CnLaw.Semantics.ConstructionHandover`
- Verification category: positive semantic verification and boundary comparisons, without registering a legislative defect.

### Legal sources and editions

| Source | Provisions | Edition and effective date | Norm registration status |
|---|---|---|---|
| [Judicial Interpretation (II) on Construction Contract Disputes](https://www.court.gov.cn/zixun/xiangqing/504221.html), Fa Shi [2026] No. 12 | Article 15(1)-(2), Article 23 | Adopted 2026-03-17, promulgated 2026-06-29, effective 2026-06-30 | `.pending "construction_contract_interp2"`; corpus available, national statutory Norm registration pending |
| [Civil Code of the People's Republic of China](https://www.court.gov.cn/zixun/xiangqing/233181.html) | Articles 566(1) and 567 | Adopted 2020-05-28, effective 2021-01-01 | `.registered "cn_03_001"`, edition key 2020-05-28 |
| [Civil Procedure Law of the People's Republic of China, 2023 revision](https://ipc.court.gov.cn/zh-cn/news/view-6231.html) | Article 84(1)-(3) | Revised 2023-09-01, effective 2024-01-01 | `.registered "cn_09_003"`; follows the existing `StatutoryTimePeriodBridge` edition key 2024-01-01; independently reviewed Norm snapshot not confirmed |

Interpretation (II) corpus: `corpus/construction_contract_interp2.md`.

National registration evidence: `reports/national_300_skeleton_index.json`.
The three paragraphs of Civil Procedure Law Article 84 are registered
as `s_84` in `CnLawNational/S/Procedural/S003/Part001.lean`.

Registration of statutory identity, registration of an independently
reviewed Norm snapshot, and semantic agreement verification are distinct.
Registration of a law does not establish agreement with extracted Norm records.

### JG15-S1: Handover claims after contract termination

**Neutral verification question:** When an employer requests that a
contractor hand over the construction site or construction records,
does the assessment differ between established termination, disproved
termination, and unresolved termination? How are other objects assessed?

**Models:** `handoverBinding`, `evaluateHandover`,
`HandoverFacts`, and `objectStatus`.

Subject to Article 23, the model checks termination, the employer's
identity, the contractor's identity, the actual claim, and its object.

| Comparison | Article 15(1) assessment |
|---|---|
| Established termination, other conditions satisfied, construction site requested | Support rule established |
| Only the requested object changes to construction records | Support rule established |
| Termination disproved | Support rule not established |
| Termination unresolved | Undetermined |
| Another legally qualifying object established | Support rule established |
| Both listed and other legally qualifying categories excluded | Support rule not established |
| Object qualification unresolved | Undetermined |
| No handover claim made | Support rule not established |
| Whether a claim was made is unresolved | Undetermined |

Principal theorems:

- `handover_termination_boundary`
- `handover_concrete_termination_variants`
- `handover_residual_boundary`
- `listed_object_always_recognized`
- `residual_object_retains_evidence`

The explicitly listed objects are connected to the operative judgment
through `objectScope` and `objectMapping`.
Either construction site or construction records may independently
be the object of a claim. The statutory open list remains open through
case-specific external legal assessment.

**Other reasonable readings and boundaries:** Termination and handover
may be addressed successively in the same proceeding.
The model does not require an earlier independent final judgment
establishing termination. Construction stoppage or contractual deadlock
alone, however, is not treated as established termination.

The model receives the legally determined termination status and does
not independently calculate termination rights, service of notice,
or the effective time of termination.

Unsettled construction payments are not added as an exclusion under
Article 15(1). Other contractual defenses, the precise scope of
handover, and winding-up measures remain subject to legal assessment.

Failure to establish this particular support rule does not establish
ultimate failure of a claim under another legal basis.

### JG15-S2: Evidence preservation before contractor withdrawal

**Neutral verification question:** Does an evidence-preservation
application before contractor withdrawal necessarily require the court
to grant preservation? How should application and withdrawal occurring
on the same calendar day be distinguished?

**Models:** `preservationBinding`, `evaluatePreservation`,
`beforeExit`, and `riskBinding`.

The result distinguishes:

1. Whether Article 15(2) triggers review under Civil Procedure Law Article 84.
2. The three-valued assessment of the evidence-risk condition when
   that review is triggered.

The model has no automatic grant-of-preservation outcome.

| Comparison | Article 84 review route | Evidence risk |
|---|---|---|
| Application before withdrawal; possible loss of evidence | Triggered | Established |
| Only difficulty obtaining evidence later is established | Triggered | Established |
| Both risks disproved | Triggered | Negated |
| Risk unresolved, with neither alternative established | Triggered | Undetermined |
| Application after withdrawal | Special route not triggered | Not returned |
| Same day, application strictly earlier | Triggered | Assessed independently |
| Same day, application simultaneous with or later than withdrawal | Special route not triggered | Not returned |
| Same day, actual order unresolved | Undetermined | Not returned |
| Contractor established not to have withdrawn at application | Triggered | Assessed independently |
| Withdrawal status unresolved | Undetermined | Not returned |

The comparison assumes that the other application conditions are satisfied.

Principal theorems:

- `preservation_review_independent_of_risk`
- `preservation_timing_boundary`
- `same_day_retains_order`
- `before_exit_earlier`
- `before_exit_later`
- `before_exit_without_future_date`
- `unknown_exit_not_assumed_pending`
- `preservation_concrete_risk_variants`
- `preservation_concrete_same_day_variants`
- `risk_loss_sufficient`
- `risk_difficulty_sufficient`

For `exitDay`, `none` means unresolved withdrawal status;
`some none` means that the contractor is established not to have
withdrawn at application; `some (some d)` records a known withdrawal date.

Calendar-day equality is not evidence of actual event order.
Direct evidence of non-withdrawal at application does not require
inventing a future withdrawal date.

Article 84(1) treats possible loss of evidence and subsequent difficulty
obtaining evidence as alternatives, not cumulative requirements.
The additional urgency, standing and jurisdiction requirements for
pre-action preservation under paragraph 2, and other procedures
referenced by paragraph 3, remain subject to judicial review.

**Other reasonable readings and boundaries:** Fixing evidence before
withdrawal protects the interests of both parties, but does not
turn every preservation application into an automatic grant.

An application after withdrawal does not trigger this special route.
It is not therefore excluded from the general route under Article 84.
Article 15(2) does not import the established-termination condition
from Article 15(1).

### Article 23: Temporal and case applicability

`scopeBinding` uses the shared `CnLaw.TimePeriod.Ymd.valid` and
`Ymd.toDay` functions. Unvalidated date keys are not used in comparisons.

| Newly accepted first-instance construction contract dispute | Applicability |
|---|---|
| Accepted 2026-06-29 | Outside scope |
| Accepted 2026-06-30 | Within scope |
| Accepted 2026-07-01 | Within scope |
| Acceptance date unknown | `unknown unverifiedFact` |
| Invalid date, such as 2026-06-31 | `unknown invalidDate` |
| Established not to be a newly accepted first-instance case | Outside scope |
| Newly accepted first-instance status unresolved | Undetermined |

Principal theorems: `scope_date_cliff`, `scope_valid_day`,
`scope_missing_day`, `scope_invalid_day`,
`both_rules_respect_effective_day`,
`both_rules_preserve_missing_acceptance_day`, and
`both_rules_reject_invalid_acceptance_day`.

Where this interpretation is outside scope, the model does not decide
the merits or procedural outcome under previously applicable rules.

### Types, actions and independence of the two paragraphs

| Declaration | Classification and meaning |
|---|---|
| `HandoverObject` | Non-action representation of explicitly listed objects |
| `objectScope` / `objectMapping` | Source-bound object list and complete enumeration mapping |
| `ClaimAction` | Handover request and evidence-preservation application |
| `actionScope` / `actionMapping` | Source-bound enumeration mapping of the two claim actions |
| `actionAdapter` | Shared action adapter with matching source anchors |
| `CaseFacts`, `HandoverFacts`, `PreservationFacts`, `EvidenceRiskFacts` | Substantive factual representations |
| `scopeBinding`, `handoverBinding`, `preservationBinding`, `riskBinding` | Executable legal assessments |

`FactStatus` reuses shared three-valued factual logic.
`TimeOutcome` reuses shared temporal result types.
Negated conditions, unresolved facts, and ultimate failure of a claim
are not interchangeable.

Cross-paragraph independence theorems:

- `termination_not_required_for_preservation`
- `no_evidence_risk_not_bar_to_handover`
- `handover_action_not_preservation`
- `preservation_action_not_handover`
- `shared_action_nonempty`

Handover claims and preservation applications are assessed separately.
Failure of one rule's conditions does not mask an independently
satisfied rule.

### Calibration against a published case

[Typical Construction Contract Dispute Cases, published by the Supreme
People's Court on 2026-06-29, Case Six](https://www.court.gov.cn/zixun/xiangqing/504211.html):
a dispute between a real estate company and a construction company.

The parties disputed construction payments and quality but agreed
to terminate the construction contract. The court arranged for
the construction boundary to be identified and evidence to be fixed,
addressed termination and site handover first, and continued hearing
the remaining disputes.

This case supports separate treatment of termination, site handover,
evidence fixation, and unresolved remaining disputes.
It does not support treating unsettled construction payments as an
automatic bar to handover.

The published summary does not establish precise same-day event order
or every condition of Article 84 preservation.
It is therefore not presented as empirical verification of those
boundaries.

The case is practical calibration, not a substitute for statutory
authority. Its publication date does not establish that the original
proceeding was governed by Interpretation (II).

### Exclusions

Specific grounds and effective times of termination, individual
preservation orders, preservation measures and security, construction
payments, quality retention money, priority payment rights, and
calculation of individual losses or expenses.

No new legislative defect is asserted.
The proofs concern the declared models and their boundaries and
do not replace independent legal review.
