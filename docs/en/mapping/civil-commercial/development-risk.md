---

## Civil Code Article 858: Development Risk Allocation and Increased-Loss Liability

Module: [DevelopmentRisk.lean](../../../../CnLaw/Semantics/CivilCommercial/Contracts/DevelopmentRisk.lean).

### 1. Authorities and versions

- [Civil Code of the People's Republic of China](https://ipc.court.gov.cn/zh-cn/news/view-371.html), adopted on 28 May 2020 and effective from 1 January 2021, Article 858, both paragraphs, and Article 510.
- [Official Civil Code text published by the Supreme People's Court](https://www.court.gov.cn/zixun/xiangqing/233181.html), used for cross-checking.
- [SPC Interpretation on Several Issues Concerning the Application of Law in the Trial of Technology Contract Disputes](https://ipc.court.gov.cn/zh-cn/news/view-6227.html), adopted on 30 November 2004, amended on 23 December 2020, with the amended version effective from 1 January 2021. Articles 17–19 concern the scope and classification of technology development contracts. They do not directly resolve liability for omission of only one duty under Article 858(2).
- [SPC Interpretation on Several Issues Concerning the Application of the General Provisions of the Contract Book of the Civil Code](https://www.court.gov.cn/zixun/xiangqing/419382.html), Fa Shi [2023] No. 13, effective from 5 December 2023. Articles 1 and 2 address contractual interpretation and transaction practices without prescribing a fixed development-risk allocation ratio.

Authority verification date: 13 December 2026.

### 2. Scope and modeling assumptions

Article 858(1) concerns total or partial research and development failure caused by insurmountable technical difficulties arising during contractual performance.

The determination sequence is:

1. A determinate original agreement on risk allocation.
2. A supplementary agreement under Article 510.
3. Relevant contractual provisions or transaction practices.
4. Reasonable sharing where the preceding mechanisms cannot determine the allocation.

Article 858(2) imposes timely notification and appropriate loss-mitigation duties upon discovery of a qualifying threat of failure. Actual failure is not required for these duties to arise.

The model separates actual failure, discovery of risk, performance of duties and causal attribution of increased losses. It does not independently formalize breach liability under Articles 854 and 856 or the general mitigation rule under Article 591.

Amounts are represented as nonnegative integer cents.

`baseLoss`, `otherIncrease` and `causalIncrease` represent underlying loss, unrelated increased loss and established causally attributable increased loss, respectively.

`reasonableAllocation` is a limited two-party allocation model for the underlying loss. It requires conservation of amounts and an externally supplied assessment of reasonableness. Neither equal sharing nor the sufficiency of conservation alone is assumed.

Boolean fields represent established factual findings. Missing evidence, technical expert assessments, timeliness, appropriateness of measures and causal attribution require external assessment. Unknown facts must not automatically be encoded as false.

### 3. Theorem-by-theorem mapping

All theorems belong to namespace `CnLaw.Semantics.DevelopmentRisk`.

| Provision and verification objective | Theorem and precise conclusion |
|---|---|
| Article 858(1), applicability | `risk_applies_iff`: the risk rule applies exactly when contractual performance is underway, insurmountable technical difficulties exist, those difficulties caused failure, and actual failure has occurred. |
| Paragraph 1, scope boundary | `outside_risk_scope`: where the applicability condition is false, the case is outside this paragraph's allocation route. |
| Paragraph 1, original agreement | `agreement_priority`: where the paragraph applies and the original agreement determines allocation, that agreement takes priority. |
| Paragraph 1 and Article 510, supplementary agreement | `supplement_priority`: where the paragraph applies, the original agreement is indeterminate and a supplementary agreement determines allocation, the supplementary agreement governs. |
| Paragraph 1 and Article 510, terms or usage | `terms_or_usage_priority`: where the first two mechanisms cannot determine allocation but relevant terms or transaction practices can, the latter route governs. |
| Paragraph 1, reasonable sharing | `reasonable_sharing_iff`: reasonable sharing is selected exactly when the paragraph applies and all three preceding determination mechanisms are unsuccessful. |
| Paragraph 1, failure types | `partial_total_failure_in_scope`: given contractual performance, insurmountable difficulties and causal attribution, both partial and total failure satisfy the applicability condition. |
| Paragraph 1, monetary constraints | `reasonable_allocation_conserves`: an allocation accepted by the external assessment conserves the underlying loss, and neither party's share exceeds that loss. |
| Paragraph 1, unequal allocation | `unequal_allocation_witness`: if an external assessment accepts shares of 30 and 70 cents, the model permits that unequal allocation of 100 cents. It does not establish that the ratio is legally reasonable in a particular dispute. |
| Paragraph 2, triggering duties | `duties_required_iff`: notification and mitigation duties arise exactly when contractual performance is underway and the qualifying threat has been discovered. |
| Paragraph 2, pre-failure duties | `duties_before_actual_failure`: if the duties have arisen but actual failure has not occurred, paragraph 1 remains inapplicable while paragraph 2 duties remain in force. |
| Paragraph 2, duty independence | `duties_independent_of_outcome`: changing the actual development outcome does not change whether the notification and mitigation duties arise. |
| Paragraph 2, duty prerequisite | `no_duty_no_liability`: absent duties under this paragraph, increased-loss liability is not established under it. |
| Paragraph 2, causation | `no_causal_increase_no_liability`: zero causally attributable increased loss precludes liability under this paragraph. |
| Paragraph 2, full compliance | `full_compliance_no_liability`: compliance with both duties precludes liability under this paragraph. |
| Paragraph 2, established liability | `liability_pay_iff`: the model confirms payment of n exactly when the duties have arisen, causal increased loss is nonzero, both duties were omitted and n equals the causal increased loss. This conservative confirmation branch does not exclude liability for a single omission. |
| Paragraph 2, interpretation review | `single_omission_review_iff`: review is required exactly when the duties have arisen, causal increased loss is nonzero and precisely one duty was omitted. |
| Paragraph 2, liability limits | `liability_limited_to_causal_increase`: established compensation equals causal increased loss and does not exceed total loss. |
| Paragraph 2, separation of losses | `liability_independent_of_other_losses`: changing underlying loss or unrelated increased loss, with other facts unchanged, does not alter this paragraph's liability amount or status. |
| Paragraph 2, outcome independence | `liability_independent_of_outcome`: changing the actual development outcome does not change the increased-loss liability result. |
| Paragraph 2, interpretation domain | `candidates_share_domain`: both interpretation candidates cover the same notification and mitigation duty domain. |
| Paragraph 2, single omission | `mixed_omission_candidates_diverge`: with nonzero causal increased loss and exactly one omitted duty, the both-omissions candidate denies liability and the either-omission candidate affirms it. |
| Paragraph 2, interpretive disagreement | `single_omission_disagreement`: a concrete common-domain case involving timely notice, omitted mitigation and causal increased loss yields conflicting candidate conclusions. |
| Interpretation kernel safeguard | `candidates_not_current`: neither unverified candidate belongs to the current acceptable rule set. |
| Paragraphs 1 and 2, temporal boundary | `pre_failure_witness`: discovery before actual failure triggers notification and mitigation duties without activating actual-failure risk allocation. |
| Paragraph 1, causation counterexample | `unrelated_failure_witness`: total failure and insurmountable difficulties without a causal link do not activate paragraph 1. |
| Paragraph 2, absence of causation | `omission_without_causation_witness`: omission of both duties, underlying loss of 100 cents, unrelated increased loss of 50 cents and zero causal increased loss do not establish liability under this paragraph. |
| Paragraphs 1 and 2, monetary witness | `enlarged_loss_only_witness`: total loss is 170 cents, consisting of 100 cents underlying loss, 50 cents unrelated increase and 20 cents causal increase. The underlying risk follows reasonable sharing, while compensation under paragraph 2 is limited to 20 cents. |
| Paragraph 2, both mixed directions | `both_mixed_directions_witness`: timely notice without appropriate mitigation, and appropriate mitigation without timely notice, both require review when causal increased loss exists. |

### 4. Open interpretive question

Further legal review is needed to determine whether Article 858(2) requires omission of both duties for liability, or whether omission of either duty accompanied by causally attributable increased loss is sufficient.

The existing `CnLaw.Kernel.Interpretation` kernel represents two alternative hypotheses:

- `bothOmissionsCandidate`: both duties must have been omitted.
- `eitherOmissionCandidate`: omission of either duty may satisfy the omission requirement.

Both candidates use `.literal`, `.unverified` and `.counterfactualOrDraft`. They are explicitly unverified comparative hypotheses rather than asserted authoritative interpretations.

The disagreement is retained as an `interpretiveGap` review lead. It is not presented as an established legislative defect.

The discretionary assessment of reasonable allocation proportions is not itself treated as a normative defect.

Review reference: [DevelopmentRisk project card](https://github.com/orgs/lean-cn-law/projects/1/views/1?pane=issue&itemId=339656606).
