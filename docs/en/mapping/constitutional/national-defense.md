---

## National Defense Law · Compensation for direct economic loss

[National Defense Law of the PRC](https://xzca.miit.gov.cn/zwgk/zcwj/flfg/art/2022/art_b0172c706da44ac1a2b19ab25fb13a90.html), revised on 2020-12-26 and effective from 2021-01-01 under Art. 73. Arts. 51(2), 58(2) and 73 match the pinned mirror `lexifina/china-law@8cfb75cf` in wording and punctuation. Only this revision is recorded. A lookup on the preceding day leaves earlier law unresolved.

Module `CnLaw.Semantics.Constitutional.NationalDefense.Compensation`, theorem prefix `CnLaw.Semantics.NationalDefense`. Evaluate one claimant and one loss at a time. External facts may be established, negated or undetermined.

| Provision | Scenario and boundary | Model and proof |
| --- | --- | --- |
| Art. 51(2) | A candidate people's government meets the threshold at or above county level. A lower level fails. The direct economic loss must arise from the corresponding expropriation or requisition. Status under one expropriation cannot be paired with causation from a separate requisition. | `duty`, `duty_iff` |
| Art. 51(2) | Unknown level prevents confirmation of the duty. A negative finding on direct economic loss still rules out this route. | `unknown_level` |
| Art. 58(2) | Citizens and organizations qualify separately. The model reads national defense construction and military activities as alternative causes. An organization suffering direct economic loss solely from the former may qualify without any taking, leaving Art. 51(2) unsatisfied. | `eligibility`, `eligibility_iff` |
| Art. 58(2) | For an organization with direct economic loss, excluding construction while military causation remains unresolved leaves eligibility undetermined. | `cause_pending` |
| Both paragraphs | Indirect loss alone satisfies neither provision. | `indirect_loss` |

Art. 51 requires fair and reasonable compensation under relevant state provisions. Art. 58 allows compensation under relevant state provisions. The model checks express conditions only. Jurisdiction, amount, adequacy of performance and duplicate payments remain outside its scope. The reading of the listed causes and coordination where both paragraphs cover one loss await legal review. No statutory defect is asserted.
