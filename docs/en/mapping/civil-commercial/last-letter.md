---

## Treatment of a Last Letter as a Holographic Will

### Legal sources

- [Civil Code of the People's Republic of China, Article 1134](https://ipc.court.gov.cn/zh-cn/news/view-371.html).
- [Supreme People's Court Interpretation (I) on the Application of the Succession Book of the Civil Code, Article 27](https://www.court.gov.cn/zixun/xiangqing/282091.html), Fa Shi [2020] No. 23.
- Both provisions took effect on 1 January 2021.
- Repository sources: `corpus/civil_code_succession.md` and
  `corpus/civil_code_succession_interp1.md`.

### Model and scope

Lean module: `CnLaw.Semantics.CivilCommercial.Succession.LastLetter`.

Theorem namespace: `CnLaw.Semantics.LastLetter`.

The model reuses `WillDate`, `hasCompleteYMD`, and
`isFormallyValidWill` from `WillFormalityRequirements`.

Article 27 expressly addresses particular contents of a last letter
concerning the posthumous disposition of personal property,
the deceased's genuine intention, personal signature, a complete
year-month-day date, and the absence of contrary evidence.

`literal27` checks these express conditions independently.
`formal1134` independently checks personal handwriting,
personal signature, and date completeness.

Factual findings are represented by `.yes`, `.no`, and `.pending`.
A confirmed negative takes precedence over an unresolved finding.
An unresolved finding cannot substitute for a confirmed positive.

`noContraryEvidence` is a positive condition: `.no` means contrary
evidence exists, while `.pending` means verification is incomplete.

| Verification circumstances | `assess` output |
|---|---|
| At least one express Article 27 condition is confirmed unmet | `.unmet` |
| No express condition is confirmed unmet, but not all are confirmed | `.pending` |
| Both the express Article 27 conditions and Article 1134 formal requirements are confirmed | `.mayTreat` |
| The express Article 27 conditions are satisfied, but personal handwriting is not confirmed | `.legalReview` |

`.mayTreat` preserves the permissive nature of treatment as a
holographic will. It does not require recognition or establish
the ultimate validity of the will.

### Theorem mapping

| Lean theorem | Verified proposition |
|---|---|
| `both_yes_iff` | A conjunction of two findings is satisfied if and only if both findings are confirmed positive. |
| `both_no_iff` | A conjunction of two findings is unmet if and only if at least one finding is confirmed negative. |
| `finding_pending_iff` | A finding is pending if and only if it is neither confirmed positive nor confirmed negative. |
| `dateFact_yes_iff` | Date verification succeeds if and only if the year, month, and day are complete. |
| `dateFact_no_iff` | Date verification fails if and only if the year, month, and day are incomplete. |
| `literal27_yes_iff` | The express Article 27 conditions are satisfied if and only if all five conditions are confirmed satisfied. |
| `literal27_no_iff` | The express Article 27 conditions are unmet if and only if at least one condition is confirmed unmet. |
| `literal27_pending_iff` | The express Article 27 conditions are pending if and only if they are not all confirmed satisfied and none is confirmed unmet. |
| `art1134_form_iff` | Article 1134 formal verification succeeds if and only if personal handwriting, personal signature, and date completeness are confirmed. |
| `literal27_handwriting_independent` | Changing only the handwriting finding does not change verification of the express Article 27 conditions. |
| `assessment_may_treat_iff` | The permissive-treatment branch is returned if and only if both the express Article 27 conditions and Article 1134 formal requirements pass verification. |
| `assessment_unmet_iff` | The unmet branch is returned if and only if the express Article 27 conditions are confirmed unmet. |
| `assessment_pending_iff` | The pending branch is returned if and only if verification of the express Article 27 conditions is pending. |
| `assessment_review_iff` | The legal-review branch is returned if and only if the express Article 27 conditions are satisfied but Article 1134 formal verification does not pass. |
| `handwriting_review_iff` | The legal-review branch is returned if and only if the express Article 27 conditions are satisfied and personal handwriting is not confirmed. |
| `contrary_evidence_switch` | With the other four express conditions satisfied, varying only the contrary-evidence finding produces satisfied, unmet, and pending results respectively. |
| `contrary_evidence_treatment_switch` | With disposition, genuine intention, and Article 1134 formal requirements satisfied, varying only the contrary-evidence finding produces permissive-treatment, unmet, and pending results respectively. |
| `missing_date_blocks_both` | Confirmed omission of any year, month, or day makes the express Article 27 conditions unmet and Article 1134 formal verification unsuccessful. |
| `assessLetter_append` | For arbitrary content lists, assessment of their concatenation equals the concatenation of their separate assessments. |
| `partial_content_treatment` | Between arbitrary preceding and following contents, an item satisfying both checks may be treated as a holographic will; an adjacent item unrelated to posthumous personal-property disposition does not thereby enter that pathway. |
| `contrary_evidence_examples` | Concrete cases distinguish confirmed absence of contrary evidence, existence of contrary evidence, and unresolved evidence verification while holding other conditions fixed. |
| `handwriting_boundary_examples` | A concrete non-handwritten letter satisfies the express Article 27 conditions but fails Article 1134 formal verification. Both negative and unresolved handwriting findings lead to legal review; confirmed handwriting permits the treatment branch. |
| `missing_date_examples` | With the other conditions satisfied, omission of the year, month, or day separately produces the unmet branch. |
| `mixed_content_examples` | Permissive-treatment, unmet, and pending contents can coexist in one letter; an empty content list produces no assessment results. |

### Legal review and modelling boundaries

Article 27 does not expressly mention personal handwriting,
whereas Article 1134 expressly requires it.

The model retains both verification results and a counterexample
to their equivalence. It neither adds handwriting to the express
conditions of Article 27 nor infers that Article 1134's handwriting
requirement has been waived.

Whether and under what circumstances non-handwritten letters may
receive holographic-will treatment under Article 27, and how the
two provisions interact, remain questions for legal review.

The review branch is a conservative modelling policy, not an
additional statutory procedure or a finding of an established
normative conflict.

Review coordination:
https://github.com/orgs/lean-cn-law/projects/1/views/1?pane=issue&itemId=339641986

The model assumes externally identified contents of a natural
person's last letter. Signature authenticity, genuine intention,
property ownership, contrary evidence, and its applicable scope
are externally determined.

Dates are checked for completeness only. A `none` date component
means a confirmed omission, not an unread or unexamined date.

No automatic conversion of the entire letter into a will is
inferred. The model does not allocate burdens of proof or determine
testamentary capacity, fraud, coercion, alternative testamentary
forms, revocation, amendment, reserved shares, or ultimate validity.
