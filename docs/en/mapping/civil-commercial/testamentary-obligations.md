---

## Testamentary Inheritance and Legacies Subject to Obligations

### Legal sources and versions

- Civil Code of the People's Republic of China, Article 1144,
  first and second sentences, adopted on 28 May 2020,
  effective from 1 January 2021.
  [Official text](https://www.court.gov.cn/zixun/xiangqing/233181.html)
- Interpretation (I) of the Supreme People's Court on the
  Application of the Succession Book of the Civil Code,
  Article 29, Fa Shi [2020] No. 23,
  effective from 1 January 2021.
  [Official text](https://www.court.gov.cn/zixun/xiangqing/282091.html)
- Corpus: `corpus/civil_code_succession.md` and
  `corpus/civil_code_succession_interp1.md`.
- Module:
  `CnLaw.Semantics.CivilCommercial.Succession.TestamentaryObligations`.
- Namespace:
  `CnLaw.Semantics.Succession.TestamentaryObligations`.

### Normative projections and factual premises

The first sentence of Article 1144 imposes a duty on an heir
or legatee receiving an estate subject to an obligation.
Its second sentence permits judicial cancellation of the right
to receive the burdened portion where nonperformance lacks
justification and an interested person or relevant organization
requests cancellation.

Article 29 expressly addresses obligations capable of performance
and requests by beneficiaries or other heirs. Following cancellation,
the requesting heir or beneficiary is responsible for performing
the obligation according to the testator's wishes and accepting
the estate.

Each `CaseFacts` instance concerns one original recipient,
one estate portion and its associated obligation.
Testamentary validity, claimant status, attachment of obligations,
performance, feasibility, justification, requests and judicial
outcomes are externally established facts.

`Fact` distinguishes affirmative, negative, pending and conflicting
evidence. A definite negative blocks conjunction; a definite
affirmative satisfies disjunction. Remaining unresolved combinations
retain conflicting or pending status.
These are evidence-state conventions, not rules allocating
the burden of proof.

`claimant p` binds the request and four independently established
statuses to one claimant identifier. These statuses may overlap;
none is automatically inferred from another.

`mayCancel1144` and `mayCancel29` separately project the express
conditions of the two provisions. Neither mandates cancellation
nor establishes that cancellation has occurred.
`actualCancellation` records the externally established judicial
outcome within the burdened portion.

`continuation29` represents the linked normative path of performing
the obligation according to the testator's wishes and accepting
the burdened estate. It does not establish completed performance
or actual acquisition of property.

### Theorem mapping

All theorems below belong to the namespace identified above.

| Theorem | Legal basis and precise conclusion |
| --- | --- |
| `meet_yes_iff` | Evidence conjunction is affirmative exactly when both inputs are affirmative. |
| `join_yes_iff` | Evidence disjunction is affirmative exactly when at least one input is affirmative. |
| `neg_yes_iff` | Evidence negation is affirmative exactly when its input is definitely negative. |
| `meet_no_left` | A definitely negative left input makes conjunction negative. |
| `meet_no_right` | A definitely negative right input makes conjunction negative. |
| `scope_yes_iff` | Arts. 1144 and 29: the transfer is within scope exactly when it is testamentary inheritance or a legacy. |
| `court_yes_iff` | The judicial cancellation status is affirmative exactly when cancellation is recorded. |
| `duty_iff` | Art. 1144, first sentence: the duty is affirmed exactly when the transfer is within scope and an obligation is attached. |
| `default_iff` | Art. 1144, second sentence, and Art. 29: their common default conditions are affirmed exactly when the duty is established, nonperformance is established and justification is definitely absent. |
| `request1144_iff` | Art. 1144, second sentence: the request condition is affirmed exactly when the same claimant requested cancellation and is an interested person or relevant organization. |
| `request29_iff` | Art. 29: the request condition is affirmed exactly when the same claimant requested cancellation and is a beneficiary or another heir. |
| `may_cancel1144_iff` | Art. 1144, second sentence: the textual conditions permitting cancellation are affirmed exactly when the common default conditions and its request conditions are affirmed. |
| `may_cancel29_iff` | Art. 29: the textual conditions permitting cancellation are affirmed exactly when the common default conditions, feasibility and its request conditions are affirmed. |
| `actual_cancellation_iff` | Actual cancellation within this model is affirmed exactly when an in-scope burdened portion is subject to an actual judicial cancellation. |
| `successor_path_iff` | Art. 29: a claimant's continuation path is affirmed exactly when actual cancellation and that claimant's Art. 29 cancellation conditions are affirmed. |
| `continuation_coupled` | Art. 29: performing according to the testator's wishes and accepting the burdened estate both have the same status as that claimant's continuation path. |
| `code_feasibility_independent` | Changing feasibility alone does not change the textual projection of Art. 1144, second sentence. |
| `impossible_blocks29` | Established impossibility of performance blocks the Art. 29 cancellation conditions and continuation path. |
| `justified_blocks` | Established justification blocks both cancellation-condition projections and the Art. 29 continuation path. |
| `performed_blocks` | Established performance blocks both cancellation-condition projections and the continuation path. |
| `no_request_blocks` | Established absence of a request by the claimant blocks both cancellation-condition projections and that claimant's continuation path. |
| `no_cancellation_before_ruling` | An undecided case or a judicial refusal to cancel establishes neither actual cancellation nor an Art. 29 continuation path. |
| `unburdened_unaffected` | An established unburdened portion has no duty, cancellation conditions, actual cancellation or continuation path under this model. |
| `other_claimants_irrelevant` | Arbitrary replacement of the claimant-record function leaves both cancellation-condition projections and the current claimant's continuation path unchanged if that claimant's record and other case fields remain unchanged. |
| `both_transfer_kinds` | Closed witness: both testamentary inheritance and a legacy generate the duty; the legacy meets both cancellation-condition projections; an out-of-scope transfer generates no modeled duty. |
| `permission_not_cancellation` | Both cancellation-condition projections can be affirmative without actual cancellation or continuation before a ruling; judicial refusal likewise produces no actual cancellation. |
| `actual_cancellation_enables_continuation` | In a witness satisfying Art. 29, actual cancellation enables both performance and acceptance paths for the same claimant. |
| `feasibility_projection_difference` | Holding other inputs fixed, established impossibility yields an affirmative Art. 1144 textual projection and a negative Art. 29 projection. |
| `organization_only_difference` | A claimant qualifying solely as a relevant organization meets the Art. 1144 conditions but not the Art. 29 conditions; actual cancellation does not automatically give that claimant an Art. 29 continuation path. |
| `other_heir_projection_difference` | In an independent-status witness where only other-heir status is affirmed, the Art. 1144 projection is negative while the Art. 29 projection and post-cancellation continuation path are affirmative. |
| `split_claimants_cannot_combine` | One claimant's qualifying status without a request cannot be combined with another claimant's request without qualifying status to satisfy either request rule or continuation path. |
| `missing_evidence_boundaries` | The specified witnesses preserve pending justification, performance, feasibility or judicial evidence; pending feasibility does not change the Art. 1144 projection. |
| `conflicting_evidence_boundaries` | The specified witnesses preserve conflicting justification, feasibility or judicial evidence. |
| `request_evidence_boundaries` | Under the remaining inputs of the witnesses, a pending request, pending Art. 29 claimant status or conflicting status retains its corresponding evidence state. |
| `actual_ruling_independent_of_permission` | An actual cancellation record and established justification may coexist as inputs; negative cancellation-condition projections do not erase the recorded judgment. |
| `attached_part_only` | Changing the witness to an unburdened portion makes modeled actual cancellation and continuation negative. |

### Textual differences and review boundaries

The provisions retain their respective express claimant categories
and feasibility conditions.

`feasibility_projection_difference`,
`organization_only_difference` and
`other_heir_projection_difference` exhibit differences between
textual projections on identical formal inputs.
They do not establish a substantive conflict between binding laws.

Independent status inputs allow examination of different fact
combinations but do not establish that the real legal statuses
are mutually exclusive. The relationship between impossibility
and justification also requires external legal assessment and
is not imposed to eliminate projection differences.

Legal review remains necessary concerning disposition of the
estate following a relevant organization's request, coordination
of claimant categories between the provisions, and the interpretive
relationship between feasibility and Article 1144.

Judicial discretion is not automatic cancellation.
Where several claimants satisfy the continuation conditions,
the model identifies their respective normative paths without
awarding the entire estate to each claimant or resolving priority,
competition or shares.

Excluded are testamentary validity, legality and factual assessment
of obligations, Article 1125 disqualification, legacy-support
agreements, actual delivery, changes in property rights and
independent grounds affecting unburdened portions.

No established legislative defect is claimed.
Review matters are linked to the
[project item](https://github.com/orgs/lean-cn-law/projects/1/views/1?pane=issue&itemId=339511441).
