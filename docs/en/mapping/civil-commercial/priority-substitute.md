# Construction Price Priority: Substitute Proceeds

## Task and Model

- Task: JG20.
- PR: [1997](https://github.com/lean-cn-law/lean-cn-law/pull/1997).
- Branch: `feat/construction-priority-proceeds-time`.
- Baseline: `1e9ac5401196910fbbfefbfcd7d756d805a5a406`.
- Module: [PrioritySubstitute.lean](../../../../CnLaw/Semantics/CivilCommercial/Contracts/PrioritySubstitute.lean).
- Namespace: `CnLaw.Semantics.PrioritySubstitute`.

This module examines priority satisfaction from substitute
proceeds under Article 20 of Judicial Interpretation
Fa Shi [2026] No. 12, together with the temporal scope
specified by Article 23.

It does not reimplement the determination of the project and
amount under Article 17, exercise through discount agreements
under Article 18, assignee review under Article 19, commencement
of the exercise period under Article 21, or priority ranking
and distribution.

## 1. Legal Sources and Editions

| Source | Edition date | Effective date | Declaration |
|---|---|---|---|
| Fa Shi [2026] No. 12, Article 20 | 2026-03-17 | 2026-06-30 | `art20Source` |
| Article 23, paragraph 1 | 2026-03-17 | 2026-06-30 | `art23p1Source` |
| Article 23, paragraph 2 | 2026-03-17 | 2026-06-30 | `art23p2Source` |
| Article 23, paragraph 3 | 2026-03-17 | 2026-06-30 | `art23p3Source` |
| Civil Code, Article 807 | 2020-05-28 | 2021-01-01 | `art807Source` |
| Fa Shi [2020] No. 25, Article 41 | 2020-12-25 | 2021-01-01 | `interp1Art41Source` |

Official texts:

- [Supreme People's Court: Construction Contract Interpretation II](https://www.court.gov.cn/zixun/xiangqing/504221.html)
- [Civil Code of the People's Republic of China](https://www.court.gov.cn/zixun/xiangqing/233181.html)
- [Supreme People's Court: Construction Contract Interpretation I](https://www.court.gov.cn/zixun/xiangqing/282111.html)

Interpretation II was adopted on 17 March 2026,
published on 29 June 2026, and became effective
on 30 June 2026.

The edition date follows the adoption date recorded in
the repository corpus. Adoption, publication and
commencement dates remain distinct.

The Civil Code uses the registered identifier `cn_03_001`.

Neither construction contract interpretation appears in
the baseline national statute index. The sources therefore
use the pending identifiers:

- `.pending "construction_contract_interp2" ...`
- `.pending "construction_contract_interp1" ...`

Repository evidence:

- [National statute index](https://github.com/lean-cn-law/lean-cn-law/blob/1e9ac5401196910fbbfefbfcd7d756d805a5a406/reports/national_300_skeleton_index.json)
- [Interpretation II corpus](https://github.com/lean-cn-law/lean-cn-law/blob/1e9ac5401196910fbbfefbfcd7d756d805a5a406/corpus/construction_contract_interp2.md)
- [Interpretation I corpus](https://github.com/lean-cn-law/lean-cn-law/blob/1e9ac5401196910fbbfefbfcd7d756d805a5a406/corpus/construction_contract_interp1.md)

Corpus keys are not registered national statute identifiers.

Pending registration does not imply that the interpretation
is ineffective. Nor does it establish successful independent
Norm location or agreement verification.

## 2. Interpretation and Scope

`art20Reading` records literal, systematic and purposive
interpretation of Article 20, grounded in the underlying
construction price priority under Civil Code Article 807.

The Supreme People's Court's accompanying
[official explanatory interview](https://www.court.gov.cn/zixun/xiangqing/504201.html)
identifies substitution as the basis of Article 20.

The model does not require the damaged, destroyed or
expropriated original project to remain capable of actual
discount or auction.

`underlyingPriority` represents an external legal assessment
of whether the underlying construction price priority
exists and may lawfully be asserted.

It is not presented as an additional independently
enumerated condition in Article 20. It does not require
the contractor to obtain an earlier final judgment
confirming the priority.

The module does not independently determine the existence
or continuation of the underlying right, the exercise period,
ranking against other creditors, or the amount recoverable.

## 3. Statutory Enumerations and Shared Actions

### Project events

| Statutory term | Typed representation |
|---|---|
| 毁损 — damage | `ProjectEvent.damaged` |
| 灭失 — destruction or loss | `ProjectEvent.destroyed` |
| 被征收 — expropriation | `ProjectEvent.expropriated` |

`eventList` binds the actual typed list to the reading of
Article 20. `eventMapping` maps the individual statutory terms.

`eventEvidence` uses that list in the actual assessment.

`ProjectEvent` is classified as a non-action type.

### Substitute proceeds

| Statutory term | Typed representation |
|---|---|
| 保险金 — insurance proceeds | `ProceedsKind.insurance` |
| 赔偿金 — damages | `ProceedsKind.damages` |
| 补偿金 — compensation | `ProceedsKind.compensation` |

`proceedsList`, `proceedsMapping` and `proceedsEvidence`
respectively represent the statutory list, the mapping
of source terms, and the actual evidence assessment.

`ProceedsKind` is classified as a non-action type.

The two enumerations are independent.

Article 20 does not prescribe an exclusive pairing
between damage and insurance proceeds, destruction
and damages, or expropriation and compensation.

`art20_all_nine_pairs` proves that every combination
of the three listed events and three listed categories
of proceeds reaches the support branch when the
remaining conditions, including actual correspondence,
are established.

It does not prove that all nine combinations necessarily
occur in practice, or that listed events and proceeds
automatically correspond.

### Claim action

| Source term | Local representation | Shared action |
|---|---|---|
| 主张优先受偿 — claim priority satisfaction | `ClaimAction.claimPriority` | `request` |

`ClaimAction` is classified as `legal_action`.

`claimActionMapping` is grounded in the statutory wording.
`claimActionAdapter` provides the shared action vocabulary
adapter. `claimEvidence` connects the actual assertion
of the claim to the assessment.

The shared action `request` describes an abstract act
of requesting. It does not establish that the court
has granted the claim.

## 4. Evidence and Legal Effects

`Option Bool` has the following interpretation:

| Value | Meaning |
|---|---|
| `some true` | Established |
| `some false` | Refuted |
| `none` | Not established either way |

Listed categories use `Option (Sum α Unit)`:

| Value | Meaning |
|---|---|
| `some (.inl value)` | Established listed category |
| `some (.inr ())` | Established to be outside the listed categories |
| `none` | Category remains unverified |

The `inr` branch is not an additional statutory
enumeration constructor. It preserves evidence
of a non-listed category.

`substituteModel.expected` is the actual case assessment
and directly uses `assess`.

The result is a pair:
`(temporal scope, Article 20 support conditions)`.

| Result | Meaning |
|---|---|
| `(some true, some true)` | Article 20 support conditions established |
| `(some true, some false)` | At least one relevant condition refuted |
| `(some true, none)` | Relevant facts remain unverified |
| `(some false, none)` | Outside Interpretation II's temporal scope |
| `(none, none)` | Temporal scope remains unverified |

A refuted condition remains refuted even if another
condition is unverified.

Unknown evidence is not negative evidence and does
not automatically produce a final judgment rejecting
the contractor's claim.

Failure to establish the Article 20 conditions does not
necessarily extinguish the underlying construction price
priority, another exercise route or an ordinary claim.

## 5. Scenarios, Boundaries and Theorem Navigation

All declarations below are in
`CnLaw.Semantics.PrioritySubstitute`.

| Scenario | Source | Boundary or model | Theorem |
|---|---|---|---|
| JG20-S1: three project events | Article 20 | Actual `eventList` | `every_listed_event_recognized` |
| JG20-S1: three proceeds categories | Article 20 | Actual `proceedsList` | `every_listed_proceeds_recognized` |
| JG20-S1: all nine combinations | Article 20 | No additional exclusive pairing | `art20_all_nine_pairs` |
| JG20-S1: complete support conditions | Article 20; Civil Code 807 | Actual `LegalModel` assessment | `art20_support_iff` |
| JG20-S2: correspondence and receipt | Article 20 | Both facts control the result for arbitrary cases | `correspondence_and_receipt_control_result` |
| JG20-S2: unrelated proceeds | Article 20 | Established negative fact | `noncorresponding_proceeds_not_supported` |
| JG20-S2: proceeds not obtained | Article 20 | Non-receipt distinct from unknown receipt | `proceeds_not_obtained_not_supported` |
| JG20-S2: unknown correspondence | Article 20 | Unknown cannot establish support | `unknown_correspondence_cannot_establish_support` |
| JG20-S2: unknown receipt | Article 20 | Unknown cannot establish support | `unknown_receipt_cannot_establish_support` |
| Unknown and non-listed categories | Article 20 | Distinguishes uncertainty and refutation | `event_missing_unknown`, `event_outside_list_refuted`, `proceeds_missing_unknown`, `proceeds_outside_list_refuted` |
| Valid acceptance date | Article 23 | Shared Gregorian `Ymd` | `art23_valid_acceptance` |
| Missing and invalid dates | Article 23 | Preserves unknown | `art23_missing_acceptance`, `art23_invalid_acceptance` |
| Not a newly accepted first-instance case | Article 23 | Outside temporal scope | `art23_not_new_first_instance` |
| Outside temporal scope | Article 23 | No merits rejection inferred | `outside_scope_no_merits` |
| Unknown temporal scope | Article 23 | No merits determination | `unknown_scope_no_merits` |
| Actual model binding | Article 20 | Not a parallel or decorative binding | `bound_model_is_actual_assessment` |

## 6. Non-vacuous Counterexamples

The source includes synthetic scenarios covering:

1. All nine combinations of the three project events
   and three substitute proceeds categories.
2. Changing only correspondence while holding other
   facts fixed: established, refuted and unknown.
3. Changing only receipt while holding other facts
   fixed: established, refuted and unknown.
4. Refuted correspondence with unknown receipt.
5. Unknown correspondence with established non-receipt.
6. Both correspondence and receipt unknown.
7. Newly accepted first-instance cases dated
   29 June, 30 June and 1 July 2026.
8. Missing dates, 31 June and 29 February in a non-leap year.
9. Cases not newly accepted at first instance and
   unknown procedural classification.
10. Negative and unknown evidence concerning contractor
    status, underlying priority, project event, proceeds
    category and assertion of the claim.

These are kernel proof targets for model discrimination,
not actual judgments or established legislative defects.

## 7. Relationships with Other Provisions

Civil Code Article 807 supplies the underlying
construction price priority rule.

Article 41 of Interpretation I remains relevant to
the general exercise period.

This module does not calculate the expiration of
eighteen calendar months and does not replace that
period with 540 days.

Article 20 concerns substitute proceeds.
Article 21 concerns commencement of the exercise period.

This module does not infer a new commencement date
from the actual receipt of substitute proceeds.

The existing `ConstructionPricePriority` module handles
general entitlement, ranking, distribution and timing.

Its assessment of suitability for discount or auction
is not imported as a necessary condition for
the substitute proceeds route.

This avoids imposing an unsupported exclusion when
the original project no longer exists.

Article 23, paragraph 3, governs inconsistencies with
earlier judicial interpretations. It does not imply
wholesale repeal of those interpretations.

## 8. Alternative Readings and Neutral Review Questions

The implemented reading concerns substitute proceeds
that have actually been obtained.

A broader substitution-based interpretation might protect
an established but not yet paid insurance, damages or
compensation claim.

That broader interpretation is not adopted here as
an established rule of current law.

The non-receipt result does not imply that a future
payment claim can never receive protection through
another lawful route.

Questions reserved for legal review include:

- Does obtaining proceeds require completed payment,
  or may established and controllable substitute property
  also qualify?
- Which recipient of substitute proceeds may be subject
  to a contractor's lawful priority claim?
- How should proceeds covering several projects be
  attributed to the relevant contracted project?
- How should substitute project value be distinguished
  from other losses in mixed payments, partial damage
  or partial expropriation?
- Before proceeds are paid, are preservation,
  enforcement or other lawful claim routes available?

These matters remain subject to external factual
and legal assessment.

The module does not classify them as `legislativeDefect`
or claim to establish an interpretation-robust legal defect.

## 9. Official Cases and Verification Status

The Supreme People's Court published six accompanying
[typical cases on 29 June 2026](https://www.court.gov.cn/zixun/xiangqing/504211.html).

The searched collection contains no identified case
directly deciding priority satisfaction from substitute
proceeds under Article 20.

Other construction price or discount compensation cases
are not treated as substitutes for such a case.

All counterexamples in this module are synthetic.
No fictitious judicial decision is cited.

The author checked the fixed-baseline LegalModel,
attributes, shared action vocabulary, TimePeriod interfaces
and official legal sources.

An independent Python reference model was used to check
6,561 combinations of seven three-valued evidential
conditions and three temporal states, nine category
combinations, four single-field contrasts, and four
date boundaries.

These reference checks do not constitute Lean kernel
verification.

Lean and Lake were unavailable in the delivery environment.
Target compilation, actual axiom auditing, repository-wide
structural validation and Norm discovery remain unverified.

Required follow-up commands:

- `lake build CnLaw.Semantics.CivilCommercial.Contracts.PrioritySubstitute`
- Import the module in a temporary external driver and
  execute `#print axioms` for all public theorems.
- `python3 scripts/check_semantics_conformance.py --base 1e9ac5401196910fbbfefbfcd7d756d805a5a406`
- `python3 scripts/build_norm_verify.py --report`

The structural check must run against a local HEAD
containing the proposed changes.

No generated file, script or unrelated module is modified.
This delivery does not establish independent review
approval or readiness for merge.
