# Construction Quality Retention: Calculation Basis and Commencement of the Return Period

## 1. Task and scope

- Task: JG14.
- PR: [2004](https://github.com/lean-cn-law/lean-cn-law/pull/2004).
- Target branch: `feat/construction-settlement-rules`.
- Pinned baseline: `f9dcd6bc908a8b45fbc9f2315cadbc388396db5b`.
- Module: [RetentionReturnStart.lean](../../../../CnLaw/Semantics/CivilCommercial/Contracts/RetentionReturnStart.lean).
- Namespace: `CnLaw.Semantics.RetentionReturnStart`.
- Architectural reference: [PR #1997](https://github.com/lean-cn-law/lean-cn-law/pull/1997).

This module formalizes the two paragraphs of Article 14 of
SPC Judicial Interpretation No. 12 of 2026 concerning the
calculation basis for construction quality retention and
the commencement of its return period.

The two scenarios are:

- JG14-S1: termination of a construction contract.
- JG14-S2: an invalid construction contract and unfinished work.

The module does not duplicate the Article 10 proportional
valuation model in `ConstructionTerminationPrice` or the
retention-management calculations in `ContractorPaymentRetention`.

It does not calculate retention percentages, statutory caps,
actual retention amounts, period lengths, expiry dates,
or final amounts payable.

## 2. Legal sources, editions and registration status

| Provision | Edition | Effective date | Source declaration |
|---|---|---|---|
| Interpretation II, Art. 14(1) | 2026-03-17 | 2026-06-30 | `art14p1Source` |
| Interpretation II, Art. 14(2) | 2026-03-17 | 2026-06-30 | `art14p2Source` |
| Interpretation II, Art. 23(1) | 2026-03-17 | 2026-06-30 | `art23p1Source` |
| Interpretation II, Art. 23(2) | 2026-03-17 | 2026-06-30 | `art23p2Source` |
| Interpretation II, Art. 23(3) | 2026-03-17 | 2026-06-30 | `art23p3Source` |
| Civil Code, Art. 793(1) | 2020-05-28 | 2021-01-01 | `art793p1Source` |
| Civil Code, Art. 806(3) | 2020-05-28 | 2021-01-01 | `art806p3Source` |
| Interpretation I, Art. 17(1), introductory clause | 2020-12-25 | 2021-01-01 | `interp1Art17p1Source` |
| Interpretation I, Art. 17(2) | 2020-12-25 | 2021-01-01 | `interp1Art17p2Source` |

Official sources:

- [SPC Interpretation II](https://www.court.gov.cn/zixun/xiangqing/504221.html)
- [SPC Interpretation I](https://www.court.gov.cn/zixun/xiangqing/282111.html)
- [Civil Code of the People's Republic of China](https://www.court.gov.cn/zixun/xiangqing/233181.html)
- [Government reproduction of the Civil Code](https://tjca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_20cf1a2e1b854924b5caa744c8045d1f.html)

Interpretation II was adopted on 17 March 2026, promulgated
on 29 June 2026, and became effective on 30 June 2026.

Interpretation I was adopted on 25 December 2020, promulgated
on 29 December 2020, and became effective on 1 January 2021.

The adoption date is used as the corpus edition identifier.
Edition, promulgation, and commencement dates are distinguished.

Registration identifiers:

- Civil Code: `.registered "cn_03_001"`.
- Interpretation I: `.pending "construction_contract_interp1"`.
- Interpretation II: `.pending "construction_contract_interp2"`.

Read-only checks were performed against the public pinned baseline:

- [Corpus manifest](https://github.com/lean-cn-law/lean-cn-law/blob/f9dcd6bc908a8b45fbc9f2315cadbc388396db5b/corpus/manifest.json).
- [National 300 statute skeleton index](https://github.com/lean-cn-law/lean-cn-law/blob/f9dcd6bc908a8b45fbc9f2315cadbc388396db5b/reports/national_300_skeleton_index.json).
- [Civil Code NormVerify edition](https://github.com/lean-cn-law/lean-cn-law/blob/f9dcd6bc908a8b45fbc9f2315cadbc388396db5b/CnLaw/Generated/CivilCommercial/NormVerify.lean).

Both interpretations have corpus identifiers, but formal
registration was not found in the cited national statute index.

Corpus membership is not equivalent to formal registration.

The citation to Article 17(1) of Interpretation I is expressly
limited to its introductory clause. This module does not claim
to formalize its three return conditions.

No independently verified Norm location or successful
extraction-conformance result is claimed for either interpretation.

## 3. Model architecture

### 3.1 Sources, readings and executable judgments

`art14Reading` applies literal, systematic and purposive
interpretation, using Article 14(1) as the primary source and
Article 14(2) and the related provisions as supporting sources.

`temporalReading` specifies the temporal application of Article 23.

| Declaration | Type or function |
|---|---|
| `basisModel` | `LegalModel (List RetentionBasis)` |
| `basisMapping` | Source-bound enumeration of both calculation bases |
| `actionModel` | `LegalModel (List RetentionAction)` |
| `actionMapping` | Source-bound enumeration of both claims |
| `actionAdapter` | Shared `Action.request` adapter |
| `temporalModel` | Executable Article 23 applicability judgment |
| `retentionModel` | Grouped executable judgment under Article 14 |

`retentionModel.expected` is the actual executable rule.

The two same-typed paragraph results are grouped within one
substantive binding. Neither path is registered again as an
overlapping independent comprehensive model.

The public legal theorems directly depend on
`retentionModel.expected` or `temporalModel.expected`.

### 3.2 Enumeration and action mappings

| Source term | Typed value |
|---|---|
| 应得工程价款 | `RetentionBasis.earnedPrice` |
| 应得折价补偿款 | `RetentionBasis.earnedCompensation` |

`RetentionBasis` is a non-action legal representation.

| Claim | Local action | Shared action |
|---|---|---|
| Use earned construction price as the retention basis | `claimPriceBasis` | `request` |
| Use earned value-based compensation as the retention basis | `claimCompensationBasis` | `request` |

`RetentionAction` is a legal action representation.

`actionEvidence` connects both specific actions to their
respective factual evidence fields and participates in the
actual calculation-basis judgments.

Withdrawal, termination and invalidity are examined as
case events or legal states. Article 14 is not treated as
creating a separate right to terminate a contract.

Unknown evidence is represented through `Option` and the shared
`TimeOutcome`, rather than invented statutory enumeration entries.

### 3.3 Evidence and results

The three evidence states of `Option Bool` are:

- `some true`: affirmatively established.
- `some false`: negatively established.
- `none`: not established.

The actual model returns:

`TimeOutcome Bool × Option (PathResult × PathResult)`.

The first component determines temporal applicability.

The second component contains the respective paragraph
results only where temporal applicability is established.

Each paragraph result retains two independent assessments:

- `basis`: the corresponding calculation-basis claim.
- `start`: commencement of the corresponding return period.

A basis result of `determined (some (kind, none))` identifies
the legally supported category but leaves the amount unresolved.

An unresolved amount is distinct from an established zero amount.

`determined none` is not a judgment rejecting the underlying
substantive claim.

`unknown` is not a finding that the relevant fact is false.

## 4. JG14-S1: terminated construction contract

### 4.1 Executable rule

Where termination is established and the contractor advances
the relevant calculation-basis claim, Article 14(1) supports
using the construction price to which the contractor is entitled.

The actual earned price is determined under the Civil Code,
other applicable settlement rules, contractual terms,
construction quality evidence and relevant factual findings.

The commencement date is assessed separately:

- Termination before withdrawal: use the withdrawal date.
- Termination on the withdrawal date: use that date.
- Termination after withdrawal: use the termination date.

Both dates are validated through the shared `Ymd.valid` check.

At calendar-date granularity, this rule is equivalent to
selecting the later of the two dates.

### 4.2 Synthetic comparison

Fix withdrawal on 5 July 2026 and the established earned
construction price at CNY 800,000.

| Termination date | Calculation basis | Commencement |
|---|---:|---|
| 2026-07-04 | CNY 800,000 | 2026-07-05 |
| 2026-07-05 | CNY 800,000 | 2026-07-05 |
| 2026-07-06 | CNY 800,000 | 2026-07-06 |
| Unknown | CNY 800,000 | Unverified |
| 2026-07-32 | CNY 800,000 | Invalid date |

These are synthetic facts, not the actual amounts or
specific dates of an official judgment.

An established calculation basis does not establish
the commencement date.

### 4.3 Theorem navigation

| Scenario or boundary | Theorem |
|---|---|
| Complete paragraph-one branch | `art14p1_branch` |
| Joint basis and date conditions | `art14p1_support` |
| Termination no later than withdrawal | `art14p1_exit_after_or_on_termination` |
| Termination after withdrawal | `art14p1_termination_after_exit` |
| Same-day termination and withdrawal | `art14p1_same_day` |
| No corresponding basis claim | `art14p1_no_basis_claim` |
| Unverified basis claim | `art14p1_unknown_basis_claim` |
| Missing termination date | `art14p1_missing_termination_date` |
| Missing withdrawal date | `art14p1_missing_exit` |
| Invalid termination date | `art14p1_invalid_termination_date` |
| No termination | `art14p1_not_terminated` |
| Unverified termination | `art14p1_unknown_termination` |
| No recalculation of earned price | `art14p1_exact_basis` |
| Independence from compensation input | `art14p1_compensation_irrelevant` |

## 5. JG14-S2: invalid contract and unfinished work

### 5.1 Executable rule

Both contract invalidity and unfinished work must be established.

Where the contractor advances the relevant basis claim,
Article 14(2) supports using the value-based compensation
to which the contractor is entitled.

Earned compensation is not automatically equivalent to the
original contract price, total construction price, amount
already paid, or another unverified amount.

The return period commences on the actual withdrawal date.

Neither the invalidity determination date nor a termination date
is substituted for withdrawal.

The later-date algorithm of paragraph one is not imported
into paragraph two.

### 5.2 Synthetic comparison

Fix withdrawal on 5 July 2026.

Provide a construction price of CNY 800,000, earned compensation
of CNY 600,000, and a separate termination-date input of
6 July 2026 for cross-paragraph isolation testing.

| Changed fact | Paragraph-two basis | Commencement |
|---|---|---|
| Invalid contract and unfinished work | CNY 600,000 | 2026-07-05 |
| Compensation amount unknown | Category established, amount unknown | 2026-07-05 |
| Compensation established as zero | CNY 0 | 2026-07-05 |
| Work completed | Special rule not triggered | Special rule not triggered |
| Completion status unknown | Unverified | Unverified |
| Withdrawal entered as 2026-02-29 | CNY 600,000 | Invalid date |

The zero-amount example tests preservation of the supplied
amount. It does not establish that a specific case necessarily
has a zero-valued retention return claim.

### 5.3 Theorem navigation

| Scenario or boundary | Theorem |
|---|---|
| Complete paragraph-two branch | `art14p2_branch` |
| Joint basis and commencement judgment | `art14p2_support` |
| Completed work | `art14p2_completed` |
| Contract not invalid | `art14p2_not_invalid` |
| Unverified contract validity | `art14p2_unknown_validity` |
| Unverified completion status | `art14p2_unknown_completion` |
| No corresponding basis claim | `art14p2_no_basis_claim` |
| Unverified basis claim | `art14p2_unknown_basis_claim` |
| Missing withdrawal date | `art14p2_missing_exit` |
| Invalid withdrawal date | `art14p2_invalid_exit` |
| Independence from termination date | `art14p2_termination_date_irrelevant` |
| Independence from construction-price input | `art14p2_earned_price_irrelevant` |
| No recalculation of compensation | `art14p2_exact_basis` |

## 6. Article 23 temporal boundaries

| Acceptance facts | Result |
|---|---|
| Newly accepted first-instance case, 2026-06-29 | Outside temporal scope |
| Newly accepted first-instance case, 2026-06-30 | Within temporal scope |
| Newly accepted first-instance case, unknown date | `unverifiedFact` |
| Newly accepted first-instance case, 2026-06-31 | `invalidDate` |
| Unknown first-instance acceptance status, date on or after commencement | `unverifiedFact` |
| Established not to be a newly accepted first-instance case | Outside temporal scope |

Withdrawal and termination may have occurred before the
interpretation became effective. That fact does not itself
exclude a newly accepted first-instance case after commencement.

Relevant theorems:

- `art23_valid_acceptance`
- `art23_invalid_acceptance`
- `art23_missing_acceptance`
- `art23_not_first_instance`
- `outside_temporal_scope`
- `unresolved_temporal_scope`
- `within_temporal_scope`

## 7. Official case evidence and limitations

The SPC's
[typical construction contract cases](https://www.court.gov.cn/zixun/xiangqing/504211.html),
published on 29 June 2026, were checked.

Case Five concerns a dispute between a technology company
and a municipal transport project office.

The case involves discontinued construction, withdrawal of
the contractor, satisfactory quality of completed work,
and prolonged withholding of quality retention.

It supports the use of earned price corresponding to completed
work as the retention basis and withdrawal as the commencement
of the return period.

Accordingly, an official case directly relevant to JG14-S1
was identified.

The publicly disclosed facts do not provide all exact
termination, withdrawal and first-instance acceptance dates
needed for a complete date-by-date replay in this module.

The proceedings were initiated in 2022. The case is not
presented as an actual application of the interpretation
that became effective in 2026.

The historical contractual retention percentage disclosed
in the case is not treated as a generally lawful current
percentage. No percentage calculation is imported.

No directly applicable official case was verified in this
search for every fact in the following comparisons:

- Termination after withdrawal with a complete date comparison.
- Termination and withdrawal on the same calendar date.
- Invalid contract and unfinished work with an established
  earned-compensation retention basis.

These boundaries are covered by explicitly synthetic examples.

No case identifier, judgment date or adjudicated result
has been invented.

## 8. Alternative readings and neutral review questions

### 8.1 Claim requirements and commencement

The selected reading distinguishes the two sentences.

The specific claim condition governs the calculation-basis
support judgment. The commencement provision separately
identifies the applicable normative starting date.

Consequently, a commencement date may be examined even where
the specific basis claim has not been advanced.

This does not authorize a court to award payment beyond the
scope of the parties' procedural claims.

An alternative procedural reading could limit the presentation
of the commencement judgment to cases where the corresponding
retention dispute is properly before the court.

Neutral review question:

Should a higher-level procedural model represent a separate
retention return claim without changing the substantive
commencement rule in this module?

### 8.2 Earned amounts and construction quality

Article 14 does not itself supply a new construction-price
calculation algorithm.

The model retains unresolved amounts and does not add a
separate mandatory condition requiring completion and
acceptance of the entire project.

Quality, repairs and acceptance may still affect the earned
amount through Civil Code Articles 793 and 806 and other
applicable rules.

Neutral review question:

Where quality or multiple construction segments are disputed,
how should a higher-level valuation model provide the earned
amount corresponding to the retention in dispute?

### 8.3 Identification of withdrawal

Suspension of work, a termination notice, a request to hand
over the site, or possession by the employer is not
automatically equated with actual contractor withdrawal.

Phased withdrawal, partial handover, and subsequent return
to the site may require further factual findings.

Neutral review question:

For multi-stage construction or partial withdrawal, should the
relevant date correspond to the entire contract or a separately
identifiable disputed construction segment?

### 8.4 Competing legal characterizations

Both paragraphs retain their own results without overwriting
one another.

If both termination and invalidity are affirmatively supplied
for the same contract, the caller must examine whether the
inputs represent alternative claims, competing legal
characterizations, separate contracts or erroneous facts.

The model does not aggregate these results or recognize
double retention.

### 8.5 Relationship with earlier rules and warranty duties

Article 17 of Interpretation I addresses return conditions
and period arrangements.

Articles 14 and 23 of Interpretation II address the special
situations and the relationship with earlier interpretations.

This module determines the special commencement date.
It does not replace all return conditions, establish that
retention is already due, or extinguish warranty obligations.

No confirmed legislative technical defect was identified
in this implementation.

The above issues are retained for legal review and are not
presented as adjudicated defects.

## 9. Counterexamples and engineering isolation

The source contains non-vacuous synthetic comparisons:

1. Withdrawal on 5 July and termination on 6 July cannot
   be uniformly treated as commencement on 5 July under
   paragraph one.

2. Invalid contract and unfinished work with withdrawal
   on 5 July cannot use a separate 6 July termination input
   to change the commencement date under paragraph two.

3. An established basis category does not establish an amount.

4. An established amount does not establish withdrawal.

5. Unknown evidence is not negative evidence.

6. Article 23 inapplicability is not substantive rejection.

7. Invalid dates cannot become effective through numeric
   YYYYMMDD comparison alone.

The two paragraph results are grouped within `retentionModel`.

Universal cross-paragraph independence theorems depend on
that actual comprehensive model.
