---

## Construction Delay, Suspension and Compensation

### Legal sources and versions

- Civil Code of the People's Republic of China,
  Articles 798, 803 and 804, adopted on 28 May 2020
  and effective from 1 January 2021.
- Article 591: mitigation, exclusion of aggravated losses
  and reasonable mitigation expenditure.
- Articles 584 and 592 provide related background on
  compensable losses and contributory fault.
- Official statutory text:
  https://www.court.gov.cn/zixun/xiangqing/233181.html
- Supreme People's Court Interpretation on Construction
  Contract Disputes (I), Article 10,
  Fa Shi [2020] No. 25, effective 1 January 2021.
  https://www.court.gov.cn/zixun/xiangqing/282111.html
- Supreme People's Court Interpretation on Construction
  Contract Disputes (II), Articles 17, 21 and 23,
  Fa Shi [2026] No. 12, effective 30 June 2026.
  https://www.court.gov.cn/fabu/xiangqing/504221.html

Source verification date: 13 December 2026.

Lean module:
`CnLaw.Semantics.CivilCommercial.Contracts.ConstructionDelay`

Namespace: `CnLaw.Semantics.ConstructionDelay`

### 1. Statutory mapping

| Provision | Requirement or consequence | Model |
|---|---|---|
| 798 | Contractor must notify the employer before concealment | `NoticeDuty`, `NoticePerformed` |
| 798 | Employer fails to inspect in time | `Trigger798` |
| 798 | Extension of construction dates | `Extension798` |
| 798 | Compensation for stoppage, idle work and other losses | `Direct798`, `Settlement` |
| 803 | Employer's agreed supply obligation | `Facts.supplyObligation` |
| 803 | Materials, equipment, site, funds and technical data | `SupplyKind` |
| 803 | Failure to meet agreed timing or requirements | `Trigger803` |
| 803 | Extension and compensation | `Extension803`, `Direct803` |
| 804 | Mid-project suspension or slowdown attributable to employer | `Trigger804` |
| 804 | Employer's obligation to remedy or reduce losses | `OwnerMitigationDuty` |
| 804 | Established failure to perform that obligation | `OwnerMitigationFailure` |
| 804 | Stoppage, idle work, additional handling, equipment relocation and accumulation of materials or components, plus externally recognized losses and actual expenses | `Scope804`, `Direct804` |
| 591 | Non-breaching party's mitigation obligation | `ContractorMitigationDuty` |
| 591 | Exclusion of causally aggravated losses | `Expansion`, `Money.net` |
| 591 | Reasonable mitigation expenditure | `MitigationFee` |
| Interpretation I, 10 | Confirmation and timely-application alternative | `ConfirmationClear` |
| Interpretation I, 10 | Agreed time bar and its exceptions | `TimeBarClear` |

### 2. Facts, durations and monetary assessment

`Option Bool` distinguishes an established positive fact,
an established negative fact and missing evidence.

Failure to establish a positive entitlement in this model
does not establish the final judicial rejection of the claim.

Article 803 requires either temporal nonconformity or
substantive nonconformity, not necessarily both.

Articles 798 and 803 use independently established causal
construction durations. Inspection or supply delay is not
automatically identical to actual project delay.

Amounts are integer cents and durations are integer days.
`applicationBy` compares previously determined dates on
a common scale. It does not determine legal deadlines,
holiday adjustments or effective service.

The monetary assessment contains:

- `gross`: established compensable loss or actual expense.
- `excluded`: aggravated loss excluded under Article 591.
- `paid`: compensation already received for that same loss.
- `expansion`: external findings regarding applicability
  of Article 591 and causation of aggravated loss.

Outstanding compensation is:

`max(0, gross - excluded - paid)`

Invalid monetary inputs and missing mitigation findings
do not produce a determinate zero award.

Other legal limitations, foreseeability, contributory fault
and reasonableness are externally assessed when establishing
`gross`. This module does not prescribe their amounts
or allocation percentages.

For an unlisted loss or actual expense, `otherRecognized804`
records an external finding that the item falls within Article 804.
A record labeled `mitigationExpense` can qualify under Article 804
with that finding, an employer-caused mid-project suspension or
slowdown, and a causal link to the expense. The Article 591 route
still requires the applicable breach, reasonable expenditure and
causation. The adjudicator determines scope, reasonableness and
any Article 591 exclusion of aggravated losses in the individual case.

### 3. Complete theorem mapping

All theorem names below belong to
`CnLaw.Semantics.ConstructionDelay`.

| Theorem | Verified proposition |
|---|---|
| `art798_rule` | Positive combination of notice, late inspection, extension and compensation |
| `art803_rule` | Extension and compensation following breach of an enumerated supply obligation |
| `art804_rule` | Mid-project interruption, employer attribution, mitigation duty and compensation |
| `hidden_notice_duty` | Prior notification duty for concealed work |
| `no_notice_blocks_798` | Established absence of notice blocks the modeled Article 798 route |
| `unknown_notice_not_established` | Missing notice evidence does not establish notice |
| `timely_inspection_blocks_798` | Counterexample with timely inspection |
| `compliant_supply_blocks_803` | Counterexample with timely and conforming supply |
| `no_supply_obligation_blocks_803` | Counterexample without an agreed supply obligation |
| `unknown_supply_not_established` | Missing supply category |
| `not_midway_blocks_804` | Absence of mid-project interruption |
| `no_owner_cause_blocks_804` | Absence of employer attribution |
| `unknown_owner_cause_not_established` | Missing employer-attribution evidence |
| `no_causal_loss798` | Absence of causal loss under Article 798 |
| `no_causal_loss803` | Absence of causal loss under Article 803 |
| `no_causal_loss804` | Absence of causal loss under Article 804 |
| `unknown_loss_cause804` | Missing causal loss evidence under Article 804 |
| `unrecognized_other_not_804` | No automatic inclusion of unrecognized loss categories |
| `timely_without_signature` | Timely application and qualifying contractual ground without signed confirmation |
| `late_bar_exception` | Subsequent consent or reasonable defense |
| `late_bar_blocks` | Agreed time bar with no established exception |
| `application_deadline_boundary` | Day before, on and after the deadline |
| `missing_application_date` | Missing application date |
| `nonpositive_extension798` | Zero or negative duration does not establish positive extension under Article 798 |
| `nonpositive_extension803` | Zero or negative duration does not establish positive extension under Article 803 |
| `unknown_delay798` | Missing causal duration under Article 798 |
| `unknown_delay803` | Missing causal duration under Article 803 |
| `no_direct_804_extension` | No independent extension entitlement directly under Article 804 |
| `extension_independent_of_loss798` | Extension with no causal connection to a particular loss |
| `loss_independent_of_extension803` | Loss entitlement route without positive extension |
| `owner_duty_independent_of_performance` | Performance of mitigation does not negate existence of the duty |
| `owner_failure_established` | Established failure of employer mitigation |
| `contractor_duty798` | Non-breaching contractor mitigation under Article 798 |
| `contractor_duty803` | Non-breaching contractor mitigation under Article 803 |
| `contractor_duty804_with_breach` | Article 591 duty where Article 804 and breach are established |
| `mitigation_expense_recoverable798` | Reasonable causally connected mitigation expenditure |
| `mitigation_expense_scope804` | A mitigation expense enters Article 804 scope only with an affirmative external scope finding |
| `unproved_reasonable_fee` | Missing reasonableness evidence |
| `mitigation_excludes_expansion` | Exclusion limited to causally aggravated loss |
| `no_expansion_no_deduction` | No deduction without aggravated loss |
| `unknown_expansion_invalid` | Missing aggravated-loss assessment |
| `negative_gross_invalid` | Invalid negative gross loss |
| `excessive_exclusion_invalid` | Exclusion exceeding gross loss |
| `net_bounds` | Nonnegative outstanding compensation bounded by adjusted loss |
| `paid_boundary` | Prior payment reaches or exceeds adjusted loss |
| `one_cent_remaining` | Exact recovery of one outstanding cent |
| `missing_money_not_settled` | Missing assessment cannot establish a definite amount |
| `settlement_unique` | Uniqueness of assessed recovery for one loss |
| `overlap_not_additive` | Concurrent legal grounds cannot double one loss |
| `duplicate_ids_invalid` | Duplicate loss identifiers are invalid |
| `duplicate_ledger_blocked` | Duplicate loss identifiers block valid aggregation |
| `distinct_losses_add` | Two distinct established losses may be added |
| `representative_witness` | Concrete common satisfiability witness for all three statutory routes |
| `notice_single_change_witness` | Counterexample changing only notice |
| `supply_single_change_witness` | Counterexample changing only supply timing |
| `owner_single_change_witness` | Counterexample changing only employer attribution |
| `recognized_actual_expense804_witness` | A recognized actual expense of 100 cents with 30 cents paid leaves 70 cents under Article 804 even with Article 591 unestablished |
| `monetary_boundary_witness` | One-cent, equality, overpayment and invalid-input boundaries |

### 4. Concurrent grounds and non-duplication

One actual economic loss is represented by one reconciled
`Loss.id`. Direct grounds under Articles 798, 803 and 804 can
overlap. The same recognized mitigation expense can also qualify
under both Articles 804 and 591. Each loss has one `Settlement`
amount, which accounts for prior payments for that loss.

`LedgerTotal` requires unique loss identifiers and a
determinate settlement for each included item.

Distinct losses may be added. Identification of economically
identical losses, allocation of partially overlapping losses
and attribution of prior payments remain evidentiary tasks.

Concurrent construction extensions must likewise not be
added mechanically. This module verifies the individual
grounds under Articles 798 and 803 without calculating
the union of concurrent delay periods.

### 5. Interpretive limits and review points

1. Whether actual employer knowledge, separate agreements
   or other circumstances can support recovery despite
   missing prior notice remains outside the modeled
   affirmative Article 798 route.
2. Reasonable defenses and subsequent employer consent
   under Article 10 of Interpretation I are not quantified.
   Where confirmation and time-bar clauses coexist,
   their positive supporting routes are checked separately.
   Failure to establish both checks does not by itself
   establish extinction of the substantive entitlement.
3. Article 804 does not directly create a standalone
   construction-extension entitlement. Other statutory,
   contractual or interpretive grounds are not negated.
4. Employer and contractor mitigation duties are separate.
   Employer failure to mitigate does not automatically
   establish an additional amount of compensable loss.
5. Attribution to the employer under Article 804 does not
   automatically establish every contractual-breach
   requirement relevant to Article 591.
6. The open-ended loss categories in Articles 798, 803
   and 804 are not treated as exhaustive. Additional
   categories require external recognition rather than
   automatic inclusion of arbitrary expenditure.
7. Article 17 of Fa Shi [2026] No. 12 excludes relevant
   employer-caused stoppage and idle-work losses from
   construction-price priority. Article 21 concerns the
   commencement of the priority period following an agreed
   change in the payment date. Article 23 governs temporal
   applicability. This module does not compute construction
   price or priority rights.
8. Contract validity, concurrent causes, critical-path
   analysis, expert assessment, reasonable mitigation,
   legal-period calculation and evidentiary standards
   remain external adjudicative matters.

These limitations are modeling boundaries and matters
for legal review, not independently established
legislative defects.
