---

## Contracts for Work: Quality Remedies and the Customer's Termination Right

### 1. Legal Sources and Version

- Law: Civil Code of the People's Republic of China.
- Law identifier: `cn_03_001`.
- Adopted on 28 May 2020; effective from 1 January 2021.
- Direct provisions: Articles 781 and 787.
- Related provisions: Articles 562–566, 577, 580–584,
  591–592 and 780–783.
- Official source:
  https://www.court.gov.cn/zixun/xiangqing/233181.html
- Repository corpus: `corpus/civil_code_contracts.md`.
- Source verification date: 2026-12-13.

Related judicial interpretation:

Interpretation of the Supreme People's Court on Several Issues
Concerning the Application of the General Provisions of the
Contract Book of the Civil Code of the People's Republic of China,
Fa Shi [2023] No. 13.

Adopted on 23 May 2023 and effective from 5 December 2023.

Official source:
https://www.court.gov.cn/zixun/xiangqing/419382.html

Articles 52–54 concern contract termination.
Articles 60 and 62–63 concern the determination of breach damages.

The latter rules are not automatically incorporated in their
entirety into compensation arising from lawful termination
under Article 787.

### 2. Normative Semantics

#### Article 787: Customer's termination right

Three distinct layers are represented:

1. The customer's termination right before completion.
2. Exercise of the right through the applicable procedure.
3. Compensation for loss caused to the contractor by termination.

The temporal boundary is actual completion of the work,
not delivery or acceptance.

Completed but undelivered work does not restore the specific
termination right under Article 787. Other statutory or
contractual termination grounds remain separately assessable.

Compensation is not a prerequisite for the termination right.
Absence of loss or causation does not negate an otherwise
established termination entitlement.

#### Article 781: Remedies for nonconforming delivered work

Where delivered work fails to meet quality requirements,
the customer may reasonably select an applicable remedy.

The model distinguishes:

- Repair;
- Redoing the work;
- Reduction of remuneration;
- Damages;
- Another independently established legally available remedy.

Reasonableness is assessed individually.
No fixed priority among remedies is inferred.

Repair, redoing and reduction of remuneration do not require
proof of a separate positive damages amount.

A positive damages result additionally requires established
causation and an independently assessed compensable amount.

Individual availability of remedies does not authorize their
automatic cumulative recovery or double compensation.

### 3. Formal Implementation

Module:
`CnLaw.Semantics.CivilCommercial.Contracts.WorkRemedies`

Namespace:
`CnLaw.Semantics.WorkRemedies`

| Definition | Meaning |
| --- | --- |
| `Finding` | Established yes, no, unknown or conflicting finding |
| `Completion` | Noncompletion, actual completion event, unknown or conflict |
| `beforeCompletion` | Strict precedence over actual completion |
| `LossFacts` | Independent causal finding and compensation quantum |
| `supportedLoss` | Established positive compensation quantum |
| `terminationRight` | Substantive Article 787 termination right |
| `terminationExercised` | Entitlement and independently established exercise step |
| `terminationCompensation` | Article 787 compensation quantum |
| `qualityBasis` | Delivery and nonconformity under Article 781 |
| `qualityChoice` | Independently assessed reasonable choice |
| `qualityRemedy` | Conditions supporting the particular remedy |

Time is represented by natural-number event ordinals,
not scheduled completion dates.

Equal ordinals represent an established equal instant,
not merely events falling on the same calendar day.
Unresolved intraday ordering must remain unresolved.

Amounts are exact integer fen. `none` represents an
undetermined amount, not zero loss.
Negative amounts cannot support positive compensation.

The amount parameter denotes an independently assessed
compensation quantum, not the amount pleaded by a party.
Partial claims are not excluded by this model.

### 4. Theorem Mapping

All theorems below belong to `CnLaw.Semantics.WorkRemedies`.

| Theorem | Provision | Verified modeled property |
| --- | --- | --- |
| `art787_before_completion` | 787 | Necessary and sufficient strict completion boundary |
| `art787_unfinished` | 787 | Established noncompletion supports the termination right |
| `art787_completed_undelivered` | 787, 780 | Completed but undelivered counterexample |
| `art787_delivery_invariant` | 787, 780 | Changing only delivery preserves the termination right |
| `art787_unresolved_completion` | 787 | Unknown or conflicting completion does not establish a positive result |
| `art787_compensation_iff` | 787 | Separate entitlement, exercise, causation and positive amount |
| `art787_no_exercise` | 787, 565 | No compensation quantum without an established exercise step |
| `art787_no_causal_loss` | 787 | A positive amount alone is insufficient without established causation |
| `art787_nonpositive_loss` | 787 | Zero and negative compensation counterexamples |
| `art787_loss_invariant` | 787 | Changing only loss evidence preserves the termination right |
| `art781_remedy_iff` | 781 | Classified test for all named and other remedies |
| `art781_no_delivery` | 781 | Counterexample without established delivery |
| `art781_no_established_defect` | 781 | Counterexample without established nonconformity |
| `art781_not_reasonable` | 781 | Statutory naming alone does not establish reasonable selection |
| `art781_named_nonDamages` | 781 | Individual availability of repair, redoing and reduction |
| `art781_damages_iff` | 781, 584 | Additional causal and monetary conditions for damages |
| `art781_no_causal_damages` | 781 | Damages counterexample without established causation |
| `art781_nonpositive_damages` | 781 | Zero and negative damages counterexamples |
| `art781_other_iff` | 781 | Independent legal availability of another remedy |
| `art787_witness` | 787 | Nonempty termination and one-fen compensation witness |
| `art787_zero_loss_witness` | 787 | Zero loss does not eliminate the termination right |
| `art781_zero_loss_witness` | 781 | Reasonable repair remains available despite zero loss |
| `art781_damage_witness` | 781 | Nonempty one-fen damages witness |

### 5. Principal Boundaries

| Scenario | Modeled result |
| --- | --- |
| Event ordinal 9; completion ordinal 10 | Article 787 termination right supported |
| Event ordinal 10; completion ordinal 10 | Specific termination basis not supported |
| Event ordinal 11; completion ordinal 10 | Specific termination basis not supported |
| Completed but undelivered work | Specific termination basis not supported |
| Unfinished work without loss | Termination entitlement unaffected |
| Positive amount without causation | No positive compensation quantum established |
| Established causation and one fen | Positive amount condition satisfied |
| Zero fen | No positive compensation quantum established |
| Negative one fen | No positive compensation quantum established |
| Undetermined amount | No specific compensation quantum certified |
| Delivered defective work, reasonable repair, no loss | Repair supported |
| Delivery not established | Article 781 special remedy not established |
| Conforming work | Article 781 special remedy not established |
| Reasonable selection not established | Particular remedy not positively established |

### 6. Interpretive Limits and Review Questions

1. Actual completion must be determined from the contract,
   nature of the work, technical requirements and evidence.
   Neither delivery nor acceptance is mechanically equivalent
   to completion.

2. Article 565 procedural requirements are assessed
   independently. An already effective termination is not
   used as a circular premise for the termination right.

3. The possible inclusion of lost profits, reasonable costs
   and mitigation deductions in Article 787 compensation
   requires separate legal assessment.
   Ordinary breach-damages formulas are not automatically
   applied in their entirety.

4. Interaction between Article 781 and the general remedies
   under Article 582, residual losses under Article 583 and
   the damages scope under Article 584 remains case-specific.

5. Reasonable repair or redoing costs, the amount of any
   remuneration reduction, contractual remedies and other
   termination grounds are not automatically determined.

6. Unknown or conflicting findings mean that a positive
   modeled conclusion has not been established.
   They do not constitute a final judicial rejection.

This module provides positive statutory modeling.
It does not assert a legislative defect.

No authoritative competing interpretation requiring parallel
encoding has yet been verified. If competing legally plausible
interpretations are subsequently established, they must be
represented through the interpretation kernel and referred
for independent review.
