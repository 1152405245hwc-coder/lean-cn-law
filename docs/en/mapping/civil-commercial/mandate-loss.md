---

## Civil Code Articles 929–930: Compensation for Losses under Mandate Contracts

Module: [MandateLoss.lean](../../../../CnLaw/Semantics/CivilCommercial/Contracts/MandateLoss.lean).

### Legal sources and versions

- [Official Civil Code text published by the Supreme People's Court](https://www.court.gov.cn/zixun/xiangqing/233181.html), adopted on 28 May 2020 and effective from 1 January 2021, Articles 929 and 930.
- [Repository contract-book corpus](../../../../corpus/civil_code_contracts.md), baseline `3077102e22e5613be7a7e26abbc9c4bef571ad62`.
- [Supreme People's Court Interpretation on the General Provisions of the Contract Book of the Civil Code](https://www.court.gov.cn/zixun/xiangqing/419382.html), Fa Shi [2023] No. 13, adopted on 23 May 2023 and effective from 5 December 2023, Article 63.

The statutory provisions were checked against the official Supreme People's Court publication and the fixed repository corpus. Article 63 of the interpretation concerns foreseeability and adjustments to contractual damages. It is not mechanically imported as an additional eligibility requirement under Article 930.

### Statutory structure and model

| Provision | Claim direction | Requirements |
|---|---|---|
| Article 929(1), paid mandate | Principal against agent | Ordinary negligence, gross negligence or intention, causing the principal's loss |
| Article 929(1), gratuitous mandate | Principal against agent | Gross negligence or intention, causing the principal's loss |
| Article 929(2) | Principal against agent | Exceeding authority and thereby causing the principal's loss |
| Article 930 | Agent against principal | Loss suffered while handling mandated affairs, caused by an event not attributable to the agent |

`PrincipalLoss` and `AgentLoss` represent separate directions of loss.

`faultBasis` and `excessBasis` independently implement the two liability bases under Article 929.

The excess-of-authority route does not inherit the fault threshold of paragraph 1.

`principalEligible` accepts either complete liability basis for a positive loss. Overlapping bases do not duplicate the same loss item.

`agentEligible` does not require fault on the principal's part or a paid mandate.

`evaluate` returns the two claim amounts separately, without automatic set-off.

### Theorem-by-theorem mapping

All theorems are in namespace `CnLaw.Semantics.MandateLoss`.

| Provision or verification purpose | Theorem | Exact conclusion |
|---|---|---|
| Article 929(1) | `fault_qualifies_iff` | Ordinary negligence qualifies only for paid mandates; gross negligence and intention qualify for both kinds |
| Paid mandate | `paid_fault_iff` | The fault threshold is satisfied exactly when the agent is not faultless |
| Gratuitous mandate | `gratuitous_fault_iff` | The threshold is satisfied exactly by gross negligence or intention |
| Article 929(1) | `fault_basis_iff` | The paragraph 1 basis requires both qualifying fault and causal connection to the loss |
| Causation | `fault_without_causation` | Absence of fault-related causation defeats the paragraph 1 basis |
| Article 929(2) | `excess_basis_iff` | The paragraph 2 basis requires both excess of authority and its causal connection to the loss |
| Independent bases | `excess_independent_of_fault_threshold` | Changing mandate kind, fault degree and fault-related causation leaves the excess basis unchanged |
| Independent bases | `fault_independent_of_excess` | Changing excess-of-authority facts and their causation leaves the fault basis unchanged |
| Excess causation | `excess_without_causation` | Excess without causal connection does not establish paragraph 2 liability |
| Authority boundary | `no_excess_no_excess_basis` | Absence of excess defeats the paragraph 2 basis |
| Complete Article 929 rule | `article929_iff` | Eligibility holds exactly when a positive loss and at least one complete causal liability basis are established |
| Eligible amount | `principal_amount_when_eligible` | An eligible claim returns the corresponding loss amount |
| Ineligible amount | `principal_amount_when_ineligible` | An ineligible claim returns zero |
| Independent excess route | `causal_excess_sufficient` | Positive loss, excess of authority and excess-related causation suffice to confirm the amount |
| Independent fault route | `causal_qualifying_fault_sufficient` | Positive loss, qualifying fault and fault-related causation suffice to confirm the amount |
| Overlapping bases | `overlapping_bases_no_double_count` | When both bases support the same positive loss, its amount is counted once |
| Missing causation | `principal_no_causation_no_claim` | Refutation of both causal connections yields zero |
| Amount boundary | `principal_nonpositive_loss` | Zero and negative input losses yield zero |
| Amount bounds | `principal_amount_bounds` | The output is nonnegative and does not exceed a nonnegative input loss |
| Complete Article 930 rule | `article930_iff` | Eligibility is equivalent to positive loss, handling mandated affairs, non-attributability to the agent and causal connection to that event |
| Eligible amount | `agent_amount_when_eligible` | An eligible Article 930 claim returns the corresponding loss amount |
| Ineligible amount | `agent_amount_when_ineligible` | An ineligible Article 930 claim returns zero |
| Non-attributable event | `nonattributable_event_sufficient` | The four Article 930 requirements suffice without adding fault of the principal |
| Handling boundary | `agent_outside_handling_no_claim` | Loss outside the handling of mandated affairs yields zero under Article 930 |
| Attribution boundary | `attributable_to_agent_no_claim` | An event attributable to the agent yields zero under this route |
| Causation boundary | `agent_no_causation_no_claim` | Absence of causal connection between the event and loss yields zero |
| Amount boundary | `agent_nonpositive_loss` | Zero and negative input losses yield zero |
| Amount bounds | `agent_amount_bounds` | The output is nonnegative and does not exceed a nonnegative input loss |
| Independent directions | `principal_independent_of_agent_loss` | Arbitrary changes to the agent's loss facts leave the principal's claim amount unchanged |
| Independent directions | `agent_independent_of_principal_loss` | Arbitrary changes to the principal's loss facts leave the agent's claim amount unchanged |
| Coexisting claims | `simultaneous_claims_not_offset` | When both claims qualify, both amounts are retained separately |
| Ordinary negligence switch | `ordinary_negligence_paid_switch` | For every positive loss without excess, changing only paid versus gratuitous status switches ordinary-negligence recovery between the loss amount and zero |
| Serious fault witnesses | `serious_fault_both_contract_kinds` | For either mandate kind and every positive loss, causative gross negligence and intention establish the amount |
| Independent excess witness | `excess_without_fault_witness` | For either mandate kind and every positive loss, causative excess establishes recovery without paragraph 1 fault |
| Excess counterexample | `excess_noncausal_counterexample` | For either mandate kind and arbitrary input amount, removing excess-related causation from the witness yields zero |
| Article 930 single-factor boundaries | `reverse_claim_single_factor_boundaries` | For every positive loss, changing non-attributability, causation or handling alone defeats the initially eligible claim |
| Nonempty simultaneous claims | `simultaneous_positive_claims_witness` | Every pair of positive loss amounts has a witness satisfying the two directions separately |
| Article 929 cent boundaries | `principal_cent_boundaries` | For either mandate kind, inputs of minus one, zero and one cent yield zero, zero and one cent |
| Article 930 cent boundaries | `agent_cent_boundaries` | Inputs of minus one, zero and one cent yield zero, zero and one cent |

### Boundary examples

All amounts are exact integer cents, and all relevant facts are assumed to have been legally established.

| Scenario | Article 929 output | Article 930 output |
|---|---:|---:|
| Paid mandate, ordinary negligence causing a loss of 100 cents, no excess | 100 | — |
| Gratuitous mandate, otherwise identical facts | 0 | — |
| Gratuitous mandate, gross negligence causing a loss of 100 cents | 100 | — |
| Gratuitous mandate, no paragraph 1 fault, excess causing a loss of 100 cents | 100 | — |
| Excess without causation and without a causative fault basis | 0 | — |
| Both Article 929 bases support the same 100-cent loss | 100 | — |
| Non-attributable event causing an agent's loss of 100 cents while handling mandated affairs | — | 100 |
| Otherwise identical facts, but the event is attributable to the agent | — | 0 |
| Otherwise identical facts, but causation is refuted | — | 0 |
| Separate losses satisfying both claim directions | 100 | 200 |

The final row does not automatically produce a net amount.

### Interpretive limits and legal review

1. The model operates on established mandate relationships and determined facts. Boolean `false` means a refuted fact, not absent evidence. Unresolved or conflicting evidence requires separate assessment before evaluation.
2. Remuneration status, degree of fault, scope of authority, legal causation and attribution are externally established legal facts rather than automatically inferred numerical thresholds.
3. Article 929(2) is modeled as an independent causal excess-of-authority route. The gross-negligence threshold applicable to gratuitous mandates under paragraph 1 is not imported into paragraph 2.
4. Non-attributability under Article 930 is assessed independently. It is neither equated with absence of Article 929 fault nor treated as proof of the principal's fault.
5. The monetary outputs represent individual loss amounts confirmed through the modeled statutory routes, not final judicial awards. Identification, aggregation and apportionment of multiple loss items remain outside the model.
6. General damages rules, including Civil Code Articles 584, 591 and 592 and Article 63 of the general-contract interpretation, require separate assessment of recoverable scope, foreseeability, mitigation and contributory fault.
7. Article 928 remuneration, Article 931 additional mandates, Article 933 termination losses, third-party liability, set-off and limitation periods are outside scope.
8. Different fault thresholds for paid and gratuitous mandates are expressly established by statute. Their mathematical discontinuity does not itself establish a legislative defect.

This module verifies statutory rules. It does not purport to decide individual cases or establish a legislative defect solely through formal proof.
