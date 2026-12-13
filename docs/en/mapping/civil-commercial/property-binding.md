---

## Civil Code Articles 939–940: Binding Effect and Early Termination of Preliminary Property Service Contracts

### 1. Module and legal sources

- Module: `CnLaw.Semantics.CivilCommercial.Contracts.PropertyBinding`
- Namespace: `CnLaw.Semantics.PropertyBinding`
- Law ID: `cn_03_001`
- Covered articles: 939, 940
- Legal review: pending

#### Official legal sources

1. Civil Code of the People's Republic of China.
   Adopted on 28 May 2020, effective from 1 January 2021.
   Published on the Supreme People's Court website on 1 June 2020:
   https://www.court.gov.cn/zixun/xiangqing/233181.html

   Articles 939 and 940 are the direct normative sources.
   Articles 937, 938, 490 and 502 provide related context on
   service-provider status, contract form, formation and effectiveness.
   Articles 946–950 are adjacent provisions, not coverage entries
   of this module.

2. Supreme People's Court Interpretation on Several Issues
   Concerning the Specific Application of Law in the Trial
   of Property Service Dispute Cases, Fa Shi [2009] No. 8,
   effective from 1 October 2009:
   https://www.court.gov.cn/zixun/xiangqing/67.html

   Former Article 1 addressed the binding effect of property
   service contracts on owners. It is historical context only.

3. Supreme People's Court Decision Amending Twenty-seven
   Civil Judicial Interpretations, Fa Shi [2020] No. 17,
   adopted on 23 December 2020 and effective from 1 January 2021:
   https://www.court.gov.cn/zixun/xiangqing/282621.html

   Section XIV deleted former Article 1 and several other
   provisions of the property service interpretation and
   amended its title.

   The deleted provision is not treated as an independent
   current legal basis for post-2020 cases.
   Renumbered Article 1 must not be confused with former Article 1.

The following descriptions are semantic summaries rather than
substitutes for the authoritative Chinese statutory text.

### 2. S1: Article 939 — Lawful conclusion and party qualification

#### Neutral review question

Which established facts are sufficient for a property service
contract concluded by a developer or an owners' committee
to bind owners under Article 939?

Should an owner's failure to sign personally be distinguished
from a failure to conclude the contract lawfully?

#### Normative conditions

Article 939 identifies two alternative routes:

1. A preliminary property service contract lawfully concluded
   between a developer and a property service provider.
2. A property service contract concluded by an owners' committee
   with a provider lawfully selected by the owners' assembly.

These routes are alternatives rather than cumulative requirements.

The model separately records contractual effectiveness and
the status of the affected person as an owner when evaluating
actual binding effect at the relevant time.

Personal signature by each owner is not a necessary condition
of either statutory route.

#### Executable model

`BindingFacts` records the contracting party, contract category,
lawful conclusion, lawful selection, effectiveness, owner status
and personal signature.

- `preliminaryRoute`: developer route.
- `selectedRoute`: owners' committee route.
- `route939`: disjunction of the two statutory routes.
- `binding939`: binding effect with effectiveness and owner status.

Evidence is represented using three values:

| Value | Meaning |
| --- | --- |
| `yes` | Conditions of this rule are established |
| `no` | An established fact blocks this rule |
| `unknown` | Satisfaction of this rule remains unresolved |

A negative result does not establish general contractual
invalidity or exclude other legal grounds for a claim.

#### Minimal counterexamples

Starting from a qualifying developer-route case:

| Single changed fact | Expected result |
| --- | --- |
| Baseline; owner did not sign personally | yes |
| Unlawful conclusion | no |
| Missing evidence of lawful conclusion | unknown |
| Provider qualification fails | no |
| Contract is not preliminary | no |
| Contracting party changed to other | no |
| Contracting party unidentified | unknown |

Starting from a qualifying committee-route case:

| Single changed fact | Expected result |
| --- | --- |
| Baseline; owner did not sign personally | yes |
| Lawful selection condition fails | no |
| Selection evidence missing | unknown |
| Contract not effective | no |
| Effectiveness unresolved | unknown |
| Affected person is not an owner | no |
| Owner status unresolved | unknown |
| Contracting party changed to owners | no |

The last row merely falls outside the two routes enumerated
in Article 939. It does not establish the invalidity of
contracts otherwise lawfully concluded by owners.

#### Universal theorems and counterexamples

All theorems below are in `CnLaw.Semantics.PropertyBinding`.

| Theorem | Verification target |
| --- | --- |
| `art939_binding_iff` | Both statutory routes, lawful conclusion, selection, effectiveness and owner status |
| `art939_personal_signature_irrelevant` | Independence from personal signature |
| `art939_missing_lawful_conclusion` | Missing lawful-conclusion evidence cannot establish binding effect |
| `art939_not_effective` | An ineffective contract does not establish actual binding effect |
| `s1_developer_counterexamples` | Single-variable developer-route counterexamples |
| `s1_committee_counterexamples` | Single-variable committee-route counterexamples |

#### Alternative reasonable interpretations and review questions

Article 939 primarily concerns the extension of contractual
binding effect to owners.

Whether a formed contract has already become effective may
depend on general contract rules, conditions or time clauses.

Accordingly, `route939` and `binding939` are separate functions.
Qualification under an enumerated route is not equated with
actual effectiveness at every point in time.

Legal review remains necessary for:

- Qualification of particular property service providers.
- Evidence of lawful selection and lawful conclusion.
- Binding effect under legal grounds outside Article 939.
- Formation, effectiveness and other possible legal impediments.

A negative input does not automatically invalidate the contract.

Voting headcounts, exclusive-area ratios and selection procedures
are not computed.

No legislative defect is established.

### 3. S2: Article 940 — Early termination of a preliminary contract

#### Neutral review question

Suppose an owners' committee or owners conclude a contract with
a new property service provider before expiry of the preliminary
property service contract.

Does Article 940 produce early termination if the new contract
has not yet become effective, becomes effective exactly at expiry,
or becomes effective after expiry?

#### Normative conditions

Article 940 concerns the effectiveness of the new property
service contract, not merely its signature.

The model separately verifies:

1. A preliminary property service contract lawfully concluded
   by the developer, with effectiveness before replacement.
2. An owners' committee or owners as the contracting party
   on the owners' side.
3. Qualification of the counterparty as the new property
   service provider.
4. Lawful formation and effectiveness of the new contract.
5. Effectiveness strictly before the agreed expiry time.

Formation, effectiveness and authority are externally
established legal facts.

Physical signature is not imposed as an exclusive means
of lawful contract formation.

The owners category does not confer automatic authority
on every individual owner to represent all owners.

#### Time and evidence model

`Event.at t` records an established actual legal event,
not a future scheduled event.

`Event.notOccurred` records established non-occurrence.
`Event.unknown` records unresolved evidence.

Expiry is represented by `Option Nat`.
A missing expiry time is not converted into zero.

All times use a common exact ordered scale.
Calendar labels, period computation and applicable cutoff times
must first be normalized through external factual and legal findings.

For ordinary chronological records:

    formation time ≤ effective time < agreed expiry time

is the timing condition for early termination under Article 940.

If effectiveness is recorded before formation, or effectiveness
is recorded despite established non-formation, the result remains
unknown pending review of retrospective effect, alternative
formation mechanisms or inconsistent evidence.

#### Minimal counterexamples

Assume formation at 10 and expiry at 20,
with all other qualifying conditions established.

| Single changed fact | Expected result |
| --- | --- |
| Effective at 19 | yes |
| Effective at 20 | no |
| Effective at 21 | no |
| Not yet effective | no |
| Effectiveness evidence missing | unknown |
| Effective at 9, before formation | unknown |
| Formation evidence missing | unknown |
| Established non-formation with recorded effectiveness | unknown |
| Expiry evidence missing | unknown |
| New contracting party changed to owners | yes |
| New contracting party changed to other | no |
| New contracting party unidentified | unknown |
| New provider qualification fails | no |
| New provider qualification unresolved | unknown |
| Prior lawful-conclusion condition fails | no |
| Prior lawful-conclusion evidence missing | unknown |

A negative result excludes only the early-termination route
under Article 940. It does not establish that the preliminary
contract necessarily remains effective.

#### Universal theorems and counterexamples

All theorems below are in `CnLaw.Semantics.PropertyBinding`.

| Theorem | Verification target |
| --- | --- |
| `art940_earlyTermination_iff` | Prior contract, parties and timing conditions |
| `art940_known_timing_iff` | Formation, effectiveness and strict expiry boundary |
| `art940_not_effective` | Non-effectiveness blocks the timing condition |
| `art940_missing_effect` | Missing effectiveness evidence |
| `art940_missing_expiry` | Missing expiry evidence |
| `art940_reversed_timing` | Reversed chronological records remain unresolved |
| `art940_exact_expiry` | Effectiveness exactly at expiry is not early termination |
| `art940_after_expiry` | Post-expiry effectiveness is not early termination |
| `art940_expiry_normalization_difference` | Different normalized expiry times may change the result |
| `s2_subject_counterexamples` | Party qualification and prior lawful-conclusion counterexamples |
| `s2_effect_counterexamples` | Single-variable effectiveness counterexamples |
| `s2_evidence_counterexamples` | Formation, expiry and inconsistent-evidence counterexamples |

#### Alternative reasonable interpretations and review questions

Two distinct situations must be distinguished:

- The established effective time equals the established
  actual expiry time.
- Both contracts use the same calendar label, but their actual
  effective and expiry times may differ.

For the first situation, the model uses a strict comparison
because Article 940 concerns effectiveness before expiry.

For the second situation, competing factual or contractual
interpretations may result in different normalized times:

- With actual expiry at d, effectiveness at d is not early.
- With actual expiry at d+1, effectiveness at d is early.

`art940_expiry_normalization_difference` compares these inputs.
It does not select the correct contractual interpretation.

Retrospective effectiveness, alternative formation mechanisms
and satisfaction of actual effectiveness conditions remain
subject to evidence and legal review.

No legislative defect, fee entitlement, compensation liability
or handover consequence is inferred from this timing comparison.

### 4. Adjacent modules and scope isolation

The following existing module was inspected at the fixed baseline:

`CnLaw/Semantics/CivilCommercial/Contracts/CoOwnerTerminatePropertyMgmt.lean`

It covers Articles 946 and 949.

This module adds coverage only for Articles 939 and 940.
It does not modify that module or duplicate its coverage.

Renewal and indefinite contracts under Articles 947–948,
handover under Article 949, and continuing service and fees
under Article 950 remain outside this module.

No global imports, generated mappings, generated axiom audits
or review ledgers are modified.
