---

## Safekeeping and Disposal of Commission Property

### 1. Legal sources and versions

- Law: Civil Code of the People's Republic of China.
- Law identifier: `cn_03_001`.
- Direct coverage: Articles 953 and 954.
- Adopted: 2020-05-28.
- Effective: 2021-01-01.
- Source verification date: 2026-12-13.
- Official source:
  https://www.court.gov.cn/zixun/xiangqing/233181.html
- Official cross-check:
  https://enipc.court.gov.cn/zh-cn/news/view-371.html

Related provisions:

- Article 509: full performance and good-faith performance.
- Article 922: principal's instructions, changes to
  instructions, and emergency handling.
- Article 955: commission transaction prices and
  special price instructions.
- Article 960: application by reference of mandate
  contract provisions to matters not covered by this chapter.
- SPC Interpretation on Several Issues Concerning the
  Application of the General Provisions of the Contract
  Book of the Civil Code, Fa Shi [2023] No. 13,
  promulgated 2023-12-04 and effective 2023-12-05.
  Article 1 concerns contractual interpretation.
  Official source:
  https://www.court.gov.cn/zixun/xiangqing/419382.html

These related provisions provide interpretive context
and are not registered as independently covered articles.
The source search did not identify a dedicated judicial
interpretation prescribing numerical safekeeping standards,
fixed contact deadlines, or a disposal-reasonableness
formula specifically for Articles 953 and 954.

### 2. Module and scope

- Import path:
  `CnLaw.Semantics.CivilCommercial.Contracts.CommissionDisposal`
- Namespace: `CnLaw.Semantics.CommissionDisposal`

The model assumes an established commission contract
and identified commission property.
It does not replace determinations of contract formation,
validity, transfer of property rights, or damages.

Facts have three possible findings:

| Value | Meaning |
| --- | --- |
| `Finding.yes` | Established |
| `Finding.no` | Negated |
| `Finding.unknown` | Unresolved; evidence or review required |

Consent to the particular disposal additionally
distinguishes express consent, express refusal,
consent not obtained, and unresolved consent.

#### 2.1 Source bindings to the actual rules

The bindings use `CnLaw.Kernel.LegalModel.Attributes`: `source2020Art953`
and `source2020Art954` locate paragraph 1 of Articles 953 and 954 of
`cn_03_001`, in the 2020-05-28 edition, effective 2021-01-01. The quotations
are taken from the official source above and checked against
`corpus/civil_code_contracts.md`. `source2020Art922` and `source2020Art960`
are supporting authorities (`.relatedProvision`) only for the refusal-sensitive
reading; neither independently extends coverage nor decides the subsequent
reporting duty.

| Actual rule | `LegalModel` binding | Source |
| --- | --- | --- |
| `careDuty` | `careDutyModelBinding` | 953, literal |
| `careBreach` | `careBreachModelBinding` | 953, literal |
| `consentFinding` | `consentModelBinding` | 954, literal |
| `qualifies` | `deliveryModelBinding` | 954, literal |
| `disposal` | `disposalModelBinding` | 954, literal |
| `refusalAware` | `refusalAwareModelBinding` | 954, systematic (922, 960) |
| `qualifyingDelivery` | `qualifyingDeliveryModelBinding` | 954, literal; comparison domain only |
| `textualCandidate` | `textualCandidateModelBinding` | 954, literal; unverified candidate |
| `refusalCandidate` | `refusalCandidateModelBinding` | 954, systematic (922, 960); unverified candidate |

`Consent` represents a legal condition, not an action taxonomy.
`grantedConsentBinding` filters the four existing states by the actual
`consentFinding` predicate to obtain the affirmative value;
`grantedConsentMapping` maps the statutory phrase “经委托人同意” to
`Consent.granted`. The other three constructors are evidence states or
interpretive comparison inputs, not separately enumerated statutory categories.
They remain fully operative in the original disposal rules, including the
express-refusal disagreement witness. Defect, susceptibility to rotting,
and susceptibility to deterioration are three independently applicable factual
fields, not a mutually exclusive enumeration. `Finding`, the three-valued
logical operators and their three purely logical theorems are auxiliary;
the other legal judgments, the `DisposalFacts` record and both candidates
remain within the actual model dependency graph.

Existing theorem names, statements and proofs are unchanged. Added regressions
use the bindings' `expected` values directly to check the consent mapping,
safekeeping duty, rot-prone goods, defective goods and single-variable contact
and reasonableness boundaries, as well as unresolved express refusal and the
unverified status of both candidates. Source binding and architecture checks
are not legal adoption or a final adjudication.

### 3. Article 953: possession and proper safekeeping

`careDuty` determines whether possession during the
relevant examination period triggers the specific
safekeeping duty under Article 953.

`careBreach` separately evaluates possession and failure
to exercise proper care.

Performance of the duty does not mean that the duty
never arose. Absence of possession excludes only
this particular duty, not other legal obligations.

A finding of improper safekeeping does not itself
establish final liability for damages. Loss, causation,
the scope of liability, and defenses require separate review.

Proper care remains an externally assessed legal fact.
It is not automatically inferred from the value of the
property or the occurrence of damage.

### 4. Article 954: alternative disposal grounds

`qualifies` evaluates actual delivery and the following
conditions existing at delivery:

1. A defect;
2. Susceptibility to rotting;
3. Susceptibility to deterioration.

These conditions are alternatives, not cumulative requirements.
A defect arising only after delivery does not independently
satisfy this condition. A pre-existing defect discovered
after delivery may qualify if established by evidence.

`disposal` implements two alternative textual grounds:

- Qualifying delivery and the principal's consent
  to the particular disposal;
- Qualifying delivery, inability to contact the principal
  in time, and reasonable disposal.

Failure to obtain consent is not equivalent to inability
to contact the principal in time.
No fixed number of minutes, hours, or days is imposed.

The second ground independently requires reasonable disposal.
The first ground does not additionally incorporate the
second ground's contact and reasonableness fields as express
requirements of Article 954. Other legal limits remain applicable.

A negative result excludes only this specific Article 954
ground, not every possible contractual or statutory ground.
A positive result does not determine overall transaction
validity, acquisition of rights by third parties, or
the legality of all related conduct.

### 5. Theorem-by-theorem mapping

All names below belong to
`CnLaw.Semantics.CommissionDisposal`.

| Theorem | Article | Verification |
| --- | --- | --- |
| `andF_yes_iff` | 953, 954 auxiliary | Necessary and sufficient conditions for established conjunction |
| `orF_yes_iff` | 954 auxiliary | Necessary and sufficient conditions for established alternatives |
| `notF_yes_iff` | 953 auxiliary | Established negation corresponds to a negative finding |
| `consent_yes_iff` | 954 | Established consent corresponds to granted consent |
| `art953_iff` | 953 | Possession triggers the duty; possession and improper care establish nonperformance |
| `art954_iff` | 954 | Complete equivalence covering delivery, three alternative conditions, and two authorization grounds |
| `no_possession` | 953 | Absence of possession excludes this specific duty and its nonperformance |
| `care_performance_boundary` | 953 | Performed, unperformed, and unresolved care |
| `consent_route` | 954 | Consent ground independent of the contact-difficulty field |
| `emergency_route` | 954 | Joint examination of contact difficulty and reasonable disposal without obtained consent |
| `delivery_alternatives` | 954 | Each of the three material conditions independently qualifies |
| `delivery_boundary` | 954 | No delivery and absence of all three conditions at delivery |
| `contact_boundary` | 954 | Three-valued boundary varying only inability to contact |
| `reasonableness_boundary` | 954 | Three-valued boundary varying only disposal reasonableness |
| `consent_boundary` | 954 | Consent-only variation where timely contact is possible |
| `unknown_boundary` | 953, 954 | Unresolved material evidence and independent sufficient grounds |
| `permission_with_breach` | 953, 954 | Disposal authorization may coexist with a safekeeping breach |
| `refusal_other` | 954 | Interpretations coincide outside express refusal |
| `refusal_review` | 954 | Review of interpretive divergence involving express refusal |
| `refusal_boundary` | 954 | Non-vacuous witness distinguishing express refusal from consent not obtained |
| `refusal_disagreement` | 954 | Disagreement on affirmative permission within the same domain |
| `candidates_not_current` | 954 | Both candidates are outside the current rule set |

### 6. Counterexamples and interpretive boundaries

#### 6.1 Defects arising only after delivery

Even when timely contact is impossible and disposal
would be reasonable, the Article 954 ground is unavailable
if all three conditions were established to be absent
at delivery.

This does not exclude other possible legal grounds.

#### 6.2 Express refusal and subsequent inability to contact

The textual model, `disposal`, does not introduce express
refusal as an automatic additional bar to the second ground.

The review-sensitive model, `refusalAware`, returns an
unresolved result where an express refusal remains relevant
and disposal would otherwise be allowed by the textual model.

Possible interpretations include:

- Independent emergency authority under Article 954
  permits reasonable disposal;
- The principal's existing instructions may constrain
  disposal in light of Articles 922 and 960;
- Changed circumstances and the scope of the earlier
  instructions require further factual assessment.

The module does not finally adjudicate these alternatives
or characterize their divergence as a legislative defect.

The refusal input concerns a refusal relevant to the
particular disposal. It excludes refusals that have been
validly withdrawn or established to be inapplicable.

Legal review queue (Article 954). In `CnLaw.Kernel.Interpretation`,
`textualCandidate` and `refusalCandidate` share the `qualifyingDelivery`
comparison domain. The original functions still handle missing delivery
and unresolved evidence. The goods were defective at delivery. The
principal expressly refused earlier and later could not be contacted
in time. The proposed disposal is reasonable. On these same
`DisposalFacts`, the textual reading affirms permission (`yes`) and
the other leaves it open (`unknown`). `DisagreeOn` compares only
whether permission can be affirmed. Failure to affirm does not establish
a prohibition. Both candidates are `unverified` and do not settle the
effect of earlier instructions.

#### 6.3 Independence of safekeeping and disposal

Permission to dispose cannot retrospectively erase an
earlier failure to exercise proper care.

The module does not calculate compensation for damage,
disposal price differences, expenses, or remuneration.

There is no statutory numerical threshold or monetary
calculation in this module. Consequently, it introduces
no monetary field, floating-point operation, or invented
contact deadline.

Any future monetary extension should use integer fen
or exact rational arithmetic.
