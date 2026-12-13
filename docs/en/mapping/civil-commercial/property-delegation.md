---

## Property service delegation, performance and disclosure (Civil Code Articles 941–943)

- Module: `CnLaw.Semantics.CivilCommercial.Contracts.PropertyDelegation`
- Namespace: `CnLaw.Semantics.PropertyDelegation`
- Law ID: `cn_03_001`

### 1. Legal sources and versions

1. Civil Code of the People's Republic of China, Articles 941–943.
   Adopted on 2020-05-28 and effective from 2021-01-01.
   [Official text published by the Supreme People's Court](https://www.court.gov.cn/zixun/xiangqing/233181.html),
   published on 2020-06-01.

2. Supreme People's Court decision amending 27 civil judicial
   interpretations, Fa Shi [2020] No. 17.
   Adopted on 2020-12-23, promulgated on 2020-12-29,
   and effective from 2021-01-01.
   [Official amendment](https://www.court.gov.cn/zixun/xiangqing/282621.html).

3. Part XIV of the amendment concerns the judicial interpretation
   on property service disputes. Former Article 2, concerning
   the validity of total delegation contracts, and former Article 3,
   concerning property service performance and contractual liability,
   were deleted. They are not treated as independently operative
   judicial interpretation provisions after the amendment.

4. [Original 2009 judicial interpretation](https://www.court.gov.cn/zixun/xiangqing/67.html),
   consulted for historical comparison only.

This module is a semantic abstraction rather than a verbatim
reproduction or authoritative translation of the legislation.
Temporal applicability to pre-Code facts is outside its scope.

### 2. Evidence and interpretation principles

`Fact` distinguishes three evidentiary findings:

| State | Meaning |
| --- | --- |
| `yes` | An affirmative finding has been established |
| `no` | A negative finding has been established |
| `unknown` | Evidence or legal assessment remains unresolved |

Conjunction gives priority to established negative findings.
If no negative finding exists but some conditions remain unresolved,
the combined finding is unknown.

`DutyCheck` distinguishes satisfied, unsatisfied, undetermined
and not triggered.

A duty that is not triggered must not be described as performed.
Missing evidence does not establish breach.

All input fields represent externally established factual
or legal assessments. The model does not replace evidentiary
evaluation, allocation of burdens of proof or judicial discretion.

### 3. S1: Specialized and total delegation (Article 941)

#### S1.1 Responsibility for a particular delegated service

Article 941 paragraph 1 concerns a particular delegated matter.

The model separately examines:

- Whether the matter is a partial specialized service within
  the property service area.
- Whether its recipient is a professional service organization
  or another third party.
- Whether the original provider consequently retains
  responsibility to owners for that matter.

Both professional organizations and other third parties
fall within the statutory responsibility pathway.

Delegation of actual work does not by itself discharge the
original provider's corresponding responsibility to owners.

A negative `responsibilityToOwners` result concerns this paragraph
only. Other contractual or tort grounds remain possible.

**Neutral review question:**

Does the specialized nature of delegated work establish
that the original provider has ceased to be responsible to owners?

**Counterexamples and boundaries:**

| Specialized matter | Recipient | Article 941(1) finding |
| --- | --- | --- |
| Yes | Professional organization | Affirmative |
| Yes | Other third party | Affirmative |
| Yes | Not a third party | Negative |
| No | Professional organization | Negative |
| Unknown | Professional organization | Unknown |
| Yes | Unknown | Unknown |

Professional status is not the exclusive recipient category.
The third and fourth rows each change one relevant condition.
The final two rows preserve unresolved evidence.

**Other reasonable interpretations and review issues:**

The scope of specialized services, applicable qualifications
and third-party status depend on actual work, contractual
arrangements and applicable sector-specific requirements.

Retention of responsibility does not establish unconditional
legality of every outsourcing arrangement.

No joint and several liability is inferred.

Theorems: `art941_rules`, `art941_cases`.

#### S1.2 Total delegation and split total delegation

Article 941 paragraph 2 prohibits two arrangement-wide forms:

- Delegation to third parties of all services which the provider
  is obliged to provide.
- Division of all such services followed by separate delegation
  to third parties.

The comparison concerns the provider's complete service obligations,
not the number or labels of outsourcing contracts.

**Neutral review question:**

If each outsourcing contract appears to concern only a specialized
service but together the contracts cover all required services,
must the arrangement still be examined under Article 941(2)?

**Counterexamples and boundaries:**

| Overall arrangement | Prohibition finding |
| --- | --- |
| Established not to constitute total delegation | Negative |
| Total delegation | Affirmative |
| Split total delegation | Affirmative |
| Overall scope unresolved | Unknown |

A particular delegated service within a prohibited split-total
arrangement may still satisfy paragraph 1's responsibility conditions.
The arrangement-wide prohibition does not erase that responsibility.

**Other reasonable interpretations and review issues:**

Where nominal management remains with the provider but actual
work is outsourced, contractual allocation and actual performance
may require separate examination.

Where substantive management duties are retained, classification
depends on the actual scope of the provider's obligations.

No outsourcing percentage or contract-count threshold is imposed.
Contract invalidity is not directly inferred.

Theorems: `art941_rules`,
`art941_split_preserves_responsibility`, `art941_cases`.

### 4. S2a: Property maintenance and reasonable safety measures (Article 942(1))

The model separately examines eight obligation categories:

1. Repair of common property.
2. Upkeep.
3. Cleaning.
4. Greening.
5. Operation and management of common property.
6. Maintenance of basic order.
7. Reasonable measures protecting personal safety.
8. Reasonable measures protecting property safety.

Each assessment considers the agreement, property use
and applicable legal requirements.

If a particular service category requires no work for the property
concerned, appropriate treatment of that obligation must be
externally established. Missing work records alone do not prove
insufficient performance.

Safety measures are evaluated independently of actual accidents.

**Neutral review question:**

Where other property services are adequately performed,
must reasonable personal and property safety measures
still be examined independently?

**Counterexamples and boundaries:**

- All eight conditions satisfied: affirmative combined finding.
- Only repair insufficient: negative combined finding.
- Only personal safety measures insufficient: negative combined finding.
- Only property safety measures insufficient: negative safety finding.
- Only personal safety evidence unresolved: unknown safety finding.
- Only basic-order evidence unresolved: unknown combined finding.

**Other reasonable interpretations and review issues:**

Reasonable measures may vary with foreseeable risks,
contractual terms, property use, actual control and
professional standards.

An accident alone does not establish inadequate measures.
Absence of accidents alone does not establish adequate measures.

No damages, tort causation, guaranteed safety outcome
or joint and several liability are determined.

Theorems: `art942_safety`, `art942_rules`,
`art942_service_cases`.

### 5. S2b: Response to unlawful conduct (Article 942(2))

Trigger conditions:

- Conduct occurs within the property service area.
- Conduct violates relevant laws or regulations.

Public security, environmental protection and fire safety
are statutory examples, not an exhaustive enumeration.

When triggered, three duties are examined independently:

- Taking timely and reasonable measures to stop the conduct.
- Reporting to the competent administrative authority.
- Assisting the handling of the matter.

One action does not substitute for the others.
Timing, feasibility and appropriateness are externally assessed.

**Neutral review question:**

If reasonable measures to stop unlawful conduct have already
been taken, must reporting and assistance still be examined?

**Single-variable counterexamples:**

| In area | Unlawful | Stopping | Report | Assist | Overall |
| --- | --- | --- | --- | --- | --- |
| Yes | Yes | Yes | Yes | Yes | Met |
| Yes | Yes | No | Yes | Yes | Unmet |
| Yes | Yes | Yes | No | Yes | Unmet |
| Yes | Yes | Yes | Yes | No | Unmet |
| No | Yes | Yes | Yes | Yes | Not triggered |
| Yes | No | Yes | Yes | Yes | Not triggered |
| Yes | Unknown | Yes | Yes | Yes | Undetermined |
| Yes | Yes | Yes | Yes | Unknown | Undetermined |

Reporting may independently be adequate where stopping is inadequate.
Stopping may independently be adequate where reporting is inadequate.

**Other reasonable interpretations and review issues:**

Reasonable stopping measures need not guarantee actual cessation.
Competent authority, reporting time, existing administrative handling
and practical feasibility may affect the assessment.

Immediate cessation or objective impossibility of a particular
measure requires legal assessment in context, rather than an
automatic model-generated exemption.

The provision does not confer administrative coercive
or penalty powers upon property service providers.

Theorems: `art942_individual`, `art942_rules`,
`art942_response_boundary`, `art942_response_cases`.

### 6. S2c: Disclosure and reporting (Article 943)

#### Information content

Ten information conditions are distinguished:

1. Service items.
2. Responsible personnel.
3. Quality requirements.
4. Fee items.
5. Fee standards.
6. Performance.
7. Use of maintenance funds.
8. Operation of owners' common property.
9. Revenue from owners' common property.
10. Other legally applicable information.

The final condition preserves the open-ended statutory list.
The existence of further applicable information obligations
is externally assessed.

#### Three independent channels

| Channel | Assessment conditions |
| --- | --- |
| Disclosure to owners | Periodicity, reasonable method, information |
| Report to owners' assembly | Recipient obligation, periodicity, information |
| Report to owners' committee | Recipient obligation, periodicity, information |

Each channel uses evidence of information actually supplied
through that channel.

Complete disclosure to owners does not establish complete
organizational reporting. Reporting to one organization does
not establish reporting to the other.

**Neutral review question:**

If fee standards have been disclosed but common-property revenue
has not, or if the owners' assembly has received a report but
the owners' committee has not, is full Article 943 performance
established?

**Counterexamples and boundaries:**

| Single changed condition | Corresponding finding |
| --- | --- |
| All information complete | Affirmative |
| Only fee items incomplete | Negative |
| Only fee standards incomplete | Negative |
| Only common-property revenue incomplete | Negative |
| Only maintenance-fund information unresolved | Unknown |
| Other applicable information unresolved | Unknown |
| Only disclosure periodicity insufficient | Negative |
| Only disclosure method unreasonable | Negative |
| Only disclosure method unresolved | Unknown |
| Only organizational reporting periodicity insufficient | Unmet |
| Only organizational reporting periodicity unresolved | Undetermined |
| Only organizational reporting revenue information incomplete | Unmet |
| Recipient obligation unresolved | Undetermined |
| Recipient obligation established not to be triggered | Not triggered |

**Other reasonable interpretations and review issues:**

- Disclosure intervals depend on applicable requirements
  and contractual arrangements. No universal monthly,
  quarterly or annual interval is imposed.
- Online or offline disclosure methods require assessment
  of owners' practical access to information.
- Where the owners' assembly or committee has not been formed,
  substitute reporting channels, deferred performance and
  other applicable requirements may require legal review.
- Nonexistence alone is not converted into
  `recipientRequired = no`. An unresolved legal assessment
  remains `unknown`.

No right to withhold fees, fee-reduction ratio, termination right
or damages amount is directly inferred from Article 943.

Theorems: `art943_information`, `art943_rules`,
`art943_recipient_boundary`, `art943_information_cases`,
`art943_channel_cases`.

### 7. Complete theorem mapping

All names below have the prefix
`CnLaw.Semantics.PropertyDelegation.`.

| Theorem | Verified proposition represented |
| --- | --- |
| `both_yes_iff` | Affirmative conditions for three-valued conjunction |
| `checkWhen_met_iff` | Necessary and sufficient conditions for conditional satisfaction |
| `checkWhen_boundary` | Universal non-trigger and unresolved-trigger boundaries |
| `art941_rules` | Specialized responsibility and arrangement-wide prohibition |
| `art941_split_preserves_responsibility` | Split total delegation preserves the particular responsibility |
| `art941_cases` | Delegation, recipient and missing-evidence cases |
| `art942_safety` | Personal and property safety measures |
| `art942_individual` | Independent stopping, reporting and assistance duties |
| `art942_rules` | Universal rules for both paragraphs of Article 942 |
| `art942_response_boundary` | Universal outside-area and non-violation boundaries |
| `art942_service_cases` | Single-variable maintenance and safety counterexamples |
| `art942_response_cases` | Single-variable unlawful-conduct response counterexamples |
| `art943_information` | Completeness of listed and other applicable information |
| `art943_rules` | Separate owner disclosure, assembly reporting and committee reporting |
| `art943_recipient_boundary` | Unresolved and non-triggered recipient boundaries |
| `art943_information_cases` | Inadequate and unresolved information cases |
| `art943_channel_cases` | Disclosure and reporting performance counterexamples |

Coverage registration uses `art941_rules`, `art942_rules`
and `art943_rules`, one representative theorem per article.
