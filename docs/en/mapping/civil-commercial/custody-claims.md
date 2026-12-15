---

## Third-party claims, return and notice in custody contracts

### 1. Legal sources and versions

Primary authority:

- Civil Code of the People's Republic of China, Article 896,
  paragraphs 1 and 2.
  Adopted on 2020-05-28 and effective from 2021-01-01.
  The Supreme People's Court publication is dated 2020-06-01.
  https://www.court.gov.cn/zixun/xiangqing/233181.html

Related provisions:

- Civil Code Articles 899 and 900: collection and return
  of property held in custody.
- Civil Code Article 903: the custodian's right of retention
  and the contractual exception.

Procedural legislation and judicial interpretations:

- Civil Procedure Law, Articles 103–106.
  Fifth amendment adopted on 2023-09-01,
  effective from 2024-01-01.
  https://ipc.court.gov.cn/zh-cn/news/view-6231.html
- SPC Interpretation on the Application of the Civil
  Procedure Law, Articles 154–156 and 165–168.
  Second amendment adopted on 2022-03-22,
  effective from 2022-04-10.
  https://www.court.gov.cn/zixun/xiangqing/353651.html
- SPC Provisions on Sealing, Seizing and Freezing Property
  in Civil Enforcement, Article 1.
  Amendment adopted on 2020-12-23,
  effective from 2021-01-01.
  https://www.court.gov.cn/fabu/xiangqing/282661.html

Verification date: 2026-12-13.

These procedural authorities distinguish an application,
the taking of a measure, and its legal effect.
They do not replace the contractual duties under Article 896.

The present search did not identify a specific judicial
interpretation directly altering the elements of both
paragraphs of Article 896. This is not an exhaustive
statement about all potentially relevant authorities.

### 2. Modeling scope

Lean module:

`CnLaw.Semantics.CivilCommercial.Contracts.CustodyClaims`

Namespace:

`CnLaw.Semantics.CustodyClaims`

Paragraph 1 concerns the effect of a third-party claim
on the custodian's return obligation.

Paragraph 2 concerns the custodian's obligation to notify
the depositor in a timely manner.

The two normative paths are evaluated independently.

#### 2.1 Measure states

| State | Meaning |
|---|---|
| `absent` | No relevant measure has been taken |
| `pending` | An application alone or a measure not yet legally effective |
| `ineffective` | Established absence of current applicable legal effect |
| `effective` | Lawfully taken and currently effective for the property |
| `unresolved` | Existence, legal effect or scope remains unresolved |

Preservation and enforcement are separate inputs.
Both need not be effective simultaneously.

The states concern the same property at the same
evaluation point.

Measures covering only part of the property must be
evaluated according to their actual scope and must
not be extended to unaffected property.

The validity of judicial measures is not determined
by the custodian's personal assessment.
A disputed measure must not be privately treated
as legally ineffective.

#### 2.2 Return effects

| State | Meaning |
|---|---|
| `outside` | No established third-party claim for the paragraph 1 path |
| `preserved` | The third-party claim itself does not defeat the return obligation |
| `exception` | The statutory measure exception under paragraph 1 applies |
| `review` | No established effective measure, but a measure remains unresolved |

`preserved` does not mean immediate return.

The independently established conditions for present
performance are represented by `ReturnBasis`, with
reference to Articles 899, 900, 903 and other applicable
rules.

`exception` does not extinguish the return obligation
permanently or determine the ultimate recipient.

`outside` does not authorize return under other rules
or negate independently binding judicial measures.

#### 2.3 Notice obligation

Either a relevant action brought by a third party against
the custodian or a third-party application to seize the
property triggers the notice obligation.

The seizure application need not have been granted
or executed.

The return obligation need not have been defeated.

If neither triggering event is established, paragraph 2
does not establish the notice obligation on those facts.

This does not exclude other duties arising from good
faith, other statutory provisions or contractual terms.

Boolean inputs represent established factual findings.
Uninvestigated facts must not be treated as established
negative facts.

The model does not quantify timeliness or determine
whether notice has actually been given.

It does not presume breach merely because a proceeding
or application unknown to the custodian exists.

#### 2.4 Typed source and interpretation bindings

The bindings use `cn_03_001` and edition date `2020-05-28`;
the effective date remains `2021-01-01`. The source objects
`source2020Art896p1` and `source2020Art896p2` retain the verbatim
text of the two paragraphs. The systematic reading of general
return conditions records `source2020Art899p1`, `source2020Art899p2`,
`source2020Art900p1` and `source2020Art903p1` as supporting authorities.

| Actual legal model binding | Original rule and theorem association |
|---|---|
| `returnEffectModelBinding` | `returnEffect`; `return_preserved_iff`, `return_exception_iff`, `return_review_iff`, `return_outside_iff`, `art896_rules`, `procedures_independent`, `present_return_rules` |
| `noticeRequiredModelBinding` | `noticeRequired`; `notice_iff`, `art896_rules` |
| `assessModelBinding` | `assess`; `procedures_independent`, `boundary_witnesses`, associated with both return and notice rules |
| `presentReturnModelBinding` | `presentReturn`; `present_return_rules`, `baseline_witnesses` |

The following typed enumeration mappings are computed from the
original rules. The full computational state spaces are not
presented as statutory enumerations.

| Source-bound model and mapping | Positive interpretive values |
|---|---|
| `effectiveMeasureBinding` / `effectiveMeasureMapping` | Lawfully taken preservation or enforcement under Article 896(1); with the other measure absent, each route selects `MeasureState.effective` |
| `returnEffectEnumerationBinding` / `returnEffectMapping` | Article 896(1): preservation of the return obligation (`ReturnEffect.preserved`) and the measure exception (`ReturnEffect.exception`) |
| `returnBasisEnumerationBinding` / `returnBasisMapping` | Article 900 as positive authority for the return obligation; with an established claim and no measures, selects `ReturnBasis.due` without treating Article 900 alone as conclusive of case-specific conditions |
| `presentReturnEnumerationBinding` / `presentReturnMapping` | Holding general return conditions established, compares `PresentReturn.required` and `PresentReturn.exception` |

The four state types are non-action legal representations.
Explicit constructor-level classification reasons are limited to
states not positively enumerated by the statutory text:
`MeasureState.absent`, `pending`, `ineffective`, `unresolved`;
`ReturnEffect.outside`, `review`; `ReturnBasis.notEstablished`,
`unresolved`; `PresentReturn.outside`, `notEstablished`, `review`.
These negative, evidentiary or outside-scope states remain in the
original models, theorems and counterexamples. No rule function or
theorem is excluded, and no input domain is narrowed.

Direct evaluation regressions on the bindings cover a bare third-party
claim, litigation, a pending seizure application, effective preservation,
independent enforcement and unestablished general return conditions.
Structural binding is not legal adoption; compilation and architecture
conformance are determined by actual execution records.

### 3. Complete theorem mapping

All theorem names below belong to the namespace
`CnLaw.Semantics.CustodyClaims`.

| Theorem | Provision | Verified property |
|---|---|---|
| `return_preserved_iff` | Article 896(1) | No effective or unresolved measure: the claim does not defeat return |
| `return_exception_iff` | Article 896(1) | Either effective preservation or enforcement suffices |
| `return_review_iff` | Article 896(1) | An unresolved measure is not equivalent to its absence |
| `return_outside_iff` | Article 896(1) | No established claim places the claim-specific path outside scope |
| `notice_iff` | Article 896(2) | Litigation and seizure application are alternative triggers |
| `art896_rules` | Article 896(1)–(2) | Universal characterization of both normative paths |
| `procedures_independent` | Article 896(1)–(2) | Procedural events do not change return effects when other facts are fixed |
| `present_return_rules` | Articles 896, 899, 900, 903 | No acceleration or conflation of exceptions and unresolved states |
| `boundary_witnesses` | Article 896(1)–(2) | Ordinary cases, procedural boundaries and exceptional witnesses |
| `baseline_witnesses` | Articles 896, 899, 900, 903 | Single-variable counterexamples for general return conditions |

Representative coverage theorem:

`CnLaw.Semantics.CustodyClaims.art896_rules`

The representative theorem covers both paragraphs
of Article 896.

### 4. Boundary cases and counterexamples

Other relevant facts are held fixed except where stated.

| Scenario | Return effect | Notice required |
|---|---|---|
| Third-party claim alone | preserved | No |
| Add relevant litigation against the custodian | preserved | Yes |
| Add a seizure application for the property | preserved | Yes |
| Application without an effective measure | preserved | Yes |
| Change pending preservation to effective preservation | exception | Yes |
| Pending preservation and effective enforcement | exception | Yes |
| Established ineffective preservation | preserved | Yes |
| Unresolved preservation without effective enforcement | review | Yes |
| Unresolved preservation with effective enforcement | exception | Yes |
| Effective measure without either established notice event | exception | No |
| No established substantive claim but established litigation | outside | Yes |
| No established claim but an effective measure exists | outside | No |
| Both notice events established | preserved | Yes |

The final row assumes no effective or unresolved measure.

"No" means only that Article 896(2) has not established
the notice obligation on the stated facts.

Independent counterexamples for general return conditions:

- Established present return conditions: `required`.
- Present return conditions not established: `notEstablished`.
- Present return conditions unresolved: `review`.

The paragraph 1 result remains `preserved` throughout.

### 5. Alternative readings and review questions

1. The relationship between filing, acceptance, service,
   actual knowledge and the assessment of timely notice
   requires individual legal assessment.

   Service or knowledge is not added as a statutory
   trigger, and breach is not inferred from an unknown
   procedural event.

2. A judicial ruling may become legally effective before
   physical transfer of the property.
   Its effect must be assessed by reference to service,
   legal validity and the contents of the actual measure.

3. A bare third-party claim may give rise to other notice
   duties under good faith or another legal basis.
   A negative Article 896(2) result does not exclude them.

4. An established substantive third-party entitlement,
   court-authorized delivery or another statutory defense
   requires assessment under the corresponding rules.
   The model does not adjudicate ownership, enforcement
   objections or retention rights.

5. `effective` requires a lawfully taken, currently
   applicable measure.
   The model does not empower custodians to invalidate
   judicial measures privately.

These are modeling boundaries and questions for review.
They are not assertions of competing authoritative
interpretations or proved legislative defects.

If independent legal review establishes a material
interpretive disagreement, the repository's interpretation
kernel should be used to represent the alternatives,
with an appropriate review registration.

Associated project item:
https://github.com/orgs/lean-cn-law/projects/1/views/1?pane=issue&itemId=339720409

### 6. Independent review navigation

Please review independently. The following table is
provided solely for navigation.

| Neutral review question | Official authority, provision and version | Boundary and corresponding theorem |
|---|---|---|
| How does a third-party claim affect an existing return obligation? | Civil Code Article 896(1), effective 2021-01-01 | Absence or existence of an effective measure; `return_preserved_iff` |
| Can preservation and enforcement independently establish the exception? | Civil Code Article 896(1); Civil Procedure Law 2023 amendment, Articles 103–106 | One effective measure, another unresolved; `return_exception_iff` |
| How should applications, measures and legal effect be distinguished? | Civil Procedure Law 2023 amendment, Articles 103–106; SPC Interpretation 2022 amendment, Articles 154–156 and 165–168; SPC Enforcement Provisions 2020 amendment, Article 1 | Pending, effective, ineffective and unresolved; `return_review_iff`, `boundary_witnesses` |
| What follows when a third-party claim is not established? | Civil Code Article 896(1), effective 2021-01-01 | Outside scope is not permission; `return_outside_iff` |
| What duties follow from litigation and a seizure application? | Civil Code Article 896(2), effective 2021-01-01 | Alternative and simultaneous triggers; `notice_iff` |
| Do the conditions of the two paragraphs depend on each other? | Civil Code Article 896(1)–(2), effective 2021-01-01 | Single-variable procedural changes; `procedures_independent`, `art896_rules` |
| Does preservation of the obligation imply immediate performance? | Civil Code Articles 896, 899, 900, 903, effective 2021-01-01 | Established, unestablished and unresolved return conditions; `present_return_rules`, `baseline_witnesses` |

### 7. Verification and evidence status

- Ten public theorems are included.
- An independent Python reference model passed 600
  exhaustive combinations and 14 focused tests,
  with consistent retest results.
- Reference-model tests do not replace Lean kernel
  verification.
- No monetary calculations, invented monetary thresholds
  or fixed notice periods are introduced.
- No global module registry, axiom registry or generated
  artifact is manually modified.
