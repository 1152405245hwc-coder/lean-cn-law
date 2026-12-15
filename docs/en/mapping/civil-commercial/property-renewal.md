---

## Civil Code Articles 947–948: Property Service Renewal and Indefinite Continuation

### 1. Module and legal sources

- Module: `CnLaw.Semantics.CivilCommercial.Contracts.PropertyRenewal`
- Namespace: `CnLaw.Semantics.PropertyRenewal`
- Law ID: `cn_03_001`
- Articles: 947 and 948.
- Source verification date: 2026-12-13.

The Civil Code of the People's Republic of China was adopted
on 2020-05-28 and entered into force on 2021-01-01.

Official Chinese text:
https://www.court.gov.cn/zixun/xiangqing/233181.html

Related judicial interpretation:

Supreme People's Court Interpretation on Issues Concerning
the Application of Law in the Trial of Property Service Disputes,
adopted on 2009-04-20 and revised on 2020-12-23.

The relevant amendments entered into force on 2021-01-01.

Amending instrument: Fa Shi [2020] No. 17.

Supreme People's Court amendment decision:
https://www.court.gov.cn/zixun/xiangqing/282621.html

Revised text published by the Shanghai housing administration:
https://962121.fgj.sh.gov.cn/wyweb/web/UploadFiles/pdf/230317155537793.pdf

Original 2009 version, for historical comparison only:
https://www.court.gov.cn/zixun/xiangqing/67.html

Articles 1–5 of the revised interpretation do not directly supplement
the 90-day and 60-day notice requirements or determine when termination
takes effect following insufficient notice under Articles 947–948.

Article 3 concerns the return of prepaid property service fees
for periods in which services were not provided after termination
of contractual rights and obligations.

Those subsequent legal consequences are outside this module.

Deleted provisions of the original 2009 interpretation must not
be applied directly as current rules.

#### Source–reading–actual model associations (#1864)

`sourceArt947p1`, `sourceArt947p2`, `sourceArt948p1`, and `sourceArt948p2`
record the four verbatim paragraphs under `cn_03_001`, edition `2020-05-28`
(effective 2021-01-01), with article and paragraph identifiers, retaining the
previously cited quotations. The current attachments do not contain the fixed-main
source corpus; exact source and actual Norm association have not been reverified.
Each `LegalModel.reading` is a source-bound
`Interpretation.Reading`, not a finding of adoption or authority.

| Provision | Typed binding and actual judgment |
|---|---|
| 947(1) | `renewalBinding`: `renewalDuty`, `renewalCompleted` |
| 947(2) | `refusalDaysBinding`, `refusalBinding`: period, refusal duty, notice core and strict reading |
| 947(2) | `strictNoticeCandidateBinding`, `endpointNoticeCandidateBinding`: original common domain, candidates and endpoint judgment |
| 948(1) | `continuationBinding`: `indefiniteContinuation` |
| 948(2) | `terminationBinding`: `terminationRight`, `terminationNotice` |

`expiryPhaseBinding` / `expiryPhaseMapping` map the express before-expiry and
post-expiry conditions. Exact expiry and unknown chronology remain boundary
and evidence states rather than fabricated statutory list items.
`refusalPeriodBinding` / `refusalPeriodMapping` map the ninety-day default and
contractual exception to the two categories of `NoticePeriodBasis`; the words
for an alternative agreement do not decode to zero, thirty, or any other
specific number of days. The original inductive `NoticePeriod`, its constructors
`statutory`, `agreed (days : Nat)`, and `unknown`, and its deriving clauses remain
unchanged, retaining pattern matching, `cases`, and the `NoticePeriod.rec`
interface. `NoticePeriod.basis` projects the default and any applicable agreement
onto `some .statutory` and `some .agreed`, respectively; unknown evidence projects
to `none` rather than a third statutory item. The actual `refusalDays` selects the
period through this projection and retrieves agreed days from the original
constructor. Universal anonymous equalities express agreement with the original
pattern match and recursor, subject to Lean compilation.

**Representative input projections for the original constructors (#1864):**
`NoticePeriod` remains a substantive non-action model. The additional
`refusalPeriodInputBinding` / `refusalPeriodInputMapping` use pairs of a
representative original input and its `Option NoticePeriodBasis` projection:
the ninety-day term maps to `(.statutory, some .statutory)` and the contractual
exception maps to `(.agreed 30, some .agreed)`. Thirty days comes from the
original `thirtyDayNotice` / `.agreed 30` regression witness, not a statutory,
presumed, or default value. The generic decoder of this table returns
representative witness pairs only, not a case-specific notice period.
`refusalPeriodMapping` remains the statutory category decoder; neither
`refusalDays` nor the actual notice judgment consumes the representative
sample or its decoded result. `unknown` remains missing evidence and is not
included in either enumeration mapping.

The universal theorem `art947_period_input_projection` proves that every
agreed day count projects to the same category as the representative, that
the representative slice projects onto exactly the original statutory
categories, and that the bound calculation retains the actual input days.
`art947_agreed_notice_actual_days` proves that the actual notice core uses
those days for every case and every agreed day count. A kernel equality locks
the two representative pairs and canonical source terms. An added regression
checks the same category but distinct calculation results for 0/30/31 days,
notice results `yes/yes/no` at a 30-day lead, and preservation of `unknown`
for missing evidence. The original universal theorems, interface, and
interpretation divergence remain unchanged.

The supplied `CnLawNormVerify/Conformance.lean` recursively visits constructor
fields, including products, in `valueConstructorNames`. The representative
slice therefore contains the original `NoticePeriod.statutory` and
`NoticePeriod.agreed` constructor heads, addressing the previous two
missing-mapping diagnostics structurally. This static analysis is not an
actual gate run; neither the checker nor the classification of those two
substantive constructors is changed.

`refusalRecipientBinding` / `refusalRecipientMapping` map owners and the owners'
committee as recipient classes, not actions. The original combined evidence
field `ownersOrCommittee` remains available; `refusalRecipientEvidence` and
`refusalNoticeForRecipients` additionally evaluate the same notice judgment
from separate recipient evidence using three-valued disjunction.

`selectionActionBinding` / `selectionActionMapping` map renewal and appointment
of a different provider as `legal_action` values. `selectionSharedActionBinding`
relates both to the shared `appoint` concept without merging the local decision
categories. `selectionEvidence` reads their independent original fields.
`indefiniteContinuation` consumes this very enumeration, with an anonymous
universal equality retaining the original conjunctive judgment.

The two original `unverified` candidates, their common domain and theorem
statements remain unchanged. An additional anonymous regression compares an
applicable zero-day agreement before expiry (one day in advance), exactly at
expiry (zero), and after expiry (minus one), with other conditions established:
the strict reading yields `yes/no/no` and the endpoint reading `yes/yes/no`.
The original inconsistent-record counterexamples remain; validity of a
zero-day clause is still externally determined.

This is a structural adaptation with limited additional regression examples,
not an expansion into Articles 946, 949 or 950 or a change to candidate status,
generated files or the ledger. The local attachments include only this topic
and part of the architecture checker source; compilation, actual Norm edition
association and repository-wide conformance are not thereby established.

### 2. Common evidence model

`Evidence` distinguishes three states:

| Value | Meaning |
|---|---|
| `yes` | The relevant fact or condition is established |
| `no` | The relevant fact or condition is disproved |
| `unknown` | Evidence or legal determination is insufficient |

Conjunction follows three-valued logic:

- An established negative necessary condition produces `no`.
- All established positive conditions produce `yes`.
- Otherwise, unresolved evidence produces `unknown`.

A negative result concerns the particular statutory pathway.
It is not a general finding of contractual invalidity, breach,
or absence of another legal entitlement.

`Phase` distinguishes before expiry, exactly at expiry,
after expiry, and an unknown temporal relation.

Temporal relations are determined by the actual expiry point.
The same calendar date does not necessarily mean the same instant.

Notice intervals use exact signed integer day counts (`Int`).
Negative values represent reversed chronology.
Missing date evidence is represented by `none`.

Commencement of periods, service of notices, holiday adjustments,
and other applicable time-computation rules are externally determined.

The model assumes facts falling within the applicable temporal scope
of the Civil Code. It does not adjudicate retroactivity.

### 3. S1: Article 947 — Renewal decisions and refusal notices

#### 3.1 Statutory semantics

Paragraph 1 concerns renewal with the original property service
provider before expiry following a lawful collective renewal
decision by the owners before expiry.

Paragraph 2 concerns notice where the provider refuses renewal
before expiry:

- The default advance notice period is 90 days.
- Notice must be written.
- The recipient must be the owners or the owners' committee.
- An independently applicable alternative contractual notice
  period replaces the statutory default.

The two paragraphs are modeled separately.

A renewal decision is not equivalent to an executed renewal contract.
A provider's refusal does not establish that the owners made
no renewal decision.

#### 3.2 Executable rules

| Function | Subject |
|---|---|
| `renewalDuty` | Lawful collective renewal decision before expiry |
| `renewalCompleted` | Renewal duty and timely actual renewal |
| `refusalDuty` | Provider's refusal before expiry |
| `refusalDays` | Default or applicable agreed notice period |
| `refusalNoticeCore` | Written form, recipient, and minimum period |
| `refusalNotice` | Strict before-expiry interpretation |
| `refusalNoticeAlternative` | Alternative agreed-period endpoint interpretation |

`NoticePeriod.statutory` means that applicability of the statutory
default has been established, not that contractual documents are absent.

`NoticePeriod.agreed n` represents an independently established
applicable contractual period.

It does not prove that the contractual clause is necessarily valid.

`NoticePeriod.unknown` preserves unresolved contractual evidence
or uncertainty concerning applicability.

Validity of the collective decision and the identity of the original
provider are determined externally.

#### 3.3 Universal theorems

`CnLaw.Semantics.PropertyRenewal.art947_s1`

For arbitrary renewal and refusal cases, this theorem characterizes:

1. The renewal duty.
2. The renewal duty together with timely performance.
3. The refusal notice duty.
4. Satisfaction of all notice conditions under the strict reading.

Agreed-period theorem:

`CnLaw.Semantics.PropertyRenewal.art947_agreed_period`

For every applicable agreed natural-number period and every integer
advance notice interval, compliance is tested against that agreement,
without imposing a mandatory 90-day minimum.

Missing-period theorem:

`CnLaw.Semantics.PropertyRenewal.art947_unknown_period`

#### 3.4 Single-variable counterexamples

All other relevant conditions remain satisfied.

| Single changed fact | Original result | Changed result |
|---|---|---|
| Lawful renewal decision becomes disproved | Duty established | Not established |
| Decision before expiry becomes exactly at expiry | Established | Not established |
| Actual renewal with original provider becomes disproved | Timely renewal established | Not established |
| Renewal takes place exactly at expiry | Established | Not established |
| Default notice interval changes from 90 to 89 days | Satisfied | Not satisfied |
| Default notice interval changes from 90 to 91 days | Satisfied | Satisfied |
| Written notice becomes non-written | Satisfied | Not satisfied |
| Recipient becomes improper | Satisfied | Not satisfied |
| Refusal before expiry becomes exactly at expiry | Duty triggered | Paragraph premise not met |
| With 30 days' notice, default becomes applicable agreed 30 days | Not satisfied | Satisfied |
| With 30 days' notice, agreed 30 becomes agreed 31 days | Satisfied | Not satisfied |
| With 90 days' notice, default becomes applicable agreed 120 days | Satisfied | Not satisfied |

Regression witnesses use single-field record updates in
`RenewalCase` and `RefusalCase`.

Missing dates, recipient evidence, or agreed-period evidence
produce `unknown` when all remaining conditions are established.

#### 3.5 Neutral legal-review questions

S1-Q1:

Where the owners lawfully decide to renew but the original provider
has already expressed refusal, how should the renewal requirement
in paragraph 1 interact with the notice duty in paragraph 2?

Possible readings include:

- Paragraph 1 principally addresses the owners' renewal obligations.
- The renewal arrangement should be understood together with
  contractual mutual assent.
- Refusal notice obligations may interact with precontractual
  or contractual liability rules.

The model records both statutory tracks independently.

It neither imposes compulsory contracting nor assumes that
a compliant refusal notice necessarily extinguishes the
normative requirement of paragraph 1.

Associated theorem:

`CnLaw.Semantics.PropertyRenewal.art947_parallel_duties`

S1-Q2:

If a zero-day contractual notice period is legally applicable,
does written notice exactly at expiry satisfy paragraph 2?

Candidate interpretations:

- Strict reading: the agreement changes the number of advance days,
  but notice must still precede expiry.
- Endpoint reading: an applicable agreement may permit notice
  exactly at expiry.

Concrete counterexample:

The provider refuses before expiry, sends written notice
to a proper recipient, has an applicable zero-day agreed period,
and gives notice exactly at expiry.

The strict reading returns `no`.
The endpoint reading returns `yes`.

Associated divergence theorem:

`CnLaw.Semantics.PropertyRenewal.art947_endpoint_interpretation_difference`

In `CnLaw.Kernel.Interpretation`, `strictNoticeCandidate` and
`endpointNoticeCandidate` share `agreedNoticeDomain`. This comparison
covers established refusal before expiry with an applicable agreed
notice period. Both candidates ask only whether notice satisfies
Article 947 paragraph 2. `art947_endpoint_disagreement` reuses the
preceding theorem and the same `zeroDayEndpoint` facts to prove
`DisagreeOn`. Both candidates have status `unverified`.
`art947_candidates_not_current` proves that neither enters the
current rule set.

The validity of the zero-day clause is not determined.
The comparison is conditional and does not assert that
zero-day agreements are necessarily enforceable.

`noticePhase` and `noticeLeadDays` must describe the same notice and
expiry instant. Review missing or conflicting evidence first. Record an
unresolved phase as `unknown` and an unresolved lead as `none`.
Only an applicable zero-day agreement with zero actual lead allows
notice at expiry under the alternative. All other inputs follow the
strict reading (`art947_strict_outside_zero`).
`art947_inconsistent_endpoint` tests notice at expiry paired with a
90-day lead under the statutory rule, 15 days under a 15-day agreement,
or one day under a zero-day agreement. Each raw record returns `no`.
The records fail the check and the facts still require review.

S1-Q3:

Does late or formally defective refusal notice affect the refusal
itself, the time of termination, or only associated liability?

The model selects none of these legal consequences.

Failure to satisfy the notice conditions does not automatically
establish renewal of the original contract.

These are open legal-review questions, not established
legislative defects.

### 4. S2: Article 948 — Indefinite continuation and termination notice

#### 4.1 Statutory semantics

Paragraph 1 requires separate examination of the following facts:

- The original property service term has expired.
- The owners have made no lawful renewal decision.
- The owners have made no lawful replacement-provider decision.
- The original provider continues to provide property services.

When the conditions are established, the original contract
continues in force with an indefinite service term.

Paragraph 2 allows either contracting party to terminate an
indefinite property service contract, subject to written notice
to the other party at least 60 days in advance.

Paragraph 2 does not contain the same express alternative-period
exception as Article 947 paragraph 2.

This module checks the statutory 60-day textual benchmark
without determining the validity of different contractual periods.

#### 4.2 Executable rules

| Function | Subject |
|---|---|
| `indefiniteContinuation` | Formation of indefinite contractual continuation |
| `terminationRight` | Termination entitlement of a contracting party |
| `terminationNotice` | Entitlement and 60-day written-notice conditions |

`lawfulRenewalDecision` and `lawfulReplacementDecision`
independently represent the existence of the two kinds
of lawful decision.

Missing decision documents do not establish that no lawful
decision was made.

`continuedService` represents actual continued service
by the original provider.

Mere continued occupation of the property management area
does not substitute for actual service.

`indefiniteAtExercise` independently records the contractual
status when termination is exercised.

Historical formation of indefinite continuation does not imply
that the contract necessarily retains that status forever.

Subsequent contractual arrangements, termination, or other
legal facts may change that status and are externally determined.

The interval in `terminationNotice` refers to the proposed
termination point, avoiding a circular assumption that the
actual legally effective termination date is already established.

#### 4.3 Universal theorems

`CnLaw.Semantics.PropertyRenewal.art948_s2`

For arbitrary continuation and termination cases,
this theorem characterizes:

1. Formation of indefinite continuation.
2. The termination entitlement of a contracting party.
3. The entitlement together with satisfaction of the 60-day
   written-notice conditions.

Missing-evidence theorems:

- `CnLaw.Semantics.PropertyRenewal.art948_missing_renewal_decision`
- `CnLaw.Semantics.PropertyRenewal.art948_missing_replacement_decision`

They separately establish that insufficient evidence of either
decision does not become an established absence of that decision.

#### 4.4 Single-variable counterexamples

All other relevant conditions remain satisfied.

| Single changed fact | Original result | Changed result |
|---|---|---|
| After expiry becomes exactly at expiry | Continuation established | Not established |
| No lawful renewal decision becomes lawful renewal decision | Established | Not established |
| No lawful replacement decision becomes lawful replacement decision | Established | Not established |
| Continued service becomes no continued service | Established | Not established |
| Continued service becomes unknown | Established | Unknown |
| Absence of renewal decision becomes unknown | Established | Unknown |
| Absence of replacement decision becomes unknown | Established | Unknown |
| Notice interval changes from 60 to 59 days | Notice satisfied | Not satisfied |
| Notice interval changes from 60 to 61 days | Satisfied | Satisfied |
| Written notice becomes non-written | Satisfied | Not satisfied |
| Counterparty is no longer notified | Satisfied | Not satisfied |
| Actor becomes a non-contracting party | Right established | Not established |
| Indefinite status at exercise becomes disproved | Notice satisfied | Not satisfied |
| Indefinite status at exercise becomes unknown | Satisfied | Unknown |

#### 4.5 Neutral legal-review questions

S2-Q1:

Where the provider gave compliant refusal notice under Article 947,
but the owners made no lawful renewal or replacement decision
and the provider continued service after expiry, how should
Article 948 continuation be distinguished from other
continued-service arrangements?

Possible readings include:

- Apply the express factual conditions of Article 948.
- Determine contractual status in light of earlier refusal
  and subsequent conduct.
- Distinguish contractual continuation from transitional service
  after termination under other applicable legal provisions.

The model does not add earlier refusal notice as an extra
statutory exclusion under Article 948.

Associated theorem:

`CnLaw.Semantics.PropertyRenewal.art948_prior_refusal_not_automatic_bar`

This theorem establishes coexistence of two modeled pathways,
not that every actual post-refusal service arrangement
necessarily constitutes indefinite continuation.

S2-Q2:

Where a party gives only 59 days' advance notice, what is
the effect of insufficient notice on legal termination?

Possible readings include:

- Postpone termination until the notice period expires.
- Recognize an effect of the termination declaration while
  separately assessing liability for insufficient notice.
- Determine the result through agreement and other
  applicable legal provisions.

The model separately returns an established termination right
and an unsatisfied notice condition.

It does not select one of these legal consequences.

Associated theorem:

`CnLaw.Semantics.PropertyRenewal.art948_right_notice_separation`

S2-Q3:

Can the 60-day period in Article 948 be varied by agreement?

Article 947 expressly provides an alternative-period exception,
whereas Article 948 does not contain equivalent language.

Different readings may rely on contractual freedom or on
the protective purpose of property service continuity
and advance notice requirements.

The model implements only the express Article 948 benchmark.
It does not infer that alternative agreements are necessarily
invalid merely because equivalent exception language is absent.

### 5. Common boundaries and independence

| Theorem | Meaning |
|---|---|
| `notice_period_boundary` | For every integer threshold, one day below fails, equality and one day above satisfy |
| `notice_missing_date` | Missing interval evidence produces unknown |
| `art947_art948_independence` | Defective refusal notice alone does not establish indefinite continuation |
| `art948_prior_refusal_not_automatic_bar` | Earlier compliant refusal is not an express standalone exclusion in Article 948 |

Common namespace:

`CnLaw.Semantics.PropertyRenewal`

Excluded subjects:

- Article 946: dismissal by owners and compensation.
- Article 949: withdrawal, handover, and associated liability.
- Article 950: continued service before takeover and fee claims.
- Property service fee rates, damages, or liability percentages.
- Voting procedures and validity of collective owners' decisions.
- Validity of zero-day notice clauses or other contract terms.
- Actual termination dates resulting from defective notice.
