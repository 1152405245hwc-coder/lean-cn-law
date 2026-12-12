---

## Succession Notice, Estate Custody and Protection of Unreachable Heirs

### Legal sources and versions

- Civil Code of the People's Republic of China, Articles 1150
  and 1151, effective January 1, 2021.
  [Official text](https://www.court.gov.cn/zixun/xiangqing/233181.html)
- Supreme People's Court Interpretation (I) on the Application
  of the Succession Book of the Civil Code, Articles 30 and 43,
  Judicial Interpretation No. 23 of 2020, effective January 1, 2021.
  [Official text](https://www.court.gov.cn/zixun/xiangqing/282091.html)

Corpus:
`corpus/civil_code_succession.md` and
`corpus/civil_code_succession_interp1.md`.

Module:
`CnLaw/Semantics/CivilCommercial/Succession/EstateNoticeCustody.lean`.

Namespace: `CnLaw.Semantics.EstateNoticeCustody`.

### Factual premises and modeling conventions

Externally assessed facts have four states: affirmative, negative,
pending and conflicting. Conflicting evidence takes precedence.
Pending evidence does not prevent a conclusion when other established
facts suffice to determine it. An incomplete or unverified roster
does not establish the absence of unlisted candidates.

Article 1150, first sentence, establishes a timely-notice duty
when succession has commenced, an heir knows of the decedent's death,
and the recipient qualifies. Recipient status is assessed relative
to the notifying heir and includes other heirs and testamentary
executors. No specific deadline, notification method or liability
for nonperformance is determined. Self-notification involving
overlapping roles is not separately adjudicated.

Two readings of substitute notification under the second sentence
are retained:

- Collective: no informed heir is capable of giving notice.
- Individual: no heir knows of the death, or at least one informed
  heir is unable to give notice.

The readings diverge in mixed-capacity cases. This is an interpretive
boundary requiring legal review, not an established legislative
defect. Notification capacity concerns the same notification scope;
partially reachable recipients may be assessed in separate scopes.

Eligible substitute actors are the decedent's former work unit,
the residents' committee or the villagers' committee at the
decedent's domicile. No priority or simultaneous independent
notification obligation is inferred among these alternatives.

Article 1151 imposes proper custody on anyone holding estate
property, independently of heir or estate-administrator status.
Its prohibition of misappropriation and seizure applies to every
organization and individual.

Interpretation Article 30 is evaluated separately for each heir.
When a court hears a succession case, partitions the estate,
knows of an heir and cannot notify that heir, it must both reserve
the estate property due to that heir and determine its custodian,
whether an individual or an organization.

Interpretation Article 43 requires heir status and intentional
concealment, misappropriation or seizure of estate property.
Occurrence and intent are assessed separately for each act.
Intent cannot be transferred between different acts. An affirmative
result establishes discretionary authority to reduce the inheritance,
not a mandatory or automatic reduction.

### Theorem mapping

| Lean theorem | Legal basis and proven content |
| --- | --- |
| `notice_target_iff` | Article 1150, first sentence: recipient qualification is affirmative iff neither recipient-status fact is conflicting and at least one is affirmative. |
| `primary_notice_iff` | Article 1150, first sentence: the timely-notice duty is affirmative iff commencement of succession, heir status, knowledge of death and recipient qualification are affirmative. |
| `fallback_collective_iff` | Article 1150, second sentence, collective reading: substitute notification is affirmative iff succession has commenced, the knowledge aggregate is nonconflicting and the existence of an informed, capable heir is negative. |
| `fallback_individual_iff` | Article 1150, second sentence, individual reading: substitute notification is affirmative iff succession has commenced, the knowledge and informed-but-unable aggregates are nonconflicting, and either absence of informed heirs or existence of an informed but unable heir is established. |
| `substitute_route_iff` | Article 1150, second sentence: the substitute route is affirmative iff substitute notification is triggered, all three actor-qualification facts are nonconflicting and at least one is affirmative. |
| `mixed_notice_readings` | With one informed and capable heir and another informed but unable heir, notice duties toward another heir and an executor are respectively established; the collective reading rejects substitute notification while the individual reading triggers it. |
| `notice_boundaries` | Both readings address absence of informed heirs, inability to notify, missing capacity evidence and incomplete roster evidence; further cases cover a complete empty roster, noncommencement and conflicting death-related facts. |
| `substitute_boundaries` | Each statutory actor qualifies independently; ineligibility, pending qualification, conflicting qualification and an untriggered substitute condition are distinguished. |
| `custody_duty_iff` | Article 1151, first clause: the proper-custody duty is affirmative iff holding estate property is affirmative. |
| `custody_breach_iff` | Article 1151, first clause: breach is affirmative iff holding estate property and failure to keep it properly are established. |
| `prohibition_violation_iff` | Article 1151, latter clause: violation of the general prohibition is affirmative iff occurrence of misappropriation and seizure is nonconflicting and at least one is affirmative. |
| `court_protection_iff` | Interpretation Article 30: hearing a succession case, partitioning the estate, court knowledge of the heir and inability to notify that heir are jointly necessary and sufficient for each affirmative duty: reservation and determination of a custodian. |
| `court_per_heir_boundaries` | Four heirs in one case have independently evaluated protection results for inability, ability, pending capacity and conflicting capacity; hearing and partition boundaries are also tested. |
| `intentional_act_iff` | Interpretation Article 43: an intentional act is affirmative iff occurrence and intent concerning that same act are affirmative. |
| `reduction_discretion_iff` | Interpretation Article 43: discretionary reduction is affirmative iff heir status is affirmative, all three intentional-act assessments are nonconflicting, and at least one act has affirmative occurrence and intent. |
| `custody_boundaries` | Pending or conflicting possession evidence, pending proper-custody evidence, established improper custody and absence of possession are distinguished. |
| `prohibition_discretion_counterexamples` | Misappropriation by a non-heir triggers only the general prohibition; intentional concealment alone qualifies for discretion without necessarily violating the latter clause of Article 1151. Pending and conflicting intent remain distinct. Intent concerning another act cannot establish intentional misappropriation. Intentional seizure triggers both pathways. |

Internal logical lemmas:

- `both_yes`, `either_yes`, `negate_yes`, `any3_yes`:
  affirmative conditions for four-valued conjunction, disjunction,
  negation and three-way disjunction.
- `phase_yes`, `afterDeath_yes`:
  affirmative conditions concerning commencement and knowledge
  of death.
- `individual_ground_yes`:
  affirmative conditions for the substitute-notification ground
  under the individual reading.

### Exclusions

Estate-administrator appointment, statutory functions, liability
and remuneration under Articles 1145–1149 are excluded.

The model does not calculate inheritance shares, reserved amounts
or reductions; select a specific custodian; automatically reduce
inheritance; or establish disqualification from succession.

Capacity to notify is distinct from completed notification.
Fault, compensation, procedural service and individual judicial
discretion are outside the model. Intent concerning an act
does not independently establish its occurrence.

### Interpretation Kernel and Pending Legal Review

The module integrates `CnLaw.Kernel.Interpretation` through
`CnLaw.Interpretation.Candidate` and `DisagreeOn`.

Both the collective and individual readings are unverified
literal-interpretation candidates. Each has status `.unverified`,
method `.literal`, and authority-basis kind `.counterfactualOrDraft`.
They are comparative hypotheses only, not established legislative
or judicial interpretations, guiding cases, or accepted practice.

Their common domain is commencement of succession, without
additional restrictions on roster completeness, the number of
informed heirs, notification capacity, or evidentiary consistency.

Both candidates directly reuse `fallbackNotice`, preserving its
four-valued computation. The `holds` predicate expresses only
an affirmative trigger (`.yes`); pending or conflicting evidence
is not treated as an established negative result.

| Additional Lean theorem | Proven content |
| --- | --- |
| `fallback_same_domain` | For every input, the two candidates have identical applicability. |
| `fallback_mixed_opposite` | With two informed heirs, one capable of notification and the other unable to notify, the collective reading yields an established negative result and the individual reading an established affirmative result. |
| `fallback_candidates_disagree` | The kernel's `DisagreeOn` establishes a concrete witness of opposite conclusions within the candidates' common applicability domain. |
| `fallback_candidates_not_current` | Neither unverified candidate belongs to the current acceptable rule set. |

#### Questions Pending Legal Review

Under Article 1150, second sentence, where multiple heirs know
of the death but differ in their ability to notify, is substitute
notification triggered only when no informed heir can notify,
or whenever any informed heir is unable to notify?

Further review should determine whether substitute notification
relates to particular unreachable recipients and how it coexists
with the timely-notice duties of other informed heirs.

The theorems establish semantic disagreement between candidate
models only. They do not establish a conflict in current law,
a legislative defect, or a robust conclusion across accepted
interpretations.

Related [project task](https://github.com/orgs/lean-cn-law/projects/1/views/1?pane=issue&itemId=339486606).
