---

## Civil Code Article 917: Warehouse Loss, Damage and Exemption

- Lean module: `CnLaw.Semantics.CivilCommercial.Contracts.WarehouseLoss`
- Namespace: `CnLaw.Semantics.WarehouseLoss`
- Law ID: `cn_03_001`
- Coverage: Article 917 in full
- Source verification date: 2026-12-13
- Branch: `feat/warehouse-loss`

### 1. Official sources and versions

1. Civil Code of the People's Republic of China,
   adopted on 2020-05-28 and effective from 2021-01-01,
   Article 917 and related provisions.

   - [Supreme People's Court](https://www.court.gov.cn/zixun/xiangqing/233181.html)
   - [SPC Intellectual Property Court](https://ipc.court.gov.cn/zh-cn/news/view-371.html)

2. SPC Interpretation on Several Issues Concerning
   the Application of the General Provisions of the
   Contract Book of the Civil Code,
   Fa Shi [2023] No. 13, adopted on 2023-05-23,
   effective from 2023-12-05.

   - [Official SPC text](https://www.court.gov.cn/zixun/xiangqing/419382.html)
   - Article 63: contractual losses, foreseeability,
     aggravated losses and the injured party's fault.
   - Article 69: commencement and temporal application.

The interpretation provides relevant systematic guidance
on the assessment and deduction of contractual losses.
It does not prescribe an Article 917-specific priority
between concurrent liability and exemption grounds.

The source search did not identify a dedicated judicial
interpretation establishing a uniform compensation ratio
or absolute priority between the two sentences.
This limited search does not establish the absence of
all relevant interpretations or judicial decisions.

### 2. Statutory semantics

Sentence one concerns liability for damage or loss of
warehouse goods caused by improper care during the
storage period.

Sentence two concerns exemption for deterioration or
damage caused by:

1. The inherent natural properties of the goods;
2. Packaging inconsistent with the agreement;
3. Exceeding the effective storage period.

Each sentence has its own harm and causation requirements.
Sentence two does not expressly repeat the storage-period
restriction of sentence one.

The model retains independent predicates:

- `liabilityGround`: the first-sentence ground;
- `packagingGround`: nonconforming packaging and causation;
- `expiryGround`: expiry and causation;
- `exemptionGround`: the second-sentence ground.

The mere existence of a listed circumstance does not
establish an exemption without the relevant causal link.

### 3. Facts and calculation model

`Facts.period` represents an externally determined
storage-period status:

- `inside`: within the storage period;
- `outside`: outside the storage period;
- `unresolved`: the period remains undetermined;
- `invalid`: invalid interval input.

`periodAt` takes integer time ticks after the relevant
legal and contractual deadline interpretation.
Both endpoints are already determined to be included.
It does not impose a universal closed-interval
interpretation on every storage contract.

`expiredAt` checks whether an event strictly exceeds
the last included effective-storage tick.

The effective storage period and the contractual storage
period are determined separately.

Cases of absent or unclear storage-period agreements
under Article 914 remain subject to external determination
or the `unresolved` status, rather than automatically
being classified as outside the storage period.

Harm classification:

| Kind | Sentence one | Sentence two |
|---|---|---|
| `none` | No | No |
| `deterioration` | Yes | Yes |
| `damage` | Yes | Yes |
| `loss` | Yes | No |

Treating actual deterioration as a form of physical damage
for sentence one is an expressly disclosed textual
modeling interpretation.

Classification between severe deterioration and legal
total loss requires external assessment.

`claimedLossCents` uses integer cents.
Negative amounts are invalid inputs.
Zero and positive amounts do not alter otherwise
established statutory grounds.

A zero claimed amount neither proves the absence of
physical damage nor establishes a recoverable monetary claim.

No final award or compensation percentage is calculated.

Boolean facts represent affirmative or unestablished
conditions supplied to the model.
An unestablished condition is not proof of its opposite.
The module does not allocate burdens of proof or evaluate
evidence.

### 4. Provision-to-theorem mapping

All theorems below are in
`CnLaw.Semantics.WarehouseLoss`.

| Theorem | Rule or engineering property |
|---|---|
| `period_inside_iff` | Sentence one: storage-period membership |
| `period_edges` | Included endpoints and adjacent outside ticks |
| `reversed_period_invalid` | Invalid reversed intervals |
| `expiry_edges` | Sentence two: strict expiry boundary |
| `art917_grounds` | Universal characterization of both statutory sentences |
| `no_care_causation` | Causation requirement for improper care |
| `outside_no_liability_ground` | Sentence-one storage-period restriction |
| `no_damage_no_grounds` | Both grounds require relevant harm |
| `total_loss_no_exemption_ground` | No automatic extension of sentence two to total loss |
| `packaging_without_cause` | Nonconforming packaging without causation |
| `expiry_without_cause` | Expiry without causation |
| `exemption_period_independent` | No added sentence-one period gate on sentence two |
| `ground_classification` | All four combinations of the two grounds |
| `assessment_table` | Complete classification of valid resolved inputs |
| `invalid_input` | Rejection of negative amounts or invalid periods |
| `unresolved_period_review` | Unresolved periods are not outside periods |
| `nonnegative_amount_invariant` | Nonnegative amounts do not determine the grounds |
| `ordinary_witnesses` | Reachable liability and all three exemption paths |
| `mixed_witness` | Concurrent grounds for the same harm |
| `grounds_not_mutually_exclusive` | Refutation of automatic mutual exclusivity |
| `causal_single_variable_edges` | Single-variable causation and circumstance counterexamples |
| `damage_kind_edges` | Deterioration, damage, total loss and no-harm boundaries |
| `period_amount_witnesses` | Period status and minus-one, zero and one-cent boundaries |

Representative coverage theorem: `art917_grounds`.

These theorems concern the disclosed semantic model.
They do not constitute judicial findings of improper care,
causation or actual recoverable losses.

#### Source bindings and architecture migration

Article 917 contains two sentences in one paragraph. `source2020Art917`
uses `cn_03_001`, edition `2020-05-28`, article `.ordinary 917`, and paragraph `"1"`,
using the edition key from the fixed baseline NormVerify registration and
the verbatim quotation verified against the official text and the contract-book
corpus; the separate effective date is `2021-01-01`.

| Actual rule or representation | Typed binding and boundary |
|---|---|
| `periodAt` | `periodModelBinding`: externally resolved included endpoints, not legal or contractual deadline interpretation |
| `expiredAt` | `expiryTimeModelBinding`: strict expiry, separate from the contractual storage period |
| `PeriodStatus.inside` | `storagePeriodTermBinding` / `storagePeriodTermMapping`: within the storage period |
| `liabilityKind` | `liabilityDamageBinding` / `liabilityDamageMapping`: physical damage includes deterioration and other physical damage under the existing broad reading; total loss is separate |
| `exemptionKind` | `exemptionDamageBinding` / `exemptionDamageMapping`: deterioration and damage, without automatic extension to total loss |
| `liabilityGround` | `liabilityModelBinding`: independent first-sentence ground |
| `packagingGround` | `packagingModelBinding`: nonconforming packaging and causation |
| `expiryGround` | `expiryModelBinding`: expiry and causation |
| `exemptionGround` | `exemptionModelBinding`: the three second-sentence causes and the harm condition, without excluding concurrent causes |
| `classifyGrounds` | `groundClassificationBinding`: all four combinations of the two grounds |
| `assess` | `assessmentModelBinding`: existing screening, invalid and unresolved branches |
| `Assessment` | `assessmentEffectBinding` / `assessmentEffectMapping`: substantive non-action result representation; maps only the two express compensation effects as represented in single-ground cases |

The `expected` values bind the actual original rules. Both harm enumerations
are filtered by the original harm predicates, not disconnected lists of terms.
The 23 existing theorem statements directly refer to the bound rules; their
names, propositions and proofs are unchanged, and no legal theorem is marked
auxiliary. New anonymous regressions call the bound `expected` values directly
for improper care, inherent properties, packaging, expiry and concurrent causes,
retaining the period and expiry boundary checks.

`Facts` is the actual rules' external-fact representation. `Assessment` is a
substantive non-action legal assessment result type, bound by
`groundClassificationBinding` and `assessmentModelBinding`.
The effect mapping takes actual classifier outputs in single-ground cases:
the express compensation-liability phrase maps to `liabilityOnly` and the
express no-compensation-liability phrase maps to `exemptionOnly`.
`Only` means that the other ground is unestablished in the model; it is not an
additional statutory exclusivity requirement or final judgment.
`mixedReview`, `neither`, `unresolvedPeriod` and `invalidInput` are individually
classified at constructor level as unlisted review, contrast or invalid-input
states; substantive judgments including concurrent causes remain covered by
both complete rule bindings. These states are not invented statutory enumeration
items, and `Assessment` as a whole is not auxiliary. Other auxiliary
classifications (unlisted input contrasts and five synthetic fixtures) are unchanged.
The bindings add no statutory prerequisites, compensation ratio or adoption verdict.

### 5. Concurrent causes and alternative interpretations

`mixedCase` changes only the natural-causation fact
of the ordinary liability witness.

The independent predicates for both sentences then hold.

The classification is `mixedReview`, rather than
automatic complete exemption or full compensation.

Questions for independent legal review include:

1. Whether separable harm caused by inherent properties
   or nonconforming packaging can be distinguished from
   harm caused by improper care.
2. How to assess aggravated losses where inherent
   deterioration is followed by failures to notify or
   take necessary protective measures.
3. How to assess causal contributions, mutual fault and
   recoverable losses where multiple causes produce
   indivisible harm.
4. How severe deterioration, complete loss of utility
   and legal total loss should be distinguished, and
   whether systematic interpretation could extend
   the second sentence in particular circumstances.

These possible interpretations are not presented as
authoritative interpretations or verified current-rule
candidates.

The overlap of the two grounds is a reviewable finding,
not an established legislative defect.

### 6. Boundaries with related provisions

- Article 906: disclosure and storage requirements for
  dangerous or perishable goods.
- Article 907: acceptance inspection and related liability.
- Articles 912 and 913: notification and necessary disposal.
- Articles 914–916: unclear periods, overdue collection
  and deposit of warehouse goods.
- Article 918: supplementary application of custody rules.
- Articles 584, 591 and 592: recoverable loss, mitigation
  and mutual fault.
- Article 63 of the 2023 Contract Book interpretation:
  loss assessment and deductions.

The Article 917 model does not replace these provisions.

In particular, the gratuitous-custody exception under
Article 897 is not directly imported into Article 917.

`neither`, `exemptionOnly` and outside-period status
must not automatically exclude liability under other
legal provisions.
