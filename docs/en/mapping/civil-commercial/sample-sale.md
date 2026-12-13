---

## Sample sales: preservation, conformity and hidden defects (SampleSale)

### 1. Legal sources and versions

- Civil Code of the People's Republic of China,
  Articles 635–636, adopted on 28 May 2020,
  effective from 1 January 2021.
  Official source:
  https://www.court.gov.cn/zixun/xiangqing/233181.html
  Cross-check:
  https://cicc.court.gov.cn/html/1/218/62/83/1595.html
- Supreme People's Court Interpretation on Issues
  Concerning the Application of Law in the Trial
  of Sales Contract Disputes, Articles 24 and 29,
  revised on 23 December 2020, published on
  29 December 2020, effective from 1 January 2021.
  Official source:
  https://cicc.court.gov.cn/html/1/380/385/12840.html
  Amending decision:
  https://www.court.gov.cn/zixun/xiangqing/282621.html

Sources checked on 13 December 2026.

This module uses the versions effective from 1 January 2021.
Transitional application of law is outside its scope.

### 2. Scope

Article 635 separately regulates preservation of the sample,
optional quality descriptions, and the seller's obligation
to deliver goods conforming to the relevant quality requirements.

A description is not compulsory. Its absence is not an
independent quality breach. Where a description exists,
ordinary conformity cannot be established solely by matching
the sample or solely by matching the description.

Article 636 establishes an additional ordinary-quality
requirement where the buyer is unaware of a hidden defect
in the sample. Matching the sample does not necessarily
satisfy that requirement.

Article 29 of the SPC interpretation governs the choice
of quality reference where the sample conflicts with the
written description, a dispute arises, and agreement
cannot be reached.

Article 24 governs a particular warranty-liability defence
based on actual or constructive knowledge at contract
formation, including its significant-utility-loss exception.

Quality duties, selection of quality references and
liability defences are modeled separately. No individual
predicate constitutes a final judicial determination.

### 3. Facts and decision interfaces

| Interface | Meaning |
| --- | --- |
| `Facts.sampleSale` | Established sale by sample |
| `Facts.sealed` | Sample-preservation obligation performed |
| `Facts.delivered` | Goods actually delivered |
| `Facts.sampleMatches` | Delivered goods match the sample used as the quality reference |
| `Facts.descriptionMatch` | `none` means no description; `some b` records established conformity |
| `Facts.hiddenDefect` | Hidden defect in the sample |
| `Facts.buyerKnowsHidden` | Established actual knowledge of the hidden defect |
| `Facts.buyerShouldKnowHidden` | Established constructive knowledge of that defect |
| `Facts.usualStandard` | Delivered goods satisfy the ordinary standard for goods of the same kind |
| `sealDue` | Article 635 preservation obligation |
| `sealBreach` | Failure to preserve the sample |
| `rawQualityBreach` | Delivered-quality failure in the ordinary Article 635 assessment |
| `art636StandardDue` | Additional ordinary-standard duty under the literal Article 636 model |
| `art636QualityBreach` | Failure to satisfy that additional standard upon delivery |
| `conflictBasis` | Selection of the quality reference under SPC Article 29 |
| `art24Bar` | Applicability of the specific SPC Article 24 defence |

Boolean facts represent established findings.
Insufficient evidence must not be treated as a negative finding.
Structure defaults are construction conveniences, not rules
allocating the burden of proof.

The ordinary `rawQualityBreach` test does not override
the reference selected under Article 29. When such a conflict
exists, the controlling reference must first be determined
and performance then assessed against that reference.

`ConflictFacts.writtenConflict` concerns inconsistency between
contractual sample quality and the written description.
It is not inferred mechanically from conformity findings
about delivered goods.

### 4. Theorem mapping

Module:
`CnLaw.Semantics.CivilCommercial.Contracts.SampleSale`

Namespace:
`CnLaw.Semantics.SampleSale`

| Theorem | Legal source | Verified property intended |
| --- | --- | --- |
| `art635_requirements` | Civil Code 635 | Universal characterization of preservation, failure to preserve and ordinary quality conformity |
| `art635_no_description` | Civil Code 635 | Absence of a description is not an independent quality breach |
| `art635_description_mismatch` | Civil Code 635 | Sample conformity does not replace an applicable description requirement |
| `art635_sample_mismatch` | Civil Code 635 | Description conformity does not replace sample conformity in the ordinary test |
| `art635_sealing_independent` | Civil Code 635–636 | Changing preservation alone does not change established delivered-quality facts |
| `no_delivery_no_quality_breach` | Civil Code 635–636 | No established delivered-quality failure before delivery; other breaches remain open |
| `art636_requirements` | Civil Code 636 | Universal characterization of the additional duty and its failure upon delivery |
| `art636_should_know_independent` | Civil Code 636 | Constructive knowledge alone does not alter actual ignorance in the literal model |
| `art636_actual_knowledge` | Civil Code 636 | Actual knowledge excludes the additional duty under this article |
| `art636_no_hidden_defect` | Civil Code 636 | No activation of the special duty without a hidden defect |
| `art636_standard_met` | Civil Code 636 | Meeting the ordinary standard excludes the corresponding quality failure |
| `outside_sample_sale` | Civil Code 635–636 | Special sample-sale rules do not automatically extend to other sales |
| `art636_sample_match_not_enough` | Civil Code 636 | Witness of matching the sample while failing the ordinary standard |
| `art636_standard_boundary` | Civil Code 636 | Changing ordinary-standard compliance alone reverses the result |
| `art636_knowledge_boundary` | Civil Code 636 | Different effects of actual and merely constructive knowledge |
| `known_defect_not_general_conformity` | Civil Code 635–636 | Actual knowledge does not cure an independent sample mismatch |
| `art29_basis_cases` | SPC Sales Interpretation 29 | Distinct unchanged, changed, disputed-unascertainable and other unresolved cases |
| `art29_outside_scope` | SPC Sales Interpretation 29 | No automatic reference selection outside specified conditions |
| `art29_unsealed_unresolved` | SPC Sales Interpretation 29; Civil Code 635 | Absence of preservation leaves evidentiary resolution open |
| `art29_single_fact_boundary` | SPC Sales Interpretation 29 | Single-fact changes in preservation findings, sealing or failure to reach agreement |
| `art24_requirements` | SPC Sales Interpretation 24 | Universal characterization of knowledge and the utility-loss exception |
| `art24_utility_exception` | SPC Sales Interpretation 24 | The significant-utility-loss ignorance exception defeats this defence |
| `art636_art24_distinct_layers` | Civil Code 636; SPC Sales Interpretation 24 | Additional quality duty and the particular liability defence may coexist |
| `art24_knowledge_boundary` | SPC Sales Interpretation 24 | Separate roles of actual and constructive knowledge in this defence |

### 5. Counterexamples and boundaries

The principal witness `hiddenDefectWitness` establishes:

- A sale by sample with preservation and delivery completed.
- Delivered goods matching the sample.
- No quality description.
- A hidden sample defect unknown to the buyer.
- Failure to satisfy the ordinary standard for comparable goods.

The ordinary Article 635 conformity test therefore finds
no delivered-quality failure, while the additional
Article 636 quality requirement remains unsatisfied.

Keeping other facts fixed:

1. Meeting the ordinary standard removes the Article 636 failure.
2. Actual knowledge excludes the additional Article 636 duty.
3. Constructive knowledge alone does not change the literal duty.
4. Adding an applicable but unmatched description changes
   the ordinary Article 635 assessment.
5. Removing preservation directly changes the preservation assessment.
6. Removing delivery prevents a finding of an already-occurring
   delivered-quality failure.

Under SPC Article 29, unchanged and changed preserved samples
lead respectively to the sample and written description.

A dispute about change that cannot be resolved also leads
to the written description. Other unresolved findings are
not automatically equated with that statutory condition.

### 6. Interpretive relationship and open review

The model preserves the actual-ignorance wording of Article 636.
It does not replace it with constructive knowledge merely
because SPC Article 24 also addresses constructive knowledge.

Article 24 concerns a warranty-liability claim, knowledge
of a defect in the goods and the time of contract formation.
Article 636 concerns knowledge of the hidden sample defect.

These findings are not automatically interchangeable.
Success of the Article 24 defence does not establish that
every quality obligation has been performed.

A systematic reading requiring further legal review may
consider constructive knowledge, the significant-utility-loss
exception and other liability conditions together when
determining the legal consequences of Article 636.

The module permits such combined assessment at the liability
layer. It does not silently substitute that assessment for
the wording of the Article 636 quality duty.

There is insufficient evidence of two mutually exclusive
interpretations both confirmed by competent authority.
No established legislative defect is registered.

The ordinary standard, hidden nature of a defect, actual
and constructive knowledge, significant utility reduction,
sample deterioration and evidentiary ascertainability remain
external findings.

Cases involving an unsealed sample, a subsequent agreement
or insufficient evidence remain open to further contractual
interpretation and evidentiary assessment. No automatic
invalidity, exemption or complete liability is inferred.

Specific remedies under Article 617 and Articles 582–584,
the effect of exemption clauses under Article 618, and
inspection and notice periods under Articles 620–622
remain outside this module.

No monetary, proportional or temporal calculation is involved.
No numerical quality threshold is invented.
