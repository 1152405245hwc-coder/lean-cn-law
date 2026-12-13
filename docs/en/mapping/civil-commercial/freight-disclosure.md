---

## Freight Disclosure and Accompanying Documents
## (Civil Code Articles 825 and 826)

### Legal Sources and Versions

- Civil Code of the People's Republic of China,
  Article 825, paragraphs 1 and 2, and Article 826.
  Adopted on 28 May 2020 and effective from
  1 January 2021.
  [Official Supreme People's Court text](https://www.court.gov.cn/zixun/xiangqing/233181.html).
  [Cross-checked Intellectual Property Court text](https://ipc.court.gov.cn/zh-cn/news/view-371.html).
- Civil Code Articles 577, 584, 591 and 592:
  general contractual remedies, compensable loss,
  mitigation and contributory fault.
- Interpretation of the Supreme People's Court on
  Several Issues Concerning the Application of the
  General Provisions of the Contract Book of the Civil Code,
  Articles 63 and 69.
  Fa Shi [2023] No. 13, promulgated on 4 December 2023
  and effective from 5 December 2023.
  [Official text](https://www.court.gov.cn/zixun/xiangqing/419382.html).

Source verification date: 13 December 2026.

Article 63 of the interpretation provides related rules
on the scope, foreseeability and deductions of damages.
It does not introduce additional disclosure elements
into Article 825. Article 69 governs the interpretation's
temporal applicability.

### Module

- File:
  `CnLaw/Semantics/CivilCommercial/Contracts/FreightDisclosure.lean`
- Import:
  `CnLaw.Semantics.CivilCommercial.Contracts.FreightDisclosure`
- Namespace:
  `CnLaw.Semantics.FreightDisclosure`
- Monetary unit: integer fen (`Int`).

### Article 825, Paragraph 1: Accurate Disclosure

When arranging freight transportation, the consignor
must accurately communicate necessary particulars
to the carrier.

`Disclosure` separately records:

1. Consignee identification by personal name,
   entity name or the applicable order-based designation;
2. Name of the goods;
3. Nature of the goods;
4. Weight;
5. Quantity;
6. Place of receipt;
7. Other necessary particulars.

The statutory consignee identification methods
are alternatives within the same field.
All alternatives need not be supplied simultaneously.

Other necessary particulars form an open-ended list.
The six basic fields cannot disappear when this
additional list is empty.

`Status` distinguishes accurate disclosure, false
declaration, omission of important information,
and other omissions.

An other omission concerns a necessary particular
that has been assessed as not meeting the importance
condition in paragraph 2.

Necessity and importance are externally assessed.
Breach of the disclosure duty and triggering of
compensation liability are separate outputs.

### Article 825, Paragraph 2: Carrier Loss

`compensationTrigger` requires:

- An established positive loss of the carrier;
- At least one false declaration or omission of
  important information;
- Causal linkage between that same defect and
  the identified carrier loss.

False declaration and important omission are
alternative rather than cumulative paths.

The express importance condition for omissions is
not mechanically extended to false declarations.

Each disclosure item records its own causal connection
to the identified loss. The model prohibits combining
a false declaration with a causal connection belonging
only to an unrelated item.

A positive monetary amount represents the existence
of loss. Zero fen does not trigger this compensation
path. Negative monetary input is invalid.

Multiple qualifying defects associated with the same
loss produce a single Boolean liability trigger.
The model neither adds duplicate losses nor calculates
the final damages award.

### Article 826: Accompanying Documents

The requirement to complete approval, inspection,
or another legally required procedure makes the
document submission duty applicable.

`Formalities` records separately:

- Whether approval is required;
- Whether inspection is required;
- Whether other procedures are required;
- Whether all required procedures are completed;
- Whether all corresponding documents have been
  submitted to the carrier.

Where multiple procedures are required, completion
and submission must cover all required procedures
and corresponding documents. Partial performance
must not be recorded as complete performance.

`DocumentOutcome` distinguishes:

- `notRequired`: no relevant procedure is required;
- `satisfied`: required procedures are completed
  and corresponding documents are submitted;
- `breach`: required procedures or corresponding
  document submission remain incomplete.

Incomplete procedures and completed procedures
without document submission both fail to satisfy
the duty.

Neither applicability nor performance of the duty
depends on the carrier having already suffered loss.

### Theorem Mapping

All theorem names below belong to
`CnLaw.Semantics.FreightDisclosure`.

| Theorem | Legal basis | Verified proposition |
| --- | --- | --- |
| `declaration_items_nonempty` | Art. 825(1) | The six basic disclosure fields remain present even when the open-ended list is empty. |
| `art825_rule_iff` | Art. 825(1)-(2) | Universal equivalences for accurate disclosure and liability triggering; the causal witness must be the same defective disclosure item. |
| `item_cause_boundaries` | Art. 825(2) | False declaration and important omission each require causation; accurate particulars and other omissions do not independently trigger this path. |
| `accurate_excludes_compensation` | Art. 825(1)-(2) | Fully accurate disclosure excludes the disclosure-defect compensation path under paragraph 2. |
| `loss_boundary` | Art. 825(2) | Strict zero-versus-positive loss boundary and monetary validity. |
| `negative_loss_invalid` | Art. 825(2); input validation | Negative loss is invalid input, not a substantive finding of no loss. |
| `art826_rule_iff` | Art. 826 | Universal equivalences for non-applicability, satisfaction and breach. |
| `independent` | Arts. 825-826 | Disclosure and loss liability are evaluated separately from the document duty. |
| `example_positive_paths` | Art. 825 | Accurate disclosure, causal false declaration, causal important omission and causal false declaration of another necessary particular. |
| `example_declaration_edges` | Art. 825 | Absence of causation, other omission, cross-item causal mismatch and multiple defects affecting the same loss. |
| `example_loss_edges` | Art. 825(2) | Boundary witnesses at minus one, zero and plus one fen. |
| `example_document_edges` | Arts. 825-826 | Four cross-article quadrants and distinct procedural and submission states. |
| `example_requirement_edges` | Art. 826 | Inspection alone, other procedures, changes in necessity, and incomplete submission involving multiple procedures. |

### Counterexamples and Interpretive Boundaries

1. A false declaration that does not cause the
   identified carrier loss does not trigger paragraph 2.
   It does not erase the breach of paragraph 1.
2. Holding an important omission and all other facts
   constant while changing causation can change the
   compensation trigger.
3. An other omission, even if causally linked to loss,
   does not independently trigger Article 825(2).
   Other possible grounds of liability require review.
4. A false declaration cannot borrow the causal
   connection of another accurate disclosure item.
5. Accurate disclosure and absence of carrier loss
   do not cure failure to submit required documents.
6. Complete document submission does not extinguish
   an independently established Article 825 liability.
7. Absence of required procedures is distinct from
   performance of a document submission duty.
8. Article 826 does not itself specify every contractual
   remedy. Breach may give rise to liability under
   Articles 577 and 584 or applicable special rules.
9. The same real-world conduct may constitute both
   omission of important information and breach of
   the document duty. Independence concerns legal
   evaluation, not mutual exclusivity of facts.
10. Whether an inaccurate declaration is substantively
    relevant must be reviewed in light of its subject,
    causation and the applicable legal basis. No
    unsupported independent materiality threshold
    is imposed.

### Scope and Adjudicative Discretion

The module takes established freight facts as inputs.
It does not automatically determine:

- The scope of necessary or important particulars;
- Legal causation between conduct and carrier loss;
- The specific approval or inspection requirements;
- Validity of electronic, substitute or alternative
  document submission methods;
- Foreseeability, mitigation, contributory fault,
  offsetting benefits or the final damages award.

Unresolved facts must not be treated as negative facts.
They require review before entering this model.

Negative amounts are handled as invalid data.
Zero fen denotes an established absence of positive
loss for the identified loss item, not an unresolved
evidentiary question.

This module does not implement packaging and dangerous
goods obligations under Articles 827 and 828, nor
replace Articles 832 and 833 on cargo damage liability
and compensation amounts.

Special legislation and rules governing specific
transportation modes require separate verification.

Open adjudicative questions are not automatically
classified as legislative defects. This module does
not claim to exhaust all authoritative interpretations.

### Semantic Coverage Registration

- `cn_03_001` / `825`:
  `CnLaw.Semantics.FreightDisclosure.art825_rule_iff`
- `cn_03_001` / `826`:
  `CnLaw.Semantics.FreightDisclosure.art826_rule_iff`

Each entry identifies a substantive universally
quantified theorem rather than a concrete example.

This topic does not manually modify global module
registrations, axiom audit inventories, generated
mapping tables or the defect ledger.
