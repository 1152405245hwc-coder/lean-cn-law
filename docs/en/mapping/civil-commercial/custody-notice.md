---

## Civil Code Article 893: Custody Notice and Damage Liability

### 1. Legal authorities and versions

- Law: Civil Code of the People's Republic of China.
- Law identifier: `cn_03_001`.
- Scope: Book Three, Contracts, Chapter XXI, Article 893.
- Adopted: 2020-05-28.
- Effective: 2021-01-01.
- Source verification date: 2026-12-13.
- Official sources:
  - https://www.court.gov.cn/zixun/xiangqing/233181.html
  - https://ipc.court.gov.cn/zh-cn/news/view-371.html

Related authority: Interpretation of the Supreme People's Court
on Several Issues Concerning the Application of the General
Provisions of the Contract Book of the Civil Code,
Fa Shi [2023] No. 13, Article 63.

Adopted on 2023-05-23 and effective from 2023-12-05.

Official source:
https://www.court.gov.cn/zixun/xiangqing/419382.html

Article 63 concerns the scope and foreseeability of losses,
mitigation, fault and the determination of damages.
It is not used to introduce additional special exemption
conditions into Article 893.

No specific judicial interpretation directly modifying
the elements of Article 893 was identified in the source review.

### 2. Module

- Lean file:
  `CnLaw/Semantics/CivilCommercial/Contracts/CustodyNotice.lean`
- Import path:
  `CnLaw.Semantics.CivilCommercial.Contracts.CustodyNotice`
- Namespace: `CnLaw.Semantics.CustodyNotice`

### 3. Mapping of legal elements

| Legal element | Lean definition or field | Modeling meaning |
|---|---|---|
| Delivery of the deposited item | `delivered` | Delivery circumstances covered by this article |
| Defect in the item | `hasDefect` | First disclosure trigger |
| Need for special custody measures | `needsSpecialMeasures` | Second independent disclosure trigger |
| Disclosure of the defect | `defectDisclosed` | Performance of the first disclosure duty |
| Disclosure of special measures | `specialMeasuresDisclosed` | Performance of the second disclosure duty |
| Disclosure duty | `noticeDuty` | Delivery and either statutory trigger |
| Failure to disclose | `omission` | At least one required circumstance remains undisclosed |
| Causation of item damage | `itemCause` | Causal connection between omission and item damage |
| Item loss | `itemLossFen` | Positive loss in exact integer fen |
| Exemption for item damage | `itemExemption` | Specific Article 893 exemption |
| Causation of custodian loss | `keeperCause` | Causal connection between omission and the custodian's own loss |
| Custodian loss | `keeperLossFen` | Positive loss in exact integer fen |
| Actual knowledge | `knows` | Actual awareness |
| Constructive knowledge | `shouldKnow` | Normative determination of whether the custodian should have known |
| Remedial measures | `remedyTaken` | Legally established remedial measures |
| Specific liability exception | `keeperException` | Actual or constructive knowledge together with failure to remedy |
| Depositor liability basis | `keeperClaim` | Independent causation, positive loss and exception assessment |

### 4. Complete theorem mapping

All theorems use the namespace
`CnLaw.Semantics.CustodyNotice`.

| Theorem | Provision | Verified proposition |
|---|---|---|
| `exception_clear_iff` | Article 893, second sentence, latter part | Absence of the exception is equivalent to neither actual nor constructive knowledge, or remedial measures having been taken |
| `art893_rules` | Article 893 in full | Universal characterization of the disclosure duty, omission, item exemption and liability basis for custodian loss |
| `omission_requires_duty` | Article 893, first sentence | An actionable omission presupposes an applicable disclosure duty |
| `no_omission_effects` | Article 893, second sentence | Neither specific damage consequence follows without a relevant omission |
| `no_causal_effects` | Article 893, second sentence | Each damage branch requires its corresponding causal finding |
| `nonpositive_losses` | Article 893, second sentence | Nonpositive loss amounts do not establish the corresponding damage consequence |
| `independent_causal_updates` | Article 893, second sentence | Updating one causal finding alone does not change the other branch |
| `item_exemption_knowledge_independent` | Article 893, second sentence | The exception concerning custodian loss is not directly imported into the item exemption |
| `knowledge_cross` | Article 893, second sentence | Independent evaluation of knowledge and remedial measures after establishment of the basic conditions |
| `notice_witnesses` | Article 893, first sentence | Witnesses for delivery, absence of defects, special measures and partial or complete disclosure |
| `loss_witnesses` | Article 893, second sentence | Ordinary, negative-one, zero and positive-one-fen witnesses and independent causal changes |
| `knowledge_witnesses` | Article 893, second sentence | Crossed counterexamples concerning actual knowledge, constructive knowledge and remedial measures |

Representative theorem:
`CnLaw.Semantics.CustodyNotice.art893_rules`.

### 5. Boundaries and non-vacuous witnesses

`sample` represents a delivered defective item, an applicable
failure to disclose, established causation for both kinds of
loss, and 100 fen of loss in each branch.

The custodian neither knows nor should know of the relevant
circumstances and has taken no remedial measures.

Holding other conditions fixed:

| Modification | Item exemption | Depositor liability basis |
|---|---|---|
| None | Established | Established |
| Actual knowledge only | Established | Not established |
| Constructive knowledge only | Established | Not established |
| Actual knowledge with remedial measures | Established | Established |
| Constructive knowledge with remedial measures | Established | Established |
| Remedial measures only | Established | Established |
| Remove item-loss causation only | Not established | Established |
| Remove custodian-loss causation only | Established | Not established |
| Zero item loss | Not established | Established |
| Zero custodian loss | Established | Not established |

Each loss branch is independently tested at negative one,
zero and positive one fen.

Negative amounts are abnormal inputs, not legally recognized
negative losses.

### 6. Interpretation and application boundaries

1. An established custody relationship is the context of this
   module. Contract formation, validity and the nature of
   custody fees are outside its scope.

2. The two disclosure fields represent legally sufficient
   disclosure of their respective circumstances.
   Merely sending a notice does not establish its sufficiency.

3. Each causal field concerns the relationship between an
   actual omission and the corresponding loss.
   Unrelated risks or mere temporal succession do not
   establish causation.

4. Actual knowledge, constructive knowledge and remedial
   measures are externally established factual and legal
   determinations. Where multiple risks coexist, knowledge
   and measures must relate to the omission relevant to the
   custodian's own loss, not an unrelated circumstance.

5. Taking remedial measures does not necessarily prevent
   all losses. No independent adequacy standard for remedial
   measures is imposed by this module.

6. `keeperClaim` establishes the Article 893 liability basis,
   not an entitlement to recover every asserted loss amount.
   The final damages assessment must consider the applicable
   rules, including Civil Code Articles 584, 591 and 592
   and Article 63 of the Contract General Provisions
   Interpretation.

7. Article 897 governs damage to or loss of the deposited item
   caused by improper custody, including its specific
   exemption for gratuitous custody.
   This module does not replace Article 897.
   Failure to establish the Article 893 exemption does not
   automatically establish affirmative liability under
   Article 897.

8. Cases involving concurrent causes, inadequate remediation
   or partially avoidable losses require independent
   assessment of Article 893 together with the applicable
   general liability, mitigation and fault rules.
   The module prescribes neither complete exemption nor
   proportional allocation nor a fixed compensation ratio.

These matters remain open to legal review.
They are not declared legislative defects, and unverified
interpretations are not presented as authoritative law.

### 7. Verification and registration

Semantic coverage registration:
`data/semantic_coverage/custody-notice.json`.

Only Article 893 is registered. Article 897 and the related
judicial interpretation are not registered by this module.
