---

## Termination for Unusable or Hazardous Leased Property (Articles 724 and 731)

- Module: `CnLaw.Semantics.CivilCommercial.Contracts.LeaseHazard`
- Namespace: `CnLaw.Semantics.LeaseHazard`
- Law ID: `cn_03_001`
- Topic: `lease-hazard`
- Applicable version: PRC Civil Code effective January 1, 2021.

### 1. Legal Sources and Versions

1. Civil Code of the People's Republic of China,
   Articles 724 and 731.
   Adopted and promulgated on May 28, 2020;
   effective January 1, 2021.
   - Supreme People's Court republication:
     https://www.court.gov.cn/zixun/xiangqing/233181.html
   - Official text published by the National Bureau of Statistics:
     https://www.stats.gov.cn/gk/tjfg/xgfxfg/202503/t20250312_1958939.html
   - Repository corpus: `corpus/civil_code_contracts.md`.

2. SPC Interpretation on Several Issues Concerning the
   Specific Application of Law in the Trial of Disputes
   over Urban Housing Lease Contracts,
   Fa Shi [2009] No. 11.
   Adopted June 22, 2009; effective September 1, 2009.
   https://www.court.gov.cn/zixun/xiangqing/70.html

   Former Article 8 specified three termination grounds
   involving unusable leased housing.
   It is cited solely as historical background, not as
   an independently operative current provision.

3. SPC Decision Amending Twenty-seven Civil Judicial
   Interpretations, Fa Shi [2020] No. 17.
   Adopted December 23, 2020; promulgated December 29,
   2020; effective January 1, 2021.
   https://www.court.gov.cn/zixun/xiangqing/282621.html

   Item 21 expressly deleted former Article 8 of the
   urban housing lease interpretation.
   This module directly implements Civil Code Article 724
   without importing the former housing-only scope or
   superseded wording into the current rule.

   Official court republication of the amended interpretation:
   https://www.sdcourt.gov.cn/ytlkfy/401634/401608/6731348/index.html

4. Civil Code Article 565 concerns the exercise and legal
   effect of termination.
   Notice, litigation and arbitration service requirements
   are outside this module's determination.

Sources checked on December 13, 2026.

### 2. Statutory Elements

#### Article 724

Common requirements:

- The leased property is actually unusable.
- The inability to use is not caused by the lessee.
- At least one statutory circumstance causes the inability
  to use.

Alternative statutory grounds:

| Item | Ground | Model |
|---|---|---|
| Item 1 | Lawful sealing or detention by a judicial or administrative authority | `measureGround` |
| Item 2 | Dispute concerning title to the leased property | `titleGround` |
| Item 3 | Violation of mandatory use conditions prescribed by law or administrative regulation | `violationGround` |

Sealing and detention are alternatives, not cumulative
requirements.

The third ground preserves the source-level, mandatory
use-condition and causal requirements.

The mere existence of a measure, title dispute or violation
does not establish the Article 724 entitlement.

#### Article 731

- The leased property endangers the lessee's safety or health.
- Safety and health dangers are alternative grounds.
- Knowledge of the quality defect at contract formation does
  not defeat the entitlement.
- Actual personal injury, total inability to use, an Article
  724 circumstance and the non-lessee-cause requirement of
  Article 724 are not additional textual requirements.

Ordinary quality nonconformity and danger to safety or health
are distinct findings.
A mere quality defect does not establish this entitlement.

The right to terminate at any time under Article 731 is a
substantive entitlement. This module does not infer that
lawful exercise of the termination right is unnecessary.

### 3. Formal Model

`Facts` contains established factual and legal findings.

`art724` and `art731` determine the respective substantive
termination entitlements.
`canTerminate` represents entitlement under at least one
of these provisions.

Separate causal fields connect each statutory circumstance
to the inability to use, preventing unrelated facts from
being combined into an artificial entitlement.

`nonTenantCause` represents an affirmative finding that
the inability to use was not caused by the lessee.
It does not mean that every action of the lessee was faultless.

Boolean values are not missing-evidence indicators.
Unresolved findings must not be encoded as negative findings
and used to produce a final adjudication.

### 4. Theorem-to-Article Mapping

All theorems below belong to `CnLaw.Semantics.LeaseHazard`.

| Theorem | Provision | Verified property |
|---|---|---|
| `art724_iff` | Art. 724 | Complete universal characterization of the three grounds, inability to use, non-lessee cause and causal relationship |
| `art731_iff` | Art. 731 | Universal characterization of termination entitlement based on safety or health danger |
| `either_article_iff` | Arts. 724, 731 | Disjunction of the two independent entitlements |
| `art724_usable_excluded` | Art. 724 | Exclusion where use remains possible |
| `art724_tenant_cause_excluded` | Art. 724 | Exclusion where the non-lessee-cause requirement fails |
| `art724_no_causal_ground` | Art. 724 | Exclusion where none of the statutory circumstances has the required causal relationship |
| `art731_each_risk_sufficient` | Art. 731 | Independent sufficiency of either danger |
| `art731_knowledge_irrelevant` | Art. 731 | Invariance under changes in knowledge at formation |
| `art731_quality_irrelevant` | Art. 731 | Invariance under changes in a separate quality-nonconformity finding |
| `art731_no_risk` | Art. 731 | Exclusion where neither statutory danger exists |
| `art731_independent_gates` | Art. 731 | No importation of Article 724 inability-to-use and cause restrictions |
| `art724_positive_witnesses` | Art. 724, items 1–3 | Positive witnesses for sealing, detention, title dispute and mandatory use-condition violation |
| `art724_seal_boundaries` | Art. 724, item 1 | Single-variable counterexamples concerning sealing, authority, legality, causation, inability and cause |
| `art724_detention_boundary` | Art. 724, item 1 | Counterexamples involving absent detention or causation |
| `art724_title_boundaries` | Art. 724, item 2 | Counterexamples involving title dispute, causation and common requirements |
| `art724_violation_boundaries` | Art. 724, item 3 | Counterexamples involving mandatory violation, source level, causation and common requirements |
| `art731_known_defect_boundary` | Art. 731 | Known defect without danger is insufficient; adding either danger establishes entitlement |
| `articles_independent_witnesses` | Arts. 724, 731 | Witnesses for Article 724 alone, Article 731 alone and simultaneous applicability |
| `art731_survives_art724_failure` | Arts. 724, 731 | Failure of Article 724's cause requirement does not extinguish Article 731 entitlement |
| `empty_facts_no_ground` | Arts. 724, 731 | All-negative input establishes neither entitlement |

### 5. Boundaries and Counterexamples

| Scenario | Article 724 | Article 731 |
|---|---|---|
| Lawful sealing causes non-lessee-caused inability to use | Established | Not necessarily established |
| Lawful detention causes non-lessee-caused inability to use | Established | Not necessarily established |
| Title dispute causes non-lessee-caused inability to use | Established | Not necessarily established |
| Statutory mandatory use-condition violation causes non-lessee-caused inability to use | Established | Not necessarily established |
| Sealing without inability to use | Not established | Separate assessment |
| Title dispute unrelated to inability to use | Not established | Separate assessment |
| Isolated third ground lacks the required source level | Not established | Separate assessment |
| Inability to use caused by the lessee | Not established | Separate assessment |
| Property remains usable but endangers safety or health | Not necessarily established | Established |
| Known quality defect at formation with statutory danger | Separate assessment | Established |
| Mere quality defect without either danger | Separate assessment | Not established |

Counterexamples involving an isolated ground do not exclude
entitlement based on another independently satisfied ground.

### 6. Discretion, Scope and Review Boundaries

The following matters remain external factual or legal
determinations:

- Identity and competence of the authority and legality
  of the sealing or detention.
- Existence of a title dispute and its actual effect on use.
- Source level, mandatory nature and applicability of
  the relevant use-condition provision.
- Whether mixed causes satisfy the non-lessee-cause requirement.
- Existence and severity of safety or health danger and
  sufficiency of the supporting evidence.

No numerical hazard threshold is invented.
Ordinary quality defects are not presumed to create danger.

The omission of Article 724's cause restriction from
Article 731 does not imply that special cases involving
lessee-created hazards are immune from other legal rules.

The model covers only the two substantive termination
entitlements in ordinary lease contracts.

It does not establish automatic validity, invalidity,
termination, damages, rent refunds, registration effects
or special financial lease rules.

Neither provision specifies an amount calculation or a
numerical time threshold. No artificial monetary or
duration fields are introduced.

Negative results concern only the modeled provisions;
they do not exclude other grounds for termination.

### 7. Semantic Coverage Registration

- Article 724: `CnLaw.Semantics.LeaseHazard.art724_iff`
- Article 731: `CnLaw.Semantics.LeaseHazard.art731_iff`

Registration shard:
`data/semantic_coverage/lease-hazard.json`.

Do not manually modify global module registries, axiom
audit inventories, aggregate mappings or defect ledgers.
External factual and discretionary determinations are
not classified as legislative defects merely because
they require human judgment.
