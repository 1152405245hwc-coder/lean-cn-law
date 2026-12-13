# Construction Repair Cost Claims

Lean module:
[ConstructionRepairCosts.lean](../../../../CnLaw/Semantics/CivilCommercial/Contracts/ConstructionRepairCosts.lean)

Namespace: `CnLaw.Semantics.ConstructionRepairCosts`

## 1. Legal sources and editions

| Authority | Provisions | Edition | Effective date | Norm registration |
|---|---|---|---|---|
| [Construction Contract Judicial Interpretation II](https://www.court.gov.cn/zixun/xiangqing/504221.html), Fa Shi [2026] No. 12 | Article 16(1)–(2), Article 23 | 2026-03-17 | 2026-06-30 | `.pending "construction_contract_interp2"` |
| [Civil Code of the People's Republic of China](https://www.court.gov.cn/zixun/xiangqing/233181.html) | Articles 801 and 793(2)(1) | 2020-05-28 | 2021-01-01 | `.registered "cn_03_001"` |
| [Construction Contract Judicial Interpretation I](https://www.court.gov.cn/zixun/xiangqing/282111.html), Fa Shi [2020] No. 25 | Articles 12 and 16 | 2020-12-25 | 2021-01-01 | `.pending "construction_contract_interp1"` |

Interpretation II was promulgated on June 29, 2026.
Its corpus edition is the adoption date of March 17, 2026,
not the promulgation date or effective date.

Both judicial interpretations are present in the repository corpus.
Corpus inclusion does not establish national Norm registration.

## 2. JG16-S1: Advance payment without repair notice

### Neutral review questions

Where construction quality fails to conform to the agreement
for reasons attributable to the contractor, how does notice
requesting repair affect the employer's advance-payment claim?

Does giving notice necessarily establish entitlement to advance payment?

Is an unverified notice fact equivalent to established absence of notice?

### Source and model

Article 16(1) of Interpretation II expressly rejects the specified
advance-payment claim where the employer has not notified the
contractor to repair.

Civil Code Article 801 provides the related statutory foundation
for repair, reworking or reconstruction without charge
within a reasonable period.

`repairModel` evaluates applicability, claim type, contractor
causation, nonconforming quality and notice evidence.

| Notice status | Article 16(1) outcome |
|---|---|
| Absence of notice established | Express rejection of the advance-payment claim |
| Notice established | Specific rejection condition not established; no automatic support |
| Notice unverified | Factual uncertainty retained |

Refuted contractor causation and unverified contractor causation
are treated separately.

The absence of the specified claim, conforming construction quality
or other unmet conditions does not determine unrelated rights.

### Proofs

- `advance_notice_partition`: three notice outcomes for arbitrary
  facts relevant to paragraph 2.
- `advance_notice_never_positive`: paragraph 1 does not itself
  generate an affirmative payment entitlement.
- `advance_readings_agree`: both interpretive paths agree
  on paragraph 1.
- `contractor_cause_required`, `contractor_cause_unknown`:
  refuted and unverified causation remain distinct.
- `s1_notice_mutation`, `s1_causation_mutation`:
  single-field mutation witnesses.
- `s1_quality_and_claim_mutation`: quality and claim contrasts.

## 3. JG16-S2: Refusal, unsuccessful timely repair and completed repair

### Neutral review questions

Where the contractor refuses repair or fails to restore conformity
within a reasonable period, does the same cost-recovery rule apply
before and after the employer actually repairs the defect?

Does obtaining an estimate or expert assessment alone establish
the conditions for paragraph 2?

Is insufficient evidence of reasonable costs equivalent to
evidence disproving the reasonableness of the claimed costs?

### Source and model

Article 16(2) of Interpretation II states alternative grounds:
refusal to repair or failure to restore conformity within
a reasonable period.

Assuming the shared facts and temporal applicability are established:

| Refusal | Failure within reasonable period | Employer repaired | Reasonable costs | Textual reading |
|---|---|---|---|---|
| Yes | No | Yes | Established | Support |
| No | Yes | Yes | Established | Support |
| Unknown | Yes | Yes | Established | Support |
| No | No | Yes | Established | Special support rule not established |
| No | Unknown | Yes | Established | Factual uncertainty |
| Yes | No | No | Established | Special support rule not established |
| Yes | No | Unknown | Established | Factual uncertainty |
| Yes | No | Yes | Refuted | Special support rule not established |
| Yes | No | Yes | Unverified | Factual uncertainty |

These outcomes concern Article 16(2), not the disposition
of the entire dispute.

`reasonableCosts` concerns the reasonable portion that can be
established by evidence. It does not require every claimed expense
to be reasonable or every invoice to have been paid.

Completed repair is distinguished from plans, quotations
and expert assessments.

The reasonable period and actual restoration of conformity
are externally assessed facts.

### Proofs

- `refusal_suffices_as_ground`, `timeout_suffices_as_ground`:
  independent alternative grounds.
- `both_grounds_refuted`, `unknown_alternative_not_refuted`:
  refutation and uncertainty.
- `post_refusal_support`, `post_timeout_support`:
  either established ground satisfies the disjunction.
- `post_before_repair_not_supported`: the special support rule
  is not established before actual repair, for arbitrary other evidence.
- `post_repair_unknown_preserved`: uncertain repair completion
  remains uncertain.
- `post_cost_evidence_partition`: three reasonable-cost evidence states.
- `post_support_iff`: necessary and sufficient conditions for
  affirmative support under the textual reading.
- `s2_refusal_alternative_mutation`,
  `s2_timeout_alternative_mutation`,
  `s2_actual_repair_mutation`,
  `s2_reasonable_cost_mutation`: concrete mutation witnesses.

## 4. Alternative readings and their limits

The Supreme People's Court's accompanying
[official questions and answers](https://www.court.gov.cn/zixun/xiangqing/504201.html)
emphasize repair notice and restoration of contractual conformity.

Two executable interpretive paths are therefore retained:

1. Textual and systematic reading: established refusal or failure
   within a reasonable period, together with the other conditions
   expressly stated in paragraph 2, does not require an additional
   independent notice finding.
2. Strict-notice reading: paragraph 2 additionally requires
   established notice before the employer's repair.

The first component of `repairModel.expected` represents
the former and the second component represents the latter.

| Other paragraph 2 conditions | Notice | Textual reading | Strict-notice reading |
|---|---|---|---|
| Established | Established | Support | Support |
| Established | Absence established | Support | Special support rule not established |
| Established | Unverified | Support | Factual uncertainty |

These contrasts assume that refusal or the alternative ground
has independently been established.

A bare allegation of refusal cannot establish the relevant fact.

Failure of the strict-notice path is not automatically
the express rejection under paragraph 1.
Paragraph 1 concerns advance-payment claims, not all claims
for reimbursement after repair.

Whether explicit anticipatory refusal, impossibility of notice,
urgent hazard mitigation or similar circumstances justify
substitution or exceptions remains a question for case-specific
legal assessment.

The model creates no general exception and does not classify
this interpretive difference as a legislative defect.

Corresponding proofs:

- `strict_support_implies_literal`
- `post_readings_agree_when_notified`
- `post_notice_reading_disagreement`
- `post_unknown_notice_reading_disagreement`
- `s2_notification_reading_mutation`

## 5. Temporal applicability under Article 23

The model uses the actual court acceptance date and the
newly accepted first-instance construction contract dispute status.

| Acceptance date and case status | Article 23 outcome |
|---|---|
| 2026-06-29, qualifying first instance | Not applicable |
| 2026-06-30, qualifying first instance | Applicable |
| 2026-07-01, qualifying first instance | Applicable |
| Unknown date, qualifying first instance | Factual uncertainty |
| 2026-06-31 | Invalid date |
| 2026-02-29 | Invalid date |
| Qualifying first-instance status refuted | Not applicable |
| Acceptance after commencement, case status unknown | Factual uncertainty |

The shared `CnLaw.TimePeriod.Ymd.valid` and `Ymd.lt`
validate and compare dates.

The date of filing does not replace the actual acceptance date.
Malformed dates are not treated as valid calendar dates.

`temporalModel` directly governs both repair-cost claim paths.

Non-applicability of Interpretation II does not determine
claims under the Civil Code or other applicable authorities.

Corresponding proofs:

- `temporal_invalid_date`
- `temporal_before_effective`
- `temporal_on_or_after_effective`
- `temporal_stage_partition`
- `temporal_missing_date`
- `temporal_date_boundary`
- `temporal_invalid_concrete`
- `temporal_exclusion_not_merits`
- `temporal_uncertainty_propagates`
- `s1_temporal_mutation`
- `s2_temporal_mutation`
- `s2_non_first_instance_mutation`

## 6. LegalModel bindings and typed mappings

| Declaration | Purpose |
|---|---|
| `temporalModel` | Executable Article 23 applicability judgment |
| `repairModel` | Executable Article 16 judgments and alternative readings |
| `claimModel` | Two specified claim actions |
| `claimMapping` | Source-term mapping for the two claims |
| `claimActionAdapter` | Shared `Action.request` adaptation |
| `groundModel` | Two specified factual grounds under paragraph 2 |
| `groundMapping` | Source-term mapping for refusal and unsuccessful timely repair |

Both claim actions map to the shared request concept,
but their legal objects remain distinct.

The two grounds represent factual triggering conditions,
not statutory action powers.

`groundEvidence` connects the typed grounds to
`replacementRepairGround`, then to `postRepairEvidence`
and the actual `repairModel`.

The shared `FactStatus` represents established, refuted and
unverified facts without adding fictitious statutory categories.

`claim_mapping_exact`, `ground_mapping_exact`,
`claims_remain_distinct`, `claim_adapter_exact`,
`ground_evidence_exact` and `alternative_grounds_exact`
anchor the source terms, representations, adaptation
and actual evidence projections.

## 7. Result semantics

| Lean result | Meaning |
|---|---|
| `determined (some true)` | Express support under the modeled provision |
| `determined (some false)` | Express rejection under the modeled provision |
| `determined none` | No affirmative or negative conclusion from the specific rule |
| `unknown unverifiedFact` | Decisive facts remain unverified |
| `unknown invalidDate` | A supplied acceptance date is malformed |

An unmet special rule is not a determination that
the substantive claim fails under every available legal basis.

## 8. Related provisions and public case calibration

Article 12 of Interpretation I addresses reduction of
the construction price payable. That claim is distinct from
advance payment or reimbursement under Article 16
of Interpretation II.

Article 16 of Interpretation I concerns combined adjudication
of counterclaims, not automatic substantive support for repair costs.

Civil Code Article 793(2) addresses relevant consequences of
an invalid construction contract and failed acceptance.
Its entire set of conditions must not be transplanted
indiscriminately into Article 16 of Interpretation II.

Case 6 in the Supreme People's Court's
[typical construction contract cases published on June 29, 2026](https://www.court.gov.cn/zixun/xiangqing/504211.html)
involves expert assessments of repair costs.

However, the published disposition addresses termination,
withdrawal and site handover, while other disputes remained
for further adjudication.

It does not establish a direct affirmative repair-cost holding
under Article 16.

No public judgment sufficient to independently calibrate
the two competing notice readings was obtained in this review.

The module excludes quality deposits, priority payment rights,
specific cost calculations, allocation of comparative fault,
contract validity, limitation periods and other independent claims.
