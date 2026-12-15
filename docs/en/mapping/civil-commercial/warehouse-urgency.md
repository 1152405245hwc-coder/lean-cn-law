---

## Demands and emergency disposition of hazardous stored goods

### 1. Legal sources and versions

- Statute: Civil Code of the People's Republic of China.
- Law identifier: `cn_03_001`.
- Principal provision: Article 913.
- Adjacent provisions: Articles 912, 917 and 918.
- Adopted: 2020-05-28.
- Effective: 2021-01-01.
- Official source:
  https://www.court.gov.cn/zixun/xiangqing/233181.html
- Official cross-check:
  https://ipc.court.gov.cn/zh-cn/news/view-371.html
- Source verification date: 2026-12-13.

Related judicial interpretation:

Interpretation of the Supreme People's Court on Several
Issues Concerning the Application of the General Provisions
of the Contract Book of the Civil Code of the PRC,
Fa Shi [2023] No. 13.

Promulgated on 2023-12-04 and effective from 2023-12-05.

Official source:
https://www.court.gov.cn/zixun/xiangqing/419382.html

The interpretation provides general contractual context.
No provision specifically elaborating the emergency
disposition conditions of Article 913 was identified
in the text searched. No additional statutory condition
is inferred from that interpretation.

### 2. Module

- File: `CnLaw/Semantics/CivilCommercial/Contracts/WarehouseUrgency.lean`
- Import: `CnLaw.Semantics.CivilCommercial.Contracts.WarehouseUrgency`
- Namespace: `CnLaw.Semantics.WarehouseUrgency`

### 3. Normative semantics

Article 913 distinguishes:

1. The custodian's duty to demand necessary disposition
   upon discovering deterioration or other damage to
   admitted goods that endangers the safety and normal
   custody of other stored goods.
2. Permission for the custodian to undertake necessary
   disposition in an emergency.
3. The duty of timely notification after actual
   emergency disposition.

Either the depositor or the warehouse receipt holder
is an eligible recipient. Notification of both is
not required by the modeled provision.

The notification duty under Article 912 does not
require danger to other stored goods.

Ordinary notification, a demand for necessary
disposition and subsequent notification are
represented independently.

Emergency permission does not require a completed
prior demand, expiration of a demand period or
actual monetary loss.

Urgency does not authorize every possible measure.
The particular measure must also be necessary.

Compensation and exemptions under Article 917 require
separate assessment. Only its positive compensation
ground is represented as an auxiliary independence
check. Article 917 is not comprehensively modeled.

### 4. Definition mapping

| Lean definition | Legal source | Semantics |
| --- | --- | --- |
| `eligible` | Articles 912 and 913 | Depositor or warehouse receipt holder |
| `damageTrigger` | Articles 912 and 913 | Discovery of deterioration or other damage to admitted goods |
| `noticeDuty` | Article 912 | Ordinary notification duty |
| `demandDuty` | Article 913, first sentence | Demand duty upon danger to other stored goods |
| `ordinaryDemandDuty` | Alternative reading of Article 913 | Demand duty in the nonurgent procedural branch |
| `emergencyPermission` | Article 913, second sentence | Permission for necessary emergency disposition |
| `postDuty` | Article 913, second sentence, proviso | Subsequent notification under the protective reading |
| `authorizedPostDuty` | Alternative reading of Article 913 | Subsequent notification limited to authorized disposition |
| `properDemand` | Article 913, first sentence | Demand for necessary disposition addressed to an eligible recipient |
| `properNotice` | Article 912 | Timely notification describing damage to an eligible recipient |
| `properPost` | Article 913, second sentence, proviso | Timely subsequent notification describing the situation |
| `positiveGround917` | Article 917, first sentence | Damage or loss caused by improper custody during storage |

**Source bindings (architecture migration):** `sourceArt912`, `sourceArt913` and
`sourceArt917` locate paragraph 1 of Articles 912, 913 and 917 of `cn_03_001`,
respectively, quoting each complete paragraph. The edition key is `2020-05-28`
(both `enacted_date` and `amended_date` in the corpus metadata), distinct from
commencement on `2021-01-01`, according to
`corpus/manifest.json` and `corpus/civil_code_contracts.md` at the fixed baseline,
cross-checked against the official Civil Code text at:
https://www.cac.gov.cn/2020-06/01/c_15925617772683192.htm .

| Existing definition | Actual `LegalModel` binding | Principal source and method |
| --- | --- | --- |
| `eligible` | `eligibleBinding` | Article 913, literal; Article 912 supports it |
| `damageTrigger` | `damageTriggerBinding` | Article 912, literal; Article 913 supports it |
| `noticeDuty` / `properNotice` | `noticeDutyBinding` / `properNoticeBinding` | Article 912, literal |
| `demandDuty` / `properDemand` | `demandDutyBinding` / `properDemandBinding` | Article 913, literal |
| `ordinaryDemandDuty` | `ordinaryDemandDutyBinding` | Article 913, systematic, pending review |
| `emergencyPermission` | `emergencyPermissionBinding` | Article 913, literal |
| `postDuty` | `postDutyBinding` | Article 913, purposive, pending review |
| `authorizedPostDuty` | `authorizedPostDutyBinding` | Article 913, systematic, pending review |
| `properPost` | `properPostBinding` | Article 913, literal |
| `positiveGround917` | `positiveGround917Binding` | Article 917, literal, first-sentence positive ground only |
| `demandCandidate` / `ordinaryDemandCandidate` | `demandCandidateBinding` / `ordinaryDemandCandidateBinding` | Article 913, respective rule readings |
| `postCandidate` / `authorizedPostCandidate` | `postCandidateBinding` / `authorizedPostCandidateBinding` | Article 913, respective rule readings |

`recipientBinding` / `recipientMapping` bind the terms “存货人” and “仓单持有人”
to the actual listed recipients. `postTimingBinding` / `postTimingMapping` bind
“事后应当将该情况及时通知” to the timely subsequent-notification category.
Absent and other recipients, absent, prior and late notification are retained
as unlisted counterstates; `emergencyWitness` supplies concrete counterexample
facts rather than a legal judgment. All 18 original public theorems and the
private witness proof remain unchanged, with statements using actual bound
rules. All four candidates retain their comparison domain, rules and `unverified`
status. New anonymous regressions exercise the bound values for both enumerations,
nonurgent demand, emergency permission and subsequent notification, late notice,
and both interpretive disagreements.

### 5. Complete theorem mapping

All theorems are in
`CnLaw.Semantics.WarehouseUrgency`.

| Theorem | Provision | Verified semantic property |
| --- | --- | --- |
| `art913_rules` | Article 913 | Separate demand, emergency permission and subsequent-notification conditions |
| `damage_kind_boundary` | Articles 912 and 913 | Deterioration and other damage are alternatives; neither means no damage trigger |
| `admission_discovery_boundary` | Article 913 | Missing admission or discovery defeats the modeled demand trigger |
| `no_danger_only_notice` | Articles 912 and 913 | Ordinary notification may remain applicable without danger to other goods |
| `danger_boundary` | Articles 912 and 913 | Changing danger alone does not change ordinary notification |
| `urgency_boundary` | Article 913 | Changing urgency changes permission and exposes the alternative demand reading |
| `necessity_boundary` | Article 913 | Necessity limits permission; alternative subsequent-duty readings are preserved |
| `action_boundary` | Article 913 | Permission does not establish actual disposition |
| `permission_without_prior_demand` | Article 913 | Missing prior demand does not defeat emergency permission |
| `demand_recipient_content_boundary` | Article 913 | Eligible recipients and substantive demand content |
| `ordinary_notice_boundary` | Article 912 | Independent ordinary-notification recipient and timeliness conditions |
| `post_timing_boundary` | Article 913 | Prior, timely subsequent, late subsequent and absent notification |
| `post_recipient_content_boundary` | Article 913 | Eligible recipients and content of subsequent notification |
| `notice_not_post` | Articles 912 and 913 | Compliant ordinary notification does not automatically replace subsequent notification |
| `compensation_independent` | Articles 913 and 917 | Identical emergency permission permits different positive compensation grounds |
| `demand_disagreement` | Article 913 | Demand readings differ in an emergency even when the measure is necessary |
| `post_disagreement` | Article 913 | Post-action notice readings differ after an unnecessary emergency measure |
| `candidates_not_current` | Article 913 | All four candidates are outside the current rule set |

### 6. Boundaries and counterexamples

- Discovered deterioration without danger to other goods:
  Article 912 remains applicable, but Article 913 does not
  independently authorize emergency disposition.
- Danger without urgency:
  the demand duty applies, but emergency permission does not.
- Urgency without necessity of the particular measure:
  Article 913 does not authorize that measure.
- Permission without actual disposition:
  no action-triggered subsequent-notification duty arises.
- Necessary emergency disposition without prior demand:
  emergency permission is not thereby defeated.
- Ordinary notification without subsequent notification:
  the Article 913 subsequent duty is not automatically fulfilled.
- Notification to an ineligible recipient or without
  describing the situation:
  the modeled subsequent-notification conditions are not met.
- Authorized emergency disposition may coexist with
  independently established damage caused by earlier
  improper custody.

### 7. Interpretive alternatives and discretion

First interpretive question:

Does the first-sentence demand duty formally remain
applicable in an emergency, or does the emergency
procedure replace ordinary demand with direct
disposition and subsequent notification?

`demandDuty` preserves the first-sentence trigger.
`ordinaryDemandDuty` represents the procedural
replacement reading.

Neither reading makes prior demand or waiting for
a response a condition of emergency permission.

Second interpretive question:

Does the express subsequent-notification duty remain
applicable when actual emergency disposition exceeds
the necessary scope?

`postDuty` adopts a protective reading under which
lack of authorization does not erase notification.

`authorizedPostDuty` preserves the narrower reading.
That reading does not exclude notification duties
arising from other legal sources.

Both questions remain open to independent legal review.
Neither is classified as a legislative defect.

Legal review queue (Article 913). All four candidates in
`CnLaw.Kernel.Interpretation` use the same `damageTrigger` domain.
The custodian discovers deterioration of admitted goods that endangers
other stored goods and acts in an emergency. If the measure is necessary,
`demandCandidate` still requires a demand and `ordinaryDemandCandidate`
does not. Change only necessity to false. Now `postCandidate` requires
subsequent notice and `authorizedPostCandidate` does not derive that
duty from this proviso. Each `DisagreeOn` proof compares the same duty
on identical facts. All four candidates are `unverified` and do not
establish an authoritative interpretation.

### 8. Modeling limitations

Danger, urgency, necessity, timeliness, communication
content and causation are externally assessed facts
or legal evaluations.

`threatensOtherStorage` represents the combined
statutory danger assessment. It does not mechanically
require separately realized harm to both safety and
normal custody.

`PostTiming` distinguishes temporal order and
timeliness without inventing fixed hours, calendar
days or grace periods.

Whether identical recorded timestamps establish
temporal order is left to evidentiary assessment.

Absence of recorded compliant notification does not
establish expiration of the timely-notification
window or contractual breach.

No monetary calculation, compensation ratio or
allocation of expenses is performed.

The module neither provides a complete treatment
of ownership disposition, dangerous-goods regulation
or necessity defenses, nor excludes other legal
grounds of authorization.
