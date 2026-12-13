---

## Direct-descendant representation, increased shares and appropriate grants

### Sources and module

- [Civil Code of the People's Republic of China](https://ipc.court.gov.cn/zh-cn/news/view-371.html), Articles 1125, 1128 and 1129.
- [SPC Interpretation (I) on the Succession Book of the Civil Code](https://www.court.gov.cn/zixun/xiangqing/282091.html), Articles 16–18, Fa Shi [2020] No. 23.
- Both instruments took effect on 1 January 2021.
- Repository corpus: [Civil Code, Succession](../../../../corpus/civil_code_succession.md) and [Succession Interpretation (I)](../../../../corpus/civil_code_succession_interp1.md).
- Semantic module: [RepresentationRelief.lean](../../../../CnLaw/Semantics/CivilCommercial/Succession/RepresentationRelief.lean).
- Namespace: `CnLaw.Semantics.Succession.RepresentationRelief`.

This module supplements the representation-depth model in `Basic.lean` and the disqualification model in `Disqualification.lean`, without replacing either.

### Facts and legal effects

The scope is limited to direct-descendant representation under the applicable rules in force from 2021.

`baseEligibility` combines prior death of the decedent's child, a legally qualifying direct-descendant relationship, application of statutory succession to the relevant estate property, and other eligibility requirements.

Legally recognized adoptive and other qualifying relationships are not excluded. Other eligibility is externally assessed and must not incorporate the predecessor's retention of inheritance rights or require existing representation status for an appropriate grant.

`predecessorLost` records the final disqualification status under Article 1125, accounting for all applicable grounds and exceptions involving repentance and forgiveness or subsequent testamentary designation. Mere misconduct is insufficient as an input for confirmed loss. Absolute grounds and grounds subject to exceptions remain distinct.

| Rule | Conditions and effect |
|---|---|
| Civil Code Article 1128, paragraph 1 | Representation is established when the common requirements are satisfied and the predecessor is confirmed not disqualified. |
| Interpretation Article 16 | An eligible representative may receive an increased share if lacking both capacity for work and a source of livelihood, or having discharged the principal duty of support toward the decedent. |
| Interpretation Article 17, first sentence | Confirmed disqualification of the predecessor bars representation through that person. |
| Interpretation Article 17, second sentence | Where the common requirements are satisfied and the predecessor is disqualified, the descendant may receive an appropriate grant upon satisfying both hardship conditions or having provided substantial support to the decedent. |
| Civil Code Article 1129 and Interpretation Article 18 | An otherwise eligible widowed daughter-in-law or son-in-law who discharged the principal duty of support toward the relevant parents-in-law qualifies as a first-order heir. Regardless of remarriage, that status does not bar representation by their children. |

Principal support and substantial support are separately assessed inputs. Neither automatically supplies the other's factual determination, and the model does not assert that the two legal concepts are mutually exclusive.

The four evidence states are `yes` (confirmed), `no` (confirmed negative), `unknown` (missing evidence), and `conflict` (unresolved conflicting evidence).

A decisive negative conjunct or positive disjunct controls the corresponding result. Otherwise, conflict or missing evidence is preserved. Original evidence must remain available; a determinate result does not resolve unrelated evidentiary disputes.

A positive increased-share or appropriate-grant result establishes permission, not mandatory allocation or actual acquisition. A negative result excludes only the corresponding modeled route.

### Theorem mapping

| Theorem | Preconditions and conclusion |
|---|---|
| `both_yes_iff` | Conjunction is confirmed exactly when both facts are confirmed. |
| `both_no_iff` | Conjunction is confirmed negative exactly when at least one fact is confirmed negative. |
| `either_yes_iff` | Disjunction is confirmed exactly when at least one fact is confirmed. |
| `either_no_iff` | Disjunction is confirmed negative exactly when both facts are confirmed negative. |
| `negate_yes_iff` | Negation is confirmed exactly when its input is confirmed negative. |
| `negate_no_iff` | Negation is confirmed negative exactly when its input is confirmed. |
| `base_yes_iff` | Common eligibility is confirmed exactly when all four eligibility facts are confirmed. |
| `base_no_iff` | Common eligibility is confirmed negative exactly when at least one eligibility fact is confirmed negative. |
| `hardship_yes_iff` | Hardship is confirmed exactly when both lack of work capacity and lack of livelihood source are confirmed. |
| `hardship_no_iff` | Hardship is confirmed negative exactly when at least one of those conditions is confirmed negative. |
| `representation_yes_iff` | Representation is confirmed exactly when common eligibility and absence of predecessor disqualification are confirmed. |
| `representation_no_iff` | Representation is confirmed negative exactly when common eligibility is confirmed negative or predecessor disqualification is confirmed. |
| `more_yes_iff` | Increased-share permission is confirmed exactly when representation and either hardship or principal support are confirmed, under Interpretation Article 16. |
| `more_no_iff` | Increased-share permission is confirmed negative exactly when representation is confirmed negative, or hardship and principal support are both confirmed negative. |
| `grant_yes_iff` | Appropriate-grant permission is confirmed exactly when common eligibility, predecessor disqualification, and either hardship or substantial support are confirmed, under Interpretation Article 17. |
| `grant_no_iff` | Appropriate-grant permission is confirmed negative exactly when common eligibility is confirmed negative, predecessor disqualification is confirmed absent, or hardship and substantial support are both confirmed negative. |
| `loss_blocks_representation` | Confirmed predecessor disqualification bars representation through that person regardless of other inputs. |
| `grant_never_restores_representation` | Confirmed appropriate-grant permission entails negative representation and negative Article 16 increased-share permission. |
| `unresolved_loss_preserved` | With confirmed common eligibility, unknown or conflicting disqualification evidence respectively preserves unknown or conflicting representation status. |
| `first_order_yes_iff` | First-order eligibility of the widowed in-law is confirmed exactly when the qualifying relationship, principal support and other eligibility are confirmed. |
| `first_order_no_iff` | That first-order eligibility is confirmed negative exactly when at least one of its three requirements is confirmed negative. |
| `remarriage_invariant` | Changing remarriage status alone never changes first-order eligibility. |
| `widow_independent` | With fixed descendant facts, changing the widowed in-law record leaves representation, increased-share and appropriate-grant results unchanged. |
| `widow_and_child_coexist` | Independently confirmed representation and first-order eligibility remain simultaneously established in the combined outcome. |
| `support_threshold_witness` | Four constructed inputs distinguish principal support for increased shares from substantial support for post-disqualification grants, without automatically substituting either assessment for the other. |
| `hardship_double_condition_witness` | Lack of work capacity alone does not trigger increased-share permission; lack of livelihood source alone does not trigger a post-disqualification grant. Both hardship conditions together trigger the respective permissions in their applicable branches. |
| `missing_and_conflict_witness` | With common eligibility and both support inputs confirmed, unknown or conflicting loss evidence preserves the corresponding unresolved status for representation, increased shares and appropriate grants. |
| `decisive_support_witness` | Missing and conflicting hardship evidence does not defeat an independently confirmed support condition in its applicable permission route. |
| `no_predecease_witness` | Confirmed absence of prior death prevents all three descendant routes in this module despite conflicting loss evidence and confirmed support inputs. |
| `remarriage_witness` | With the remaining in-law requirements confirmed, negative, positive, unknown and conflicting remarriage states all preserve first-order eligibility. |
| `widow_evidence_witness` | Missing or conflicting principal-support evidence affects the in-law's own eligibility without defeating independently established child representation. |
| `coexistence_witness` | A concrete remarried in-law and qualifying descendant witness simultaneous first-order eligibility and representation. |

The first six theorems are private logical helpers. The remaining theorems establish public semantic properties and boundary witnesses.

### Scope and limitations

Collateral representation, numerical shares, redistribution between heirs, estate partition, temporal applicability and factual or judicial discretion are excluded.

An appropriate grant does not restore inheritance by representation. Increased-share permission does not necessarily mean exceeding the predecessor's share.

First-order eligibility under Article 1129 is not merged numerically with the child's representative share. Remarriage neither establishes nor extinguishes the principal-support requirement automatically.

Constructed mismatches between support inputs test independent evidence handling; they are not assertions that those combinations constitute legally established facts.

The theorems establish properties of the formalized rules, not findings of fact or judgments in individual disputes.
