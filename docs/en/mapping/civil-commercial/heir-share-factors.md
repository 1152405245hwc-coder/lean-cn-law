---

## Factors affecting shares among statutory heirs of the same order

### Authorities and module

- Civil Code of the People's Republic of China, Art. 1130, effective 1 January 2021. [Official text](https://ipc.court.gov.cn/zh-cn/news/view-371.html).
- Supreme People's Court Interpretation (I) on Succession under the Civil Code, Arts. 19, 22 and 23, Fa Shi [2020] No. 23, effective 1 January 2021. [Official text](https://www.court.gov.cn/zixun/xiangqing/282091.html).
- Corpus: `corpus/civil_code_succession.md`, line 73; `corpus/civil_code_succession_interp1.md`, lines 61, 67 and 69.
- Article anchors: `CnLaw.Generated.CivilCodeSuccession.sec_1130`, `CnLaw.Generated.CivilCodeSuccessionInterp1.sec_19`, `sec_22` and `sec_23`.
- Module: `CnLaw/Semantics/CivilCommercial/Succession/HeirShareFactors.lean`.
- Namespace: `CnLaw.Semantics.HeirShareFactors`.

### Facts and normative effects

`inScope` denotes an established allocation of inheritance shares among statutory heirs of the same order. Eligibility, factual findings and legal assessments are externally established.

| Output | Conditions and normative force |
|---|---|
| `ordinarilyEqual` | Ordinary principle of equal shares within the applicable scope. |
| `mustCare` | Special hardship and lack of working capacity require due consideration. |
| `mustRecognize19` | Providing the principal economic support or principal assistance through labor or similar means requires recognition of performance of principal maintenance or support duties. |
| `mayMore` | Established performance of principal support duties or cohabitation permits a larger share. |
| `mustReduceOrExclude1130` | Capacity and conditions to provide support, together with failure to perform support duties, require a reduced share or no share. |
| `mayUnequal` | Agreement among heirs permits unequal shares. |
| `ordinarilyUnaffected22` | An heir capable, suitably situated and willing to provide support should ordinarily not have their share affected on this account where the deceased expressly declined that support because of regular income and working capacity. |
| `mayReduceOrExclude23` | Capacity and conditions to provide support, cohabitation, and failure to support the deceased who needed support permit a reduced share or no share. |

`otherMainSupport` represents performance of principal support duties established through other legally assessed grounds. Interpretation Art. 19 supplies sufficient grounds for recognition without excluding other grounds.

`failsSupportDuty` represents established failure to perform support duties, not merely absence of principal support.

`refusalBecauseIncomeAndAbility` preserves the causal connection between the express refusal and the deceased's regular income and working capacity under Interpretation Art. 22.

### Theorem mapping

All theorems below belong to the namespace identified above.

| Lean theorem | Premises and conclusion | Authority |
|---|---|---|
| `ordinary_equal_iff` | The ordinary equality principle is triggered iff the case is within scope. | Art. 1130(1) |
| `care_iff` | Within scope, mandatory consideration is triggered iff special hardship and lack of working capacity both exist. | Art. 1130(2) |
| `recognize19_iff` | Within scope, the Art. 19 recognition rule is triggered iff principal economic support or principal assistance through labor or similar means is provided. | Interpretation Art. 19 |
| `more_iff` | Within scope, permission for a larger share is triggered iff principal support established on other grounds, principal economic support, principal labor or similar assistance, or cohabitation exists. | Art. 1130(3); Interpretation Art. 19 |
| `reduce1130_iff` | Within scope, mandatory reduction or exclusion is triggered iff support capacity, support conditions and failure to perform support duties coexist. | Art. 1130(4) |
| `unequal_iff` | Within scope, unequal allocation is permitted iff the heirs agree to it. | Art. 1130(5) |
| `unaffected22_iff` | Within scope, ordinary protection against an effect on shares on this account is triggered iff support capacity, conditions, willingness, regular income, working capacity, express refusal and its specified cause all exist. | Interpretation Art. 22 |
| `reduce23_iff` | Within scope, the interpretation's permission for reduction or exclusion is triggered iff support capacity, conditions, failure of duty, cohabitation and the deceased's need for support coexist. | Interpretation Art. 23 |
| `outside_scope` | For arbitrary remaining facts, disabling the scope disables every modeled normative output. | Scope boundary |
| `overlap_iff` | Permission for a larger share, statutory mandatory reduction or exclusion, and the interpretation's permission for reduction or exclusion coexist iff the scope and all Art. 23 factual conditions are satisfied. | Art. 1130(3), (4); Interpretation Art. 23 |
| `recognition_boundaries` | Principal economic support alone or principal labor or similar assistance alone triggers recognition and permission for a larger share. Other established grounds alone permit a larger share without triggering the Art. 19 recognition route. | Interpretation Art. 19; Art. 1130(3) |
| `cohabitation_boundary` | With capacity, conditions, failure of duty and need fixed, removing cohabitation disables the larger-share and Art. 23 permissions but preserves statutory mandatory reduction or exclusion. | Art. 1130(3), (4); Interpretation Art. 23 |
| `support_conditions_boundary` | In the cohabiting neglect case, separately removing support capacity or support conditions disables both reduction or exclusion rules while preserving the larger-share permission. | Art. 1130(3), (4); Interpretation Art. 23 |
| `need_boundary` | Removing only the deceased's need for support in the same case disables the Art. 23 permission while preserving the other two normative outputs. | Art. 1130(3), (4); Interpretation Art. 23 |
| `refusal_boundary` | The complete Art. 22 witness triggers protection; separately removing any of its seven conditions disables that rule. | Interpretation Art. 22 |
| `hardship_boundary` | Both hardship and lack of working capacity trigger mandatory consideration; either condition alone does not. | Art. 1130(2) |
| `agreement_boundary` | Adding agreement alone triggers permission for unequal allocation while preserving the ordinary equality principle. | Art. 1130(1), (5) |

### Normative overlap and further legal review

Where an heir cohabits with the deceased but fails to perform support duties towards the deceased who needed support, the permission for a larger share under Art. 1130(3), the mandatory reduction or exclusion under Art. 1130(4), and the discretionary reduction or exclusion under Interpretation Art. 23 may all be triggered.

The model preserves the distinct normative force of each authority. It does not equate rule activation with a final judicial outcome or impose an unverified priority.

Coordination of these norms and case-specific discretion require legal review. [Topic review card](https://github.com/orgs/lean-cn-law/projects/1/views/1?pane=issue&itemId=339603745).

The proven result is normative overlap, not a finding of legislative defect.

### Scope boundaries

- No duplication of inheritance ordering, representation or share-allocation algebra in `Basic.lean`.
- No calculation of actual shares, amounts or adjustment ratios.
- Mandatory consideration does not automatically require a larger share.
- Ordinary equality and ordinary protection are not absolute outcomes.
- The sufficient recognition grounds in Interpretation Art. 19 are not treated as necessary conditions.
- Cohabitation does not substitute for performance of support duties.
- Interpretation Art. 22 protects against an effect on shares on the specified account without excluding independent adjustment grounds.
- Boolean inputs represent established facts only. Missing evidence, inconsistent factual records and case-specific discretion are outside this model.
