---

## Substantive validity, withdrawal and modification of wills

### Legal sources and module

- Civil Code of the People's Republic of China, Article 1142(1–2) and Article 1143(1–4), effective 1 January 2021.
- SPC Interpretation (I) on the Succession Book of the Civil Code, Fa Shi [2020] No. 23, Articles 26 and 28, effective 1 January 2021.
- Official texts: [Civil Code](https://www.court.gov.cn/zixun/xiangqing/233181.html), [Succession Interpretation I](https://www.court.gov.cn/zixun/xiangqing/282091.html).
- Corpus: `corpus/civil_code_succession.md`, `corpus/civil_code_succession_interp1.md`.
- Module: `CnLaw.Semantics.CivilCommercial.Succession.WillDisposition`.
- Namespace: `CnLaw.Semantics.WillDisposition`.

### Factual premises and rules

Article 1142(1) permits a testator to withdraw or modify their own
will. Express withdrawal and modification are independently
established exercises of that right, not mandatory actions.
Modification does not establish the validity of replacement terms.

Under Article 1142(2), a civil juristic act performed by the testator
after making the will and contrary to its contents is deemed to
withdraw only the relevant contents.

Each candidate act is assessed for actor, chronology, legal nature,
and inconsistency with the particular disposition.
Multiple acts may be assessed for one disposition.
The evidence concerning qualifying acts outside the supplied list
must also be provided.

Article 1143(1) and Interpretation I, Article 28, assess capacity
at the time of making the will. Subsequent acquisition of full
capacity does not cure original incapacity or limited capacity.
Subsequent loss of full capacity does not introduce that defect.

Article 1143(2) concerns genuine testamentary intention and wills
made under fraud or coercion. Fraud and coercion inputs establish
their connection with the making of the will, not merely unrelated
instances of such conduct.

Forgery under Article 1143(3) is a whole-will invalidity ground.
Tampering under paragraph 4 invalidates only the altered contents.
Interpretation I, Article 26, invalidates the relevant disposition
of state, collective or another person's property.

Each input item represents independently identifiable testamentary
contents. Mixed ownership must be separated externally into
identifiable portions; no ownership shares are calculated here.
Whole-will withdrawal or modification must be reflected in every
item covered by that established act.

### Theorem-by-theorem mapping

| Lean theorem | Legal meaning and proven conclusion |
|---|---|
| `either_yes_iff` | The disjunction of two potentially coexisting grounds is affirmative iff at least one ground is affirmative. |
| `either_no_iff` | The disjunction is negative iff both grounds are negative. |
| `both_yes_iff` | The conjunction of two necessary conditions is affirmative iff both conditions are affirmative. |
| `both_no_iff` | The conjunction is negative iff at least one necessary condition is negative. |
| `capacity_invalid_iff` | Article 1143(1) and Interpretation I, Article 28: the capacity ground is established iff capacity at execution was absent or limited. |
| `capacity_not_triggered_iff` | The capacity ground is negative iff the testator had full capacity when making the will. |
| `capacity_pending_iff` | The capacity ground is pending iff capacity at execution is unknown. |
| `later_capacity_independent` | Arbitrary changes in subsequent capacity leave the whole-will grounds unchanged. |
| `whole_invalid_iff` | Article 1143(1–3): whole-will invalidity is affirmative iff incapacity or limited capacity, lack of genuine intention, inducement by fraud, inducement by coercion, or forgery is established. |
| `whole_not_triggered_iff` | Whole-will invalidity is negative iff original capacity was full and all four remaining grounds are negative. |
| `foreign_property_iff` | Interpretation I, Article 26: the ownership-based ground is established iff the property belongs to the state, a collective or another person. |
| `property_not_triggered_iff` | The ownership-based ground is negative iff the property is established as the testator's own. |
| `property_pending_iff` | The ownership-based ground is pending iff ownership is unknown. |
| `contrary_withdrawal_iff` | Article 1142(2): deemed withdrawal by a candidate act is affirmative iff the testator performed a civil juristic act after making the will and that act contradicts the relevant contents. |
| `contrary_not_triggered_iff` | A candidate act does not trigger deemed withdrawal iff at least one of its four necessary conditions is negative. |
| `contrary_empty` | With no listed candidate acts, the evidence status concerning unlisted acts is retained. |
| `contrary_cons_yes_iff` | The aggregate is affirmative iff the current act or the aggregate of remaining acts is affirmative. |
| `contrary_cons_no_iff` | The aggregate is negative iff both the current act and the aggregate of remaining acts are negative. |
| `item_invalid_iff` | Article 1143(4) and Interpretation I, Article 26: item-level invalidity is affirmative iff the disposition concerns non-owned property or its contents were tampered with. |
| `item_not_triggered_iff` | Item-level invalidity is negative iff the property is the testator's own and the contents were not tampered with. |
| `withdrawal_iff` | Article 1142(1–2): withdrawal is affirmative iff express or deemed withdrawal is established. |
| `withdrawal_not_triggered_iff` | Withdrawal is negative iff both express and deemed withdrawal are negative. |
| `explicit_change_preserved` | Article 1142(1): the evidence status of express modification is preserved unchanged. |
| `change_independent` | Changing only the express modification finding does not alter withdrawal or item-level invalidity. |
| `combined_invalidity_iff` | Invalidity of the assessed disposition is affirmative iff whole-will or item-level invalidity is affirmative. |
| `combined_not_triggered_iff` | Invalidity of the assessed disposition is negative iff whole-will and item-level invalidity are both negative. |
| `whole_reasons_independent` | Arbitrary changes in item facts leave whole-will invalidity grounds unchanged. |
| `item_reasons_independent` | Arbitrary changes in whole-will facts leave item-level invalidity, withdrawal and modification grounds unchanged. |
| `unrelated_items_unchanged` | Replacing one item between arbitrary preceding and following sequences preserves the reports for both surrounding sequences. |
| `capacity_changes_examples` | Subsequent full capacity does not cure original incapacity or limited capacity; subsequent loss of full capacity introduces no capacity defect. |
| `missing_evidence_examples` | Unknown capacity, ownership or chronology remains pending; a negative actor finding excludes that candidate act; pending unlisted acts do not suppress an established qualifying act. |
| `contrary_negative_examples` | A negative actor, chronology, legal-nature or inconsistency finding independently excludes deemed withdrawal by that candidate act. |
| `three_items_isolated` | Item A is both tampered with and deemed withdrawn; item B remains unaffected; unknown ownership of item C remains pending. |
| `forgery_tampering_scope` | Forgery affects the whole will; tampering with one item creates no whole-will ground; an unaffected disposition triggers no invalidity ground in this model. |
| `coexisting_reasons_preserved` | A stress case with all grounds supplied as affirmative retains every ground, including concurrent invalidity and withdrawal. |
| `established_and_pending_preserved` | Established invalidity does not erase pending fraud or ownership findings. |
| `change_is_not_automatic_withdrawal` | Established express modification alone does not automatically produce withdrawal or invalidity. |

### Evidentiary and modelling boundaries

`Finding.yes`, `Finding.no` and `Finding.pending` represent
affirmative, established negative and unresolved findings.
Pending includes missing evidence and unresolved factual disputes.

An established independent ground is not blocked by another pending
ground, but every individual finding remains available in the report.
A negative necessary condition excludes the particular candidate act,
not other potentially qualifying acts.

`Report` preserves whole-will and item-level grounds separately.
Invalidity, withdrawal and modification do not overwrite one another.
The coexistence stress case tests information preservation; it does
not assert that every combination is factually compatible.

Absence of an invalidity trigger within this module is not a finding
that the will is valid.
Established withdrawal or modification does not establish compliance
with other substantive or formal requirements.

Excluded are ordering multiple wills under Article 1142(3), testamentary
formalities, mandatory reserved portions, succession eligibility,
ownership adjudication, burdens of proof and estate distribution.

The existing `Succession/Basic.lean` addresses the ordering problem
for conflicting wills bearing the same date.

This module formalizes a limited part of current law. It proposes
no legislative amendment and makes no finding of legislative defect
from these differences in legal consequences.
