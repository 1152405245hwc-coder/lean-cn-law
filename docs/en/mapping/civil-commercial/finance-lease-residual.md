## Finance Lease: Surplus Refund and Reasonable Compensation

### Legal authorities

- [Civil Code of the People's Republic of China, official Supreme People's Court text](https://www.court.gov.cn/zixun/xiangqing/233181.html), adopted on 28 May 2020, effective from 1 January 2021, Article 758, paragraphs 1 and 2.
- [Corresponding repository corpus](../../../../corpus/civil_code_contracts.md#L1055-L1057).
- [Supreme People's Court Interpretation on Issues Concerning the Application of Law in the Trial of Finance Lease Contract Disputes, 2020 revision](https://cicc.court.gov.cn/html/1/380/385/12843.html), revision adopted on 23 December 2020, promulgated on 29 December 2020, effective from 1 January 2021, particularly Articles 11 and 12.
- [Lean model](../../../../CnLaw/Semantics/CivilCommercial/Contracts/FinanceLeaseResidual.lean).

Article 11 of the Interpretation concerns termination, recovery of leased property and the lessor's recoverable losses. Article 12 concerns valuation and valuation disputes. These provisions provide related normative context without conflating the lessor's damages claim with the lessee's surplus refund claim under Article 758(1).

### Modelled rules

Article 758(1) requires all of the following:

1. An agreement allocating ownership to the lessee upon expiry.
2. Payment of most of the rent by the lessee.
3. Inability to pay the remaining rent.
4. Termination by the lessor because of that inability.
5. Actual recovery of the leased property pursuant to that termination.
6. Recovered value strictly exceeding outstanding rent plus other applicable expenses.

The corresponding refund is modelled as the positive surplus:

    Refund = recovered value - outstanding rent - other expenses

The model returns `some amount` only when all requirements hold. Equality and values below the aggregate outstanding amount produce `none`, not an actual zero-value payment or extinction of other potential claims.

Article 758(2) independently concerns the lessor's entitlement to reasonable compensation. It requires agreed ownership by the lessor upon expiry, inability to return the property, and at least one established causal relationship involving damage, loss, accession or commingling.

The four causes are alternatives and may coexist. Mere occurrence of an event does not establish impossibility of return. No additional fault requirement is imposed.

### Factual and discretionary boundaries

Amounts are represented as exact nonnegative integer cents (fen). Outstanding rent, legally applicable other expenses and recovered value are externally established inputs. Missing monetary evidence must not be replaced by default zero values.

The model does not prescribe a numerical threshold for payment of most of the rent or a formula for reasonable compensation. These remain externally assessed legal matters rather than purported legislative defects.

A Boolean value of false means that the corresponding fact has not been established. It does not distinguish disproved facts from insufficient evidence.

An undetermined ownership agreement does not automatically establish ownership by the lessor.

The model establishes claim eligibility, not actual exercise of the claim, payment or transfer of title.

### Theorem mapping

All theorems below belong to `CnLaw.Semantics.FinanceLeaseResidual`.

| Theorem | Provision | Verified proposition |
| --- | --- | --- |
| `refund_some_iff` | Article 758(1) | A specified refund amount exists iff the claim requirements hold and the amount equals the positive surplus. |
| `refund_none_iff` | Article 758(1) | The result is none iff the requirements of this paragraph are not all established. |
| `refund_available_iff` | Article 758(1) | A refund amount exists iff all ownership, substantial-payment, inability, causal termination, actual recovery and strict monetary comparison requirements hold. |
| `refund_positive_and_balanced` | Article 758(1) | An established refund amount is strictly positive and, together with outstanding rent and other expenses, exactly equals recovered value. |
| `refund_at_or_below_debt` | Article 758(1) | No refund is established where recovered value does not exceed aggregate outstanding rent and expenses. |
| `refund_at_equality` | Article 758(1) | Equality between recovered value and aggregate outstanding rent and expenses does not trigger a refund. |
| `refund_one_cent_above` | Article 758(1) | With all nonmonetary requirements satisfied, a surplus of one cent establishes a refund claim of exactly one cent. |
| `refund_missing_gate` | Article 758(1) | A positive surplus alone is insufficient if any nonmonetary requirement is not established. |
| `compensation_iff` | Article 758(2) | Entitlement exists iff agreed ownership by the lessor, impossibility of return and at least one statutory causal relationship are established. |
| `compensation_each_cause` | Article 758(2) | Given agreed ownership by the lessor and impossibility of return, each of the four statutory causes independently suffices. |
| `compensation_return_not_impossible` | Article 758(2) | The claim is not established where impossibility of return has not been established. |
| `compensation_missing_cause` | Article 758(2) | Impossibility of return alone is insufficient where none of the four statutory causal relationships is established. |
| `compensation_wrong_owner` | Article 758(2) | The model does not establish this claim without agreed ownership by the lessor. |
| `compensation_amount_independent` | Article 758(2) | Arbitrary changes to outstanding rent, expenses and recovered value do not change eligibility for reasonable compensation. |
| `rights_disjoint` | Article 758(1) and (2) | Under the same determinate ownership agreement, establishment of the paragraph 1 refund claim excludes simultaneous establishment of the paragraph 2 compensation claim. |

### Boundary examples

All monetary amounts are integer cents.

| Outstanding rent | Other expenses | Recovered value | Refund |
| ---: | ---: | ---: | --- |
| 10000 | 500 | 10499 | none |
| 10000 | 500 | 10500 | none |
| 10000 | 500 | 10501 | some 1 |
| 10000 | 499 | 10500 | some 1 |

All nonmonetary requirements are assumed satisfied in this table.

Additional counterexamples independently remove established payment of most rent, inability to pay, causal termination, actual recovery and the required ownership agreement.

Paragraph 2 examples cover each statutory cause separately, concurrent causes, unestablished impossibility of return, missing causal relationships and incompatible ownership agreements.

### Exclusions

The model does not duplicate termination authority under Article 752, depreciation-based compensation under Article 756, default ownership under Article 757, nominal purchase prices under Article 759 or consequences of invalidity under Article 760.

It does not implement calculation of the lessor's damages under Article 11 of the Interpretation or the valuation and auction procedures under Article 12.

The precise scope of other expenses, quantum of reasonable compensation and any offsetting or coordination of distinct claims remain outside this model.
