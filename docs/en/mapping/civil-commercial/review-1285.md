## Acceptance-date split for actual builder claims against the employer

[Article 43 of the Interpretation I on construction contracts](../../../../corpus/construction_contract_interp1.md#L161-L165) (Fa Shi [2020] No. 25, effective 1 January 2021), paragraph 2, and [Articles 6 and 7 of Interpretation II](../../../../corpus/construction_contract_interp2.md#L25-L27) (Fa Shi [2026] No. 12, effective 30 June 2026) correspond to `CnLaw.Semantics.ConstructionActualBuilderClaim`. [Article 23(2) of Interpretation II](../../../../corpus/construction_contract_interp2.md#L83-L85) provides that first-instance construction contract cases newly accepted after the Interpretation took effect are governed by it. The model covers units and individuals that accepted a subcontracted or unlawfully sub-contracted project. Amounts are counted in fen. All entries are rule verification.

| Acceptance date of the first-instance case | Direct claim against the employer | Ceiling of the subrogation route |
|---|---|---|
| 29 June 2026 | The smaller of the due claim and the arrears | The smaller of the due claim and the arrears |
| 30 June 2026 | 0 | The smaller of the due claim and the arrears |

- `art43_conclusion_for_old_case` and `interp2_conclusion_for_new_case` verify that exactly one interpretation is eligible under each acceptance date. `regimes_disjoint` verifies that the two scopes do not overlap.
- `direct_cliff_concrete` verifies the amounts on 29 and 30 June 2026 for due claims of CNY 1,500,000 and CNY 600,000 where the arrears are CNY 1,000,000.
- The subrogation ceiling follows [Article 535(2) of the Civil Code](../../../../corpus/civil_code_contracts.md#L319-L321). It is limited to the creditor's due claim and by the amount the employer owes. `subrogation_cap_independent_of_acceptance_day` verifies that the ceiling does not change with the acceptance date.
- `zero_claim_zero_recovery` and `zero_owed_zero_recovery` verify that both routes yield zero when the due claim or the arrears is zero.

In a [press interview](https://www.court.gov.cn/zixun/xiangqing/504201.html) on Interpretation II, the head of the First Civil Division of the Supreme People's Court stated that Article 43 of Interpretation I and Article 6 of Interpretation II are inconsistent, and that under the effectiveness rule in Article 23, Article 43 no longer applies. The interview is not a judicial interpretation. The model relies on the text of the two interpretations. It does not cover claims by units or individuals borrowing qualifications, migrant workers' requests for advance or direct payment, multi-tier subcontracting, establishing the amount of the arrears, or the other requirements of subrogation.

For cases accepted from 2021, subrogation follows Article 44 of Interpretation I before 30 June 2026 and Article 7 of Interpretation II from that date. Check Civil Code Article 535 separately in both periods.
