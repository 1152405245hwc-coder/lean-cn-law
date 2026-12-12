## Effect and compensation ceiling for unauthorized corporate guarantees

[Articles 7, 8, 9 and 17 of the Security Interpretation](../../../../corpus/civil_code_security_interp.md#L43-L109) (Fa Shi [2020] No. 28, effective 1 January 2021) correspond to `CnLaw.Semantics.UltraViresCorporateSurety`. The model is limited to guarantee contracts concluded by a legal representative acting beyond authority. Amounts are counted in fen. Articles 7 to 9 and Article 17 are verified as current rules. The denominator in Article 8(1), item (3) admits two readings. That is a matter awaiting interpretation, so both readings are modeled separately and no defect is registered.

**Whether the guarantee contract binds the company**

| Verified facts | Contract binds the company | Company's liability |
|---|---|---|
| Unlisted company, counterparty in good faith | Yes | Guarantee liability |
| Unlisted company, counterparty not in good faith | No | Assessed under Article 17, possibly zero |
| One of the three Article 8 cases applies; for a listed company only item (1) | Yes | Guarantee liability |
| Listed company, counterparty relied on the publicly disclosed resolution information | Yes | Guarantee liability |
| Listed company, counterparty did not rely on the publicly disclosed resolution information | No | Neither guarantee liability nor compensation liability |

- `art7_ordinary_good_faith_effective` and `art7_ordinary_bad_faith_ineffective` verify the two outcomes for unlisted companies. `art7_ordinary_bad_faith_cap` verifies the compensation ceiling when the counterparty is not in good faith.
- `art8_exception_makes_contract_effective` verifies the Article 8 exception. `art8_item23_unavailable_to_listed_company` verifies that items (2) and (3) do not apply to listed companies.
- `art9_disclosure_effective` and `art9_no_disclosure_no_liability` verify the two outcomes for listed companies.
- `not_ultra_vires_out_of_scope` verifies that the model returns `none`, rather than a default of zero, when the legal representative did not exceed authority.

**Compensation ceiling under Article 17**

| Conditions | Part the debtor cannot pay | Compensation ceiling |
|---|---|---|
| Main contract valid, creditor and guarantor both at fault | 100,000,000 fen | 50,000,000 fen |
| Same | 1 fen | 0 fen |
| Main contract valid, guarantor at fault, creditor not at fault | 100,000,000 fen | 100,000,000 fen |
| Main contract valid, creditor at fault, guarantor not at fault | 100,000,000 fen | 0 fen |
| Invalid main contract makes the guarantee contract invalid, guarantor at fault | 300 fen | 100 fen |
| Same | 200 fen | 66 fen |
| Invalid main contract makes the guarantee contract invalid, guarantor not at fault | 300 fen | 0 fen |

- `art17_caps_one_million_yuan` and `art17_caps_concrete` verify the amounts in the table. `art17_half_rounds_down` and `art17_third_rounds_down` verify that a ceiling which is not a whole number of fen is rounded down.
- `art17_cap_le_unpaid`, `art17_cap_monotone` and `art17_zero_unpaid_zero_cap` verify that the ceiling does not exceed the unpaid part, does not decrease when the unpaid part grows, and is zero when the unpaid part is zero.
- `art17_invalid_not_above_valid_both_at_fault` verifies that the ceiling for an invalid main contract is not higher than the ceiling for a valid main contract with both parties at fault.
- `art17_valid_caps_pairwise_distinct` verifies that the three fault combinations give three different ceilings when the unpaid part is at least 2 fen. `art17_one_fen_boundary` verifies that with 1 fen the both-at-fault ceiling rounds down to zero and equals the creditor-only ceiling.

**Two readings of the signing ratio in Article 8(1), item (3)**

The company guarantees shareholder A's debt. A holds 50%, B holds 30% and C holds 20%. A may not vote.

| Signing shareholders | Reading 1: A excluded from the denominator | Reading 2: all voting rights in the denominator |
|---|---|---|
| B and C | 100%, two thirds met | 50%, two thirds not met |
| B | 60%, two thirds not met | 30%, two thirds not met |

- Reading 1 matches the wording of Article 15(3) of the Company Law, which counts the voting rights held by the other shareholders attending the meeting. Reading 2 follows the literal text. Both are hypotheses pending review, modeled as `readingExcludingCandidate` and `readingTotalCandidate`.
- `art8_total_reading_implies_excluding_reading` verifies that whenever Reading 2 meets the threshold, Reading 1 also does.
- `art8_readings_disagree` verifies that the two readings differ when B and C both sign. `art8_no_conclusion_where_readings_differ` verifies that no single conclusion on whether the threshold is met can be drawn in that case.
- `art8_full_signature_conclusion` and `art8_minority_signature_conclusion` verify that a single conclusion exists where the two readings agree.
- `art15_majority_does_not_imply_two_thirds` and `art8_excluding_threshold_implies_art15_majority` verify that the majority threshold in Article 15(3) and the two-thirds threshold in Article 8(1), item (3) are different tests. A majority need not reach two thirds. The converse assumes full attendance of eligible shareholders, a positive denominator and the same assenting votes.

The model does not cover the factual finding of good faith, the validity of internal resolution procedures, the legal representative's liability to the company for losses caused by acting beyond authority, or the allocation of other liabilities when a guarantee contract is invalid. No adjudicated cases were searched, so the practical standing of the two readings needs review by a legal reader.

Check Article 8 exceptions first. The model addresses the authority defence only. Check validity of the main contract separately. Excluding controlled subsidiaries from Article 8(1)(2) and (3) is a model assumption. Other trading venues under Article 9(3) are outside scope. Both readings require positive eligible votes and signatures within that total.
