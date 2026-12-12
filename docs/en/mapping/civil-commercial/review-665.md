## Company Law Art. 54 Recovery Order Among Several Creditors and Shareholders With Unmatured Capital Contributions

Corpus source: `corpus/company_law.md` (Art. 54); the model is `CnLaw/Semantics/CivilCommercial/Company/CompanyAcceleratedCapital.lean`. Computational verification of the current rule under one reading (29 public theorems); adds no `SEMANTIC_FAULTS` or amendment proposals.

| Statutory provision / verification purpose | Model symbols | Theorems |
|---|---|---|
| Art. 54: once the company's inability to pay due debts is established, creditors recover in the order they claim, against each shareholder's remaining unmatured subscribed capital; no amount is given before that fact is established | `claimRound`, `accelerate`, `art54Recoveries` | `claimRound_total`, `accelerate_total`, `art54Recoveries_iff`, `art54Recoveries_not_unable` |
| Each creditor recovers at most its due claim; total recovery equals the smaller of total claims and total claimable capital | `claimRound`, `accelerate` | `claimRound_le_need`, `claimRound_meets_need`, `accelerate_le_claim`, `accelerate_total` |
| Each shareholder is bound by its own unmatured subscribed capital: paid plus remaining claimable always equals the subscribed capital, and paid never exceeds it | `Holder`, `initHolders` | `claimRound_keeps_books`, `accelerate_keeps_books`, `art54Recoveries_paid_within_cap`, `accelerate_caps` |
| Total paid by shareholders equals total recovered by creditors; once claimable capital is exhausted, later creditors recover nothing and shareholders pay nothing more | `paidSum`, `remainingSum` | `accelerate_paid_sum`, `art54Recoveries_paid_equals_recovered`, `accelerate_exhausted` |
| First to claim prevails, and acceptance examples | `art54Outcome` | `priority_follows_claim_order`, `acceptance`, `acceptance_partial` |

**Scope boundaries:** Amounts are integers in fen. The company's inability to pay due debts is a fact found case by case; the model only receives whether it has been established and does not address when it may be established, including its relation to a ruling terminating enforcement proceedings. Direct payment by shareholders to creditors, several (not joint) liability capped at each shareholder's unmatured subscribed capital, and first-come-first-served priority are not stated in the text and await interpretation; this module implements only this reading. The comparison readings (payment into the company; pro-rata recovery), the split of one creditor's recovery across shareholders, liability after transfer of unmatured equity, and the temporal effect for facts before 1 July 2024 are outside this module.

The calculation assumes a given order. Priority involving third parties remains open to review.
