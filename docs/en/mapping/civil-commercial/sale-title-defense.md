---

## Sale title warranty and suspension of price payment (Civil Code Articles 612–614)

- Lean module: `CnLaw.Semantics.CivilCommercial.Contracts.SaleTitleDefense`
- Namespace: `CnLaw.Semantics.SaleTitleDefense`
- Law ID: `cn_03_001`
- Authority: Civil Code of the People's Republic of China,
  adopted on 28 May 2020 and effective from 1 January 2021.
- Official source:
  https://www.court.gov.cn/zixun/xiangqing/233181.html

### 1. Statutory basis

Article 612 imposes on the seller a warranty against
third-party rights affecting the delivered subject matter,
subject to exceptions provided by law.

Article 613 excludes that duty where the buyer knew or
ought to have known of the third-party right when
concluding the contract.

Article 614 permits suspension of the corresponding
price payment where the buyer has definite evidence
of the third-party right, unless the seller provides
appropriate security.

These statements are summaries, not official quotations
or authoritative translations.

### 2. Related judicial interpretations and scope

1. Supreme People's Court Interpretation on Issues
   Concerning the Application of Law in the Trial
   of Disputes over Sale Contracts, as amended in 2020,
   promulgated on 29 December 2020 and effective
   from 1 January 2021.

   https://cicc.court.gov.cn/html/1/218/62/84/12840.html

   Amending decision:
   https://www.court.gov.cn/zixun/xiangqing/282621.html

   This module has not established from that
   interpretation a uniform rule resolving the
   relationship between Articles 613 and 614,
   calculating the corresponding price, or quantifying
   appropriate security.

   No unverified statutory condition is added on
   that basis.

2. Article 19 of the Supreme People's Court
   Interpretation on Several Issues Concerning
   the Application of the General Provisions of
   the Contract Book of the Civil Code,
   Fa Shi [2023] No. 13, promulgated on 4 December 2023
   and effective from 5 December 2023.

   https://www.court.gov.cn/zixun/xiangqing/419382.html

   Lack of disposal authority does not automatically
   invalidate a contract. Contractual validity,
   termination, breach remedies and proprietary
   consequences require distinct assessments.

   This module does not derive these consequences
   automatically from title defects or reproduce
   the rules of good-faith acquisition.

### 3. Facts and monetary model

`TitleFacts` separately records, for the relevant
third-party right:

- an applicable statutory exception to the duty;
- actual knowledge when concluding the contract;
- constructive knowledge at the same time;
- whether delivery occurred;
- whether the relevant third-party right existed
  at delivery;
- subsequent awareness.

A statutory exception must be supported by an
applicable legal provision. An ordinary contractual
term does not automatically constitute such an exception.

Knowledge concerns the relevant third-party right,
not merely awareness of a general transactional risk.
Subsequent awareness cannot independently replace
knowledge at contracting.

`titleDuty` represents the specific combined duty
under Articles 612 and 613.

`titleBreach` represents breach of that specific duty
at delivery, rather than a complete damages claim.

`SuspensionFacts` independently records definite
evidence, appropriate security actually provided by
the seller, and three amounts in exact integer fen:

- `dueFen`: the currently payable and unpaid price;
- `correspondingFen`: the externally assessed
  corresponding price exposure;
- `requestedFen`: the proposed suspended payment.

The textual branch requires:

- definite evidence;
- absence of appropriate security provided by the seller;
- a strictly positive requested amount;
- an amount not exceeding the corresponding price;
- an amount not exceeding the currently payable
  and unpaid price.

Taking the smaller of the two monetary limits is
an arithmetic representation of the permitted payment
range, not a statutory valuation or security formula.

Evidentiary sufficiency, the underlying third-party right,
appropriateness of security and the corresponding price
remain externally assessed facts.

A promise of security is not automatically equivalent
to security actually provided and found appropriate.
The model does not require a final binding judgment
before the defense may be exercised.

### 4. Theorem mapping

All theorems below belong to
`CnLaw.Semantics.SaleTitleDefense`.

| Authority or verification purpose | Lean theorem | Verified proposition |
|---|---|---|
| Article 612 | `art612_delivery_breach` | Without contracting knowledge, delivery breach depends on the statutory exception, delivery and third-party right |
| Article 612 | `statutory_exception_flip` | Changing only the statutory exception changes the specific duty |
| Article 613 | `art613_knowledge_iff` | In the absence of a statutory exception, either actual or constructive contracting knowledge excludes the duty |
| Article 613 | `actual_knowledge_flip` | Isolates actual contracting knowledge |
| Article 613 | `constructive_knowledge_flip` | Isolates constructive contracting knowledge |
| Article 613 | `later_knowledge_irrelevant` | Subsequent awareness alone does not change the duty |
| Articles 612–613 | `no_breach_without_delivery_or_right` | No modeled delivery breach without delivery or the relevant third-party right at delivery |
| Article 614 | `art614_iff_cap` | Equivalence of the two monetary constraints and their smaller limit |
| Article 614 | `appropriate_security_flip` | Changing only appropriate security changes the textual defense |
| Article 614 | `exact_evidence_flip` | Changing only evidentiary sufficiency changes the textual defense |
| Article 614 | `corresponding_price_boundary` | One fen below, exactly at, and one fen above the corresponding-price boundary |
| Article 614 | `due_price_boundary` | One fen below, exactly at, and one fen above the currently payable-price boundary |
| Article 614 | `no_suspend_nonpositive` | Nonpositive price limits or requests cannot support positive suspension |
| Article 614 | `no_amount_cures_failed_gate` | Changing the amount cannot cure missing definite evidence or the presence of appropriate security |
| Nonvacuity | `ordinary_case_nonvacuous` | An ordinary witness satisfies the duty, delivery breach and textual defense |
| Interpretive review | `knowledge_only_interpretive_flip` | Both hypotheses agree ordinarily and disagree after changing only actual contracting knowledge |
| Interpretive review | `knowledge_interpretive_disagreement` | Common-domain disagreement concerning contracting knowledge |
| Interpretive review | `statutory_interpretive_disagreement` | Common-domain disagreement concerning a statutory duty exception |
| Interpretation status | `candidates_not_current` | Neither unverified candidate enters the current rule set |

### 5. Representative boundaries

All amounts are in integer fen.

| Due | Corresponding | Requested | Definite evidence | Appropriate security | Textual branch |
|---:|---:|---:|---|---|---|
| 500 | 300 | 299 | Yes | No | Permitted |
| 500 | 300 | 300 | Yes | No | Permitted |
| 500 | 300 | 301 | Yes | No | Not permitted |
| 200 | 300 | 199 | Yes | No | Permitted |
| 200 | 300 | 200 | Yes | No | Permitted |
| 200 | 300 | 201 | Yes | No | Not permitted |
| 500 | 300 | 200 | Yes | Yes | Not permitted |
| 500 | 300 | 200 | No | No | Not permitted |
| 1 | 1 | 1 | Yes | No | Permitted |
| 1 | 1 | 0 | Yes | No | No positive suspension |
| 0 | 300 | 1 | Yes | No | Not permitted |
| 500 | -1 | 1 | Yes | No | Invalid input; not permitted |

A negative result concerns only the modeled textual
branch. It does not exclude other defenses or claims.

### 6. Interpretive disagreement and legal review

Article 613 expressly refers to the duty in the
preceding article. Article 614 does not expressly
resolve whether that exemption also excludes the
payment defense.

Two unverified hypotheses are retained to avoid
silently introducing an additional statutory condition:

- `literalCandidate`: independently assesses
  the textual requirements of Article 614;
- `dutyLinkedCandidate`: additionally requires
  the combined title duty under Articles 612 and 613.

Both use the interpretation kernel, have status
`unverified`, and use authority category
`counterfactualOrDraft`.

They are analytical comparison hypotheses, not
interpretations issued by a competent authority.

Their common witness uses 500 fen currently payable,
300 fen of corresponding price, and 200 fen requested,
with definite evidence and without appropriate security.

Changing only actual contracting knowledge or
the statutory exception can produce opposite
outcomes between the two hypotheses.

Questions requiring legal review include:

- the relationship between the Article 613
  knowledge exemption and the Article 614 defense;
- whether an Article 612 statutory exception also
  excludes the Article 614 defense;
- whether partial security is appropriate and
  whether it excludes suspension only to the
  extent covered;
- assessment of corresponding price and
  evidentiary sufficiency;
- resumption of payment after security is provided
  and its relationship with other defenses.

These questions are not automatically legislative defects.

Review task:
https://github.com/orgs/lean-cn-law/projects/1/views/1?pane=issue&itemId=339692956



### 7. Verification limits

The model concerns the Civil Code version effective
from 1 January 2021 and does not resolve transitional
questions of temporal legal applicability.

It does not automatically establish invalidity,
proprietary transfer, termination, damages,
suspension of the entire price, or recovery of
payments already made.

All monetary values use exact integer fen.
Invalid monetary inputs cannot authorize positive
payment suspension.
