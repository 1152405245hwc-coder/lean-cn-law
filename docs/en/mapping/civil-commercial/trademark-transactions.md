---

## Trademark Law · Assignment and licensing of registered marks

The [2019 amendment](https://www.cnipa.gov.cn/art/2019/7/30/art_95_28179.html) took effect on 1 November 2019. The model covers transactions governed by this version. Article 87 of the [2026 revision](https://www.cnipa.gov.cn/art/2026/6/26/art_95_206942.html) sets 1 January 2027 as its effective date. That revision is outside scope. Registry ID `cn_03_002`. [Model and quotations](../../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/TrademarkTransactions.lean) in `CnLaw.Semantics.TrademarkTransactions`.

| Provision | Test and limits | Public theorems |
| --- | --- | --- |
| Article 42(1), (3) | Both an agreement and a joint application are required. Even with both, likely confusion or another adverse impact requires refusal, written notice to the applicant and reasons. Eliminating both grounds does not guarantee approval. | `formalities_iff`, `one_party_only`, `refusal_iff`, `complete_but_refused` |
| Article 42(2) | Check each other registered mark of the same registrant. A similar mark on the same goods or an identical or similar mark on similar goods must accompany the assignment. A different registrant falls outside this test. | `together_iff`, `similar_goods_same_mark`, `distinct_owner` |
| Article 42(4) | After approval the start date is the official announcement day, inclusive. A confirmed absence of an announcement differs from uncertain publication. | `acquisition_iff`, `approval_alone`, `notice_day` |
| Article 43(2), (3) | For licensed use on goods, check both the licensee’s name and the place of origin. An unrecorded licence cannot be asserted against a good-faith third party. If recordal or third-party status is uncertain, the other condition alone cannot establish the bar. | `labelling_iff`, `opposition_iff`, `unrecorded_pending`, `independent_checks` |

Article 42(2) tests only the stated combinations. Identity and similarity are external findings. Identity alone does not negate similarity. Article 31(2) of the [Implementing Regulations](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/zfjcs/art/2023/art_e2beefeebe194614ac6a1765d8e98fc8.html) separately pairs identical or similar goods with identical or similar marks and sets a correction procedure and consequences for missing the deadline. A negative finding on the statutory wording cannot establish permission to assign a mark separately. Article 69 of the Regulations separately governs recordal timing and materials.

Compare the assessment date and announcement date on the same calendar. Supply no comparison when the announcement has not occurred or the date is unknown. Continued title, quality assurance and supervision, filing formalities and contract validity require separate checks. The duty to record the licence does not depend on a good-faith third party. Absence of the statutory bar cannot establish enforceability.
