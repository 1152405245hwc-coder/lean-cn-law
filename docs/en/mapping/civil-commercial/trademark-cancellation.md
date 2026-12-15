## Trademark Law · Revocation applications, termination and invalidity

The [Trademark Law of the PRC](https://www.cnipa.gov.cn/art/2019/7/30/art_95_28179.html) (`cn_03_002`, fourth amendment effective 2019-11-01) is read with its [Implementing Regulations](https://www.cnipa.gov.cn/art/2014/4/29/art_525_145963.html) (effective 2014-05-01, pending key `trademark-implementation-2014`). The model covers domestic registrations governed by these versions. International registrations and the [revision effective 2027-01-01](https://www.cnipa.gov.cn/art/2026/6/26/art_3685_206934.html) are excluded.
The module and namespace are `CnLaw.Semantics.CivilCommercial.IntellectualProperty.TrademarkCancellation`.

Evaluate one approved item of goods per registration, allowing for partial revocation or invalidity under Regulation 68. Each question is separate. Evidence supporting an application does not itself establish a decision or the end of the exclusive right.

| Provision | Conditions and contrasting cases | Public theorems |
| --- | --- | --- |
| Art. 49(2), first sentence and Regulation 66(3) | Becoming the generic name of the goods independently supports an application. An early filing or a justified reason for non-use defeats only the non-use route. | `generic_independent`, `filing_too_early`, `with_just_cause` |
| Art. 49(2), first sentence | With generic status ruled out, filing open and no justification, two completed consecutive years of non-use fall short and three suffice. Unknown duration, or unresolved justification after three years, leaves the result open. | `nonuse_iff`, `unresolved_nonuse`, `just_cause_pending` |
| Art. 55(1) | Check review for the original decision and judicial action for the review decision. The applicable period must expire without the corresponding challenge. Expiry alone leaves an unknown challenge unresolved. | `unchallenged_iff`, `pending_challenge` |
| Art. 55(2) | With effective revocation covering the goods, publication on day 10 terminates the right on day 10. No publication gives a negative answer. Confirmed publication with an unknown date leaves timing open. | `terminated_iff`, `on_announcement`, `unpublished_vs_unknown` |
| Arts. 47(1) and 55(2) | Look back at day 9 within the original term. An effective declaration under Art. 44 or 45 deems the right never to have existed. In a different case revocation published on day 10 had no terminating effect on day 9. Both decisions leave goods outside their scope unaffected. | `before_announcement`, `outside_scope` |
| Art. 47(2)–(3) | Invalidity has no retroactive effect on an assignment or licence already performed before the declaration. If retaining the corresponding fee on that basis is manifestly unfair, full or partial repayment is required. Pending fairness evidence leaves the first conclusion intact. | `return_iff`, `fairness_independent` |

Three completed consecutive years satisfy the non-use duration. Regulation 66(3) independently requires filing after three full years from publication of registration. Assess each period externally under the applicable calendar rules, without converting years into a fixed day count. Regulations 65–67 govern evidence of generic status, use including licensed use, justification and procedure. Filing materials, examination and challenge deadlines and contested outcomes are outside the model.

Dates use a common order-preserving day index. Publication and date inputs must be consistent. A missing date means unknown. Effectiveness and scope of invalidity are case inputs. The contract branch examines one fee already paid. Partial performance, executed judgments or administrative decisions, repayment of infringement damages, compensation for bad faith and the fraction repayable require separate assessment.
