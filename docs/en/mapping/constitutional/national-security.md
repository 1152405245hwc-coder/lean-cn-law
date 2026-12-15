---

## National Security Law · Protection and relief for those supporting or assisting national security work

[National Security Law of the PRC, Chapter VI and Article 84](https://www.gjbmj.gov.cn/n1/2018/0601/c409088-30029401.html) (Presidential Order No. 29, adopted, promulgated and effective on 2015-07-01). Both paragraphs of Article 80 and Article 81 match the text in `lexifina/china-law@8cfb75cf` verbatim.
Module `CnLaw.Semantics.Constitutional.NationalSecurity.Assistance`, theorem prefix `CnLaw.Semantics.NationalSecurity`. Facts about a single event may be established, negated or undetermined. Assess the nature of the conduct and its causal link to each danger or harm separately.

| Provision | Rule and boundary | Theorems |
| --- | --- | --- |
| Art. 80(1) | Qualifying conduct by a citizen or organization is protected even before danger or loss arises. | `protected_iff` |
| Art. 80(2), first sentence | When the participant is safe, danger to a close relative alone suffices to request protection. Unresolved danger to the relative leaves the result open. | `request_iff`, `relative_controls` |
| Same sentence | Requests may go to public security organs or state security organs. An unresolved condition is distinct from a failed condition. | `targets_iff` |
| Art. 81 | Property loss triggers compensation. Injury or death triggers pensions and preferential treatment. Neither applies under this article if the conduct does not qualify. | `compensation_iff`, `relief_iff`, `unrelated_excluded` |
| Art. 81, both clauses | For a qualifying actor and act, property loss and injury can trigger both branches. With death established and property loss uncertain, only compensation remains open. | `separate_branches` |

Article 80(2) considers danger to individuals. The model neither infers a relationship between organizations and their personnel nor imports a definition of close relatives. The joint protection duty in the second sentence is outside scope. No prior request requirement follows. Article 81 reuses the actor and conduct test from Article 80(1) without requiring a protection decision. Recipients, rates and cumulative payment depend on separate state rules. Review should address injured personnel when an organization assists. No statutory defect is asserted.
