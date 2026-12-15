---

## Copyright Law · Terms for natural persons’ works and the transition for photographs

The [third amendment of the Copyright Law of the PRC](https://ipc.court.gov.cn/zh-cn/news/view-6244.html), adopted on 11 November 2020, took effect on 1 June 2021 under the [amending decision](https://www.ncac.gov.cn/xxfb/ywxx/202011/t20201112_47358.html). National entry `cn_03_004` corresponds to the [model and quotations](../../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/CopyrightTerm.lean) in `CnLaw.Semantics.CopyrightTerm`.

The inquiry concerns one right in a completed work by natural persons. Check the applicable version, work category and right first. The reference in Article 23(1) to Article 10(1), items 5 through 17, includes both endpoints. For the joint work as a whole, establish [coauthorship under Article 14](../../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/JointWork.lean) and the complete roster separately. Keep each author with uncertain survival or death year in the roster as `unknown`. The `Life` type records this evidence. The two lists `unlimitedRights` and `ordinaryRights` map the five `Right` categories to the precise wording in Articles 22 and 23(1), respectively.

| Provision | Scenario and boundary | Public theorems |
| --- | --- | --- |
| Art. 22 | Attribution, modification and integrity have unlimited terms, including for photographs. Publication falls outside these three. | `unlimited_iff`, `no_limit_for_three` |
| Art. 23(1) | For one author use that person’s status. For a joint work the ordinary term continues if any author is alive or within the relevant posthumous term. Expiry requires a nonempty roster and expiry for every author. | `one_author`, `any_in_term`, `all_expired` |
| Art. 23(1) | One living author suffices despite an unknown coauthor’s status. One death in 1975 with another author’s status unknown leaves the result pending in 2026. An empty roster is also inconclusive. | `living_suffices`, `missing_biography` |
| Art. 23(1) | For deaths in 1975 and 1970, the last death in 1975 controls. The statute ends the term on 31 December of the fiftieth year. This includes 31 December 2025 and excludes 1 January 2026, regardless of roster order or a tie for the latest year. | `last_death`, `following_year` |
| Art. 65 | For a photographer who died in 2010 the ordinary term covers 2026. A specified right that expired before 1 June 2021 receives no renewed protection. If the work is not a photograph or prior expiry has been ruled out, the ordinary term controls. | `photo_exception_iff`, `still_protected_iff`, `no_revival` |
| Art. 65 | For a photograph within the ordinary term, uncertain prior expiry leaves both the exception and final status pending. Once the ordinary term expires the exception no longer applies and the term has ended. | `old_term_unknown`, `already_expired` |

Use a verified date on or after 1 June 2021 and author information as of that day. The ordinary rule only compares calendar years because expiry falls at year end. Verify expiry strictly before 1 June 2021 independently under the previous law. The two outputs of `transition` record application of Article 65 and the resulting term status. Temporal applicability under Article 66 requires external review. Earlier infringement or breach, Article 23(2) and (3), unidentified authors, separate use of severable contributions, related rights, title and authority to exercise rights are outside scope.
