---

## Farmers’ Professional Cooperatives Law · Attendance, additional votes and approval thresholds

[PRC Law on Farmers’ Professional Cooperatives](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_dcc36bd37f5d461d9a6b92618059b212.html), revised 2017-12-27, effective 2018-07-01 (`cn_03_021`), Arts. 22 and 30. Module `CnLaw.Semantics.CivilCommercial.Cooperative.MemberVoting`, theorem prefix `CnLaw.Semantics.Cooperative.MemberVoting`.

| Provision | Testable boundary | Theorems |
| --- | --- | --- |
| Art. 22(2) | If the charter permits, either a large contribution or substantial trade with the cooperative permits eligibility. If the contribution test fails and trade is unknown, eligibility remains unresolved. | `eligible_iff`, `trade_unsettled` |
| Art. 22(1)–(2) | Each member holds one basic vote. Additional votes are capped at 20% of all basic votes, rounded down. With 15 members, 3 qualify and 4 exceed the cap. | `cap_iff`, `last_extra` |
| Arts. 30 and 22 | Attendance counts people. Approval uses all voting rights. Suspend evaluation if the cap is exceeded or affirmative votes exceed the voting rights of those present. | `pass_iff`, `over_cap`, `impossible_votes` |
| Art. 30(1)–(2) | At least two thirds must attend. Ordinary matters require a strict majority. Charter amendments, merger, division, dissolution, forming or joining a union of cooperatives require at least two thirds of votes. Meeting the special threshold implies meeting the ordinary one under the same charter minimum. | `quorum_short`, `half_fails`, `special_implies_ordinary` |
| Art. 30(2) | Once statutory thresholds are met, an unknown charter minimum leaves the outcome open. A minimum one above actual support defeats approval. A lower minimum cannot relax statutory thresholds. | `unknown_charter`, `charter_floor` |

**Agenda scope.** Article 15, item 11 requires the charter to specify how additional voting rights are created, exercised and limited in scope. Use this tally only after verifying that all allocated additional votes may be exercised on this item. For example, if 15 members have 3 additional votes available for external investment decisions but excluded for charter amendments, only the former may use the 18-vote tally here. If the scope is restricted or unknown, leave the calculation open and do not substitute zero additional votes.

**Counterexamples.** All additional votes are authorized on each item below. With 15 members, 18 voting rights and 10 attendees, 9 affirmative votes are only half of all rights. If attendees hold all 3 additional votes, 12 votes for a charter amendment meet both statutory thresholds exactly. With 9 attendees, even 12 affirmative votes fail quorum. With 10 attendees, 11 votes meet only the ordinary statutory threshold.

**Scope.** Evaluate one item at a members’ meeting. Under that assumption, count all basic and allocated additional votes, including absentees and abstainers. Only attendees vote. Verify membership, individual eligibility, actual allocations, valid votes and matter classification separately. Convert the charter requirement to an integer minimum of affirmative votes. Use `some 0` for no higher requirement and `none` for an unknown minimum. Output `none` for inconsistent data, excess additional votes or missing evidence of a required minimum. With valid inputs, failure of a statutory threshold gives `some false` even if the charter minimum is unknown. Disclosure, proxy voting, delegates’ meetings and legal validity of resolutions require separate review.
