# 法条与 Lean 4 声明映射：通用法定人数、多数表决与差额选举内核（`VotingThreshold`）

> 本分片由 `python scripts/sync_registry.py --sync-mapping` 自动汇总至 [`docs/legal-mapping.md`](../../legal-mapping.md)。

## 通用法律表决与差额选举内核（`CnLaw/Kernel/VotingThreshold.lean`）及跨三部门六专题桥接（`CnLaw/Semantics/Shared/StatutoryVoting.lean`）

与时间期间内核 [`CnLaw/Kernel/TimePeriod.lean`](../../../CnLaw/Kernel/TimePeriod.lean)（#1311）和精确有理数比例清偿内核 [`CnLaw/Kernel/Allocation.lean`](../../../CnLaw/Kernel/Allocation.lean)（#1322）并列，本专题落地第三块法域无关数学内核 [`CnLaw/Kernel/VotingThreshold.lean`](../../../CnLaw/Kernel/VotingThreshold.lean) 与跨三部门语义桥接 [`CnLaw/Semantics/Shared/StatutoryVoting.lean`](../../../CnLaw/Semantics/Shared/StatutoryVoting.lean)（**零修改既有模块公开签名**），全部定理均为纯 Lean 4.36.0 内核证明，零 `sorry`、零自定义公理、零全局 `maxRecDepth`。

### 一、法域无关内核原语（`CnLaw.VotingThreshold`）

| 内核能力 | 核心抽象与不变量 | Lean 公开定理（`CnLaw.VotingThreshold.*`） |
|---|---|---|
| **无截断交叉乘法比例门槛** | 区分含本数（`.atLeast`，`num * base ≤ den * count`，“以上/不少于”）与严格超半（`.strictlyMore`，`num * base < den * count`，“过半数/超过”）；预置 `strictHalf`、`atLeastHalf`、`atLeastQuarter`、`atLeastThird`、`atLeastTenth`、`atLeastTwoThirds`、`atLeastThreeQuarters`、`unanimity`；全称证明交叉乘法与精确最小整数票数 `minRequired` 等价、赞成票单调、分母缩减反单调、偶数对半 `k:k` 僵局及 `≥ 3/4 → ≥ 2/3 → > 1/2 → ≥ 1/2` 层级蕴含。 | `meets_iff_ge_minRequired`、`meets_monotone_count`、`meets_antitone_base`、`meets_requires_positive_count`、`even_split_deadlock_vs_inclusive_half`、`atLeast_dominates_atLeast`、`strictly_higher_atLeast_implies_strictlyMore`、`canonical_threshold_hierarchy` |
| **双阶段法定人数、全体/出席基数与回避扣减** | `Tally` 显式区分 `total`、`excluded`（关联回避/失权扣减）、`present`、`yes` 与 fail-closed `valid`；`VoteRule` 显式区分 `.totalEligible`（全体基数）与 `.presentEligible`（出席基数）以及绝对出席底线 `minPresent`；全称证明全体基数通过蕴含出席基数通过、同门槛全体通过蕴含出席达标、赞成票单调与分母扣减单调。 | `evaluateVote_approved_iff`、`evaluateVote_quorumNotMet_iff`、`evaluateVote_rejected_iff`、`evaluateVote_none_iff`、`totalBase_approval_implies_presentBase`、`sameThreshold_totalApproval_implies_quorum`、`evaluateVote_monotone_yes`、`evaluateVote_monotone_exclusion` |
| **双维度与多类别一致通过共识** | `evaluateDualVote`（双指标如人数+面积/债权额）与 `evaluateAllClasses`（多类别/多表决组全票通过，空列表与任一无效输入 fail-closed 返回 `none`）。 | `evaluateDualVote_approved_iff`、`evaluateAllClasses_approved_iff` |
| **差额选举比例区间自然数可解性** | 对任意差额比例区间 `[loNum/loDen, hiNum/hiDen]`，全称证成存在自然数差额当且仅当 `minExcess seats ≤ maxExcess seats`；**全称小名额无解定理**：凡 `loNum > 0`、`seats > 0` 且 `hiNum * seats < hiDen`，自然数域严格无解；附唯一解定理与小名额补齐 1 人修法补丁可解定理。 | `excess_satisfiedBy_iff_in_bounds`、`excess_solvable_iff`、`excess_unsat_when_upper_below_one`、`excess_unique_when_bounds_equal`、`excess_patched_solvable` |

### 二、跨三大部门六专题语义桥接（`CnLaw.Semantics.StatutoryVoting`）

| 部门法与规范依据 | 对接既有模块与核验结论 | Lean 公开声明与定理（`CnLaw.Semantics.StatutoryVoting.*`） |
|---|---|---|
| **民法商法**：《中华人民共和国民法典》（2020-05-28 通过，2021-01-01 施行）第 278 条（业主共同决定双参与+双同意门槛） | 对接 `OwnersVoting`：全称证成全部九类事项（普通 `> 1/2`、特别 `≥ 3/4`，双维度参与均 `≥ 2/3`）下 `OwnersVoting.numericalResult` 与 `evaluateDualVote` 的 `none` / `some true` / `some false` 严格等价。 | `measureToTally`、`ownersArt278Rule`、`ownersVoting_agrees_with_evaluateDualVote` |
| **民法商法**：《中华人民共和国公司法》（2023-12-29 修订，2024-07-01 施行）第 68、73、120、124、139 条（董事会表决与上市公司关联董事回避） | 对接 `CompanyLaw.BoardRecusal`：全称证成普通董事会 `ordinaryBoardVote` 与 `evaluateVote companyOrdinaryBoardRule` 四态一一等价；证成 `art139BoardVote` 与基于内核构建的 `evaluateArt139ListedRecusal` 五态完全等价（覆盖全体关联 `unrelatedTotal = 0` 与不足 3 人移交股东会 `.referToShareholders`，并与出席满 3 人但未过无关联半数 `.quorumNotMet` 严格区分）。 | `companyOrdinaryBoardRule`、`evaluateArt139ListedRecusal`、`ordinaryBoardVote_agrees_with_evaluateVote`、`art139BoardVote_eq_kernel` |
| **民法商法**：《中华人民共和国企业破产法》（2006-08-27 通过，2007-06-01 施行）第 62、64 条第 1 款、第 84 条第 2 款 | 对接 `Bankruptcy.Meeting` 与 `Bankruptcy.Basic`：全称证成第 62 条 `quarter` 与 `atLeastQuarter.meets` 一致，第 64 条同口径补丁 `art64PatchedPasses` 与 `strictHalf && atLeastHalf` 一致，第 84 条重整分组 `art84GroupPasses` 与 `strictHalf && atLeastTwoThirds` 一致。 | `bankruptcy_quarter_agrees_with_atLeastQuarter`、`bankruptcy_art64Patched_agrees_with_kernel`、`bankruptcy_art84Group_agrees_with_kernel` |
| **社会法**：《集体合同规定》（劳动和社会保障部令第 22 号，2004-01-20 公布，2004-05-01 施行）第 36 条第 2 款 | 对接 `CollectiveContractVote`：全称证成 `CollectiveContractVote.assess` 与 `evaluateVote collectiveContractArt36Rule`（全体 `≥ 2/3` 出席且全体 `≥ 1/2` 同意）严格等价。 | `collectiveContractArt36Rule`、`collectiveContractVote_agrees_with_evaluateVote` |
| **宪法及宪法相关法**：《中华人民共和国宪法》（2018-03-11 修正）第 64 条 + 《中华人民共和国全国人民代表大会议事规则》（2021-03-11 修正，2021-03-12 施行）第 4 条；《地方各级人民代表大会和地方各级人民政府组织法》（2022-03-11 修正，2022-03-12 施行）第 27 条第 1 款 × 第 29 条第 3 款；《中国人民解放军选举全国人民代表大会和县级以上地方各级人民代表大会代表的办法》（2021-04-29 修正，2021-04-30 施行）第 19 条第 2 款 | 均纳入《全国人大议事规则》第 4 条 `≥ 2/3` 代表出席门槛（不足 `2/3` 出席返回 `.quorumNotMet`），全称证成宪法修正案全体代表 `≥ 2/3` 通过严格蕴含普通法律全体代表 `> 1/2` 通过；对齐 `NationalZ3Discoveries`，直接由内核通用定理一步推导出地方组织法 `[1/10, 1/5]` 在 `1–4` 名无解、解放军选举办法 `[1/5, 1/2]` 在 `1` 名无解及 `2` 名唯一解（差额 1 名、候选人 3 名）。 | `constitutionAmendmentArt64Rule`、`npcOrdinaryStatuteArt64Rule`、`constitution_amendment_implies_ordinary_statute`、`localOrgArt27Band`、`plaElectionArt19Band`、`localOrgArt27_iff_band`、`plaElectionArt19_iff_band`、`localOrgArt27_small_seats_unsat_via_kernel`、`plaElectionArt19_one_unsat_and_two_unique_via_kernel`、`statutory_voting_concrete_regression` |
