# 法条与 Lean 4 声明映射：全国 300 部现行法律语义体检（部门 1–4）纯 Lean 4 证明

> 本分片由 `python scripts/sync_registry.py --sync-mapping` 自动汇总至 [`docs/legal-mapping.md`](../../legal-mapping.md)。

## 全国 300 部现行法律语义体检（宪法、宪法相关法、民法商法、行政法）纯 Lean 4 形式化证明（Part A）

面向全国 300 部现行法律语义体检报告第 1–4 部门（[`01_constitution.md`](../../../reports/national_300_semantic_audit/01_constitution.md)、[`02_constitutional_related.md`](../../../reports/national_300_semantic_audit/02_constitutional_related.md)、[`03_civil_commercial.md`](../../../reports/national_300_semantic_audit/03_civil_commercial.md)、[`04_administrative.md`](../../../reports/national_300_semantic_audit/04_administrative.md)，共计 **211 项**待复核候选，含 **67 项**高优先级疑似立法技术瑕疵及民商法尚未证成的 Z3 发现 `5ae7d687730c`），本专题新增 **3 个纯 Lean 4.36.0 证明模块**（共 **189 条**公开定理，零 `sorry`、零自定义公理、仅依赖标准逻辑公理）：新证成 **147 项**候选条目（其中覆盖全部未证高优先级条目 52/52，叠加既有 `NationalSweepDiscoveries.lean` / `NationalZ3Discoveries.lean` 交叉索引的 **15 项**，实现 67/67 高优先级 **100%** 机器证成），其余 **49 项**属开放纹理法学解释/政策裁量问题，如实记为 `doctrinal_review_only` 交由法学专家复核。[宪法与宪法相关法 Lean 模型](../../../CnLaw/Findings/NationalAudit/Constitutional.lean) · [民法商法 Lean 模型](../../../CnLaw/Findings/NationalAudit/CivilCommercial.lean) · [行政法 Lean 模型](../../../CnLaw/Findings/NationalAudit/Administrative.lean) · [机读证明索引](../../../results/national_300_semantic_audit/proof_index_part_a.json)

| 部门 | 候选总数 | 新证成候选 | 新证公开定理 | 既有交叉索引 | 纯法学复核 | Lean 证明模块 |
|---|---:|---:|---:|---:|---:|---|
| 宪法 | 1 | 1 | —（并入宪法相关法） | 0 | 0 | [`Constitutional.lean`](../../../CnLaw/Findings/NationalAudit/Constitutional.lean) |
| 宪法相关法 | 44 | 35 | 54（含宪法） | 4 | 5 | [`Constitutional.lean`](../../../CnLaw/Findings/NationalAudit/Constitutional.lean) |
| 民法商法 | 75 | 51 | 64 | 9 | 15 | [`CivilCommercial.lean`](../../../CnLaw/Findings/NationalAudit/CivilCommercial.lean) |
| 行政法 | 91 | 60 | 71 | 2 | 29 | [`Administrative.lean`](../../../CnLaw/Findings/NationalAudit/Administrative.lean) |

### 新证成候选与 Lean 公开定理对照表（共 147 项）

| 部门 | 候选 ID | 优先级 | 涉及法律与条款 | 核验结论摘要 | Lean 公开定理 |
|---|---|---|---|---|---|
| 宪法 | `352165f06786` | 标准 | 《宪法》第80条、第89条 | 证明第89条第(十六)项国务院部分地区紧急状态决定不在第80条国家主席宣布依据范围内，补齐宣布主体后全情形闭合。 | `constitution_art80_art89_partial_emergency_unproclaimed`、`constitution_art80_art89_patched_all_scopes_designated` |
| 宪法相关法 | `f9f590b43edd` | 高优先级 | 《监察法》第56条 | 证明复审逾期未决（无收到决定之日）时第56条复核入口对任意时刻均锁死，增补逾期径行复核补丁后解锁。 | `supervision_art56_overdue_locks_rereview`、`supervision_art56_patched_unblocks_on_timeout` |
| 宪法相关法 | `3d0aa6fc8d9e` | 高优先级 | 《监察法》第69条 | 证明国家监委无上一级监察机关致第69条申诉复查顶层空集，增补本级专门审查补丁后四级均闭合。 | `supervision_art69_national_no_superior_review`、`supervision_apex_patched_total` |
| 宪法相关法 | `26817f14d20f` | 高优先级 | 《缔结条约程序法》第2条、第8条、第9条 | 证明无须批准核准的“其他具有条约性质的文件”落入第2条范围却同时被第8、9条遗漏，补丁后覆盖。 | `treaty_art9_omits_other_treaty_nature_instrument`、`treaty_art9_patched_covers_other_treaty_nature` |
| 宪法相关法 | `5d2652dc1c46` | 高优先级 | 《全国人民代表大会常务委员会议事规则》第50条 | 证明议事规则第50条误将副总理、国务委员列入常委会决定任免公布范围，与宪法第62、67条权限分配冲突。 | `npcscRules_art50_conflicts_with_constitution_art62_art67`、`npcscRules_art50_patched_matches_constitution` |
| 宪法相关法 | `940fa33b7e37` | 高优先级 | 《城市居民委员会组织法》第23条、第24条、第26条、第28条 | 以归纳可达性严格证明全体居委会成员职务终止（0名在任）后第26条补选会议召集陷入永久死锁，街道办代行召集补丁恢复可达性。 | `urbanComm_art26_zero_incumbents_deadlock`、`urbanComm_art26_patched_recovers_from_zero` |
| 宪法相关法 | `b91653c2590a` | 高优先级 | 《监察法》第34条、第35条 | 证明国家监委直接办案时第34、35条“报上一级监察机关批准”从宽建议无适格批准主体，增补顶层自行审批补丁后闭合。 | `supervision_art34_art35_national_leniency_deadlock`、`supervision_apex_patched_total` |
| 宪法相关法 | `e56f3c2d7c7b` | 高优先级 | 《监察法》第54条 | 证明最高检办理监察移送案件时第54条不起诉报批与国家监委提请复议均无上一级检察院，补丁后四级均闭合。 | `supervision_art54_spp_both_channels_empty`、`supervision_art54_patched_total` |
| 宪法相关法 | `abe203794f8d` | 高优先级 | 《监察法》第56条 | 证明国家监委处理决定经复审后，第56条向上一级监察机关申请复核在顶层无受理机关，补丁后四级闭合。 | `supervision_art56_national_rereview_organ_empty`、`supervision_apex_patched_total` |
| 宪法相关法 | `dc529f08f406` | 高优先级 | 《立法法》第108条、第112条 | 证明全国人大常委会批准的自治条例撤销权依第108条专属全国人大，与第112条统一交常委会审议撤销直接冲突。 | `legislation_art112_autonomous_reg_authority_conflict`、`legislation_art112_patched_matches_art108` |
| 宪法相关法 | `474533b7890f` | 高优先级 | 《村民委员会组织法》第50条 | 证明第50条“自公布之日起施行”（2025-10-28）与修订施行日（2026-01-01）在65日过渡窗口内逐日冲突。 | `villagerOrg_art50_date_conflict_window`、`villagerOrg_art50_conflict_witness_day30` |
| 宪法相关法 | `ff5c394ed65d` | 高优先级 | 《立法法》第81条 | 证明第81条4个月期限仅约束“认为不抵触”分支，“认为抵触”作不批准决定对任意月数均无逾期约束，补丁后双分支均有期。 | `legislation_art81_inconsistent_no_deadline`、`legislation_art81_patched_bounds_both_branches` |
| 宪法相关法 | `9a37cbf1e3f2` | 标准 | 《中国人民解放军选举全国人民代表大会和县级以上地方各级人民代表大会代表的办法》第18条、第19条、第20条 | 证明军人代表大会选举候选人低于1/5最低差额（如2席2人）时既不落入直接投票也不落入预选分支，增补补提名分支后完备三分。 | `plaElection_art20_under_minimum_unhandled`、`plaElection_art20_witness_2seats_2cands`、`election_diffRatio_patched_exhaustive` |
| 宪法相关法 | `274cc6000831` | 标准 | 《公职人员政务处分法》第57条、第58条、第59条 | 证明事实清楚、适用法律正确但处分不当时第58条第(三)项应当变更与第59条应当维持同时触发，第59条增补“处分适当”后严格互斥。 | `disciplinary_art58_art59_simultaneous_modify_and_uphold`、`disciplinary_art58_art59_patched_disjoint` |
| 宪法相关法 | `46e71bf5dfa6` | 标准 | 《缔结条约程序法》第3条、第7条、第11条、第12条、第19条 | 证明重要多边条约依第11条“加入”归全国人大常委会决定，依第12条“接受”却一律归国务院决定，两者主体冲突。 | `treaty_art12_bypasses_npcsc_for_important_multilateral`、`treaty_art12_patched_matches_art11` |
| 宪法相关法 | `e8c0ab198138` | 标准 | 《集会游行示威法》第8条、第9条、第12条、第27条、第28条 | 证明触及第12条法定不许可且主管机关逾期不通知时，第9条视为许可与第12条禁止及第27条制止要件冲突，增设第12条例外后消除。 | `assembly_art9_art12_art27_prohibited_overdue_clash`、`assembly_art9_patched_respects_art12` |
| 宪法相关法 | `5f62715154e4` | 标准 | 《全国人民代表大会组织法》第36条 | 证明第36条第2、3款同时赋予专门委员会与全国人大常委会顾问任命权，且专门委员会无免职权。 | `npcOrg_art36_dual_appoint_and_removal_asymmetry` |
| 宪法相关法 | `3c0aba714772` | 标准 | 《全国人民代表大会和地方各级人民代表大会选举法》第45条 | 证明直接选举另行选举在均达1/3但票数相等（90票中30对30）及全体不足1/3时均无当选人。 | `election_art45_tie_above_one_third_no_winner`、`election_art45_all_below_one_third_no_winner` |
| 宪法相关法 | `4269737f1665` | 标准 | 《国家赔偿法》第28条、第30条 | 证明赔偿委员会逾期不作决定（无决定日期）时第30条申诉入口对任意时刻均无法开启。 | `stateComp_art28_art30_overdue_blocks_appeal` |
| 宪法相关法 | `84f1e7aeb942` | 标准 | 《地方各级人民代表大会和地方各级人民政府组织法》第27条 | 证明地方组织法第27条仅覆盖提名人数等于或超过差额数，严格遗漏少于法定差额数分支。 | `localOrg_art27_under_required_diff_unhandled` |
| 宪法相关法 | `b1a9a652cb13` | 标准 | 《地方各级人民代表大会和地方各级人民政府组织法》第51条、第55条 | 以归纳可达性证明常委会主任缺位时，第51条主任专属召集权导致第55条推选代理主任会议无法召集。 | `localOrg_art51_art55_chair_vacancy_deadlock` |
| 宪法相关法 | `c4beb5e6e154` | 标准 | 《地方各级人民代表大会和地方各级人民政府组织法》第71条 | 证明乡级既无本级人大常委会亦无第70条厅局委科组成职位，第71条未限县级以上致乡级不可履行，限定非乡级后恒可履行。 | `localOrg_art71_township_unsatisfiable`、`localOrg_art71_patched_always_satisfiable` |
| 宪法相关法 | `9d6b91b2a714` | 标准 | 《城市居民委员会组织法》第19条 | 以100选民5席6候选人票数[84,83,83,83,83,84]（总票500≤5×100）证明过半数候选人数可严格超席位，第19条缺排序规则。 | `urbanComm_art19_over_majority_exceeds_seats` |
| 宪法相关法 | `2bea14772f1d` | 标准 | 《城市居民委员会组织法》第35条、第36条、第38条、第40条、第42条、第43条、第45条、第47条 | 证明第47条扩及乡镇与林区垦区，但第35、38、40、43条审计/投诉/经费主体仅限市辖区与街道办事处。 | `urbanComm_art47_nonurban_organ_gap` |
| 宪法相关法 | `0f594a205803` | 标准 | 《戒严法》第21条、第27条、第31条 | 证明第31条非戒严状态下立即拘留不满足第21、27条戒严执勤人员与戒严期间前提，程序保障脱节。 | `martialLaw_art31_non_martial_detention_lacks_art27_safeguard` |
| 宪法相关法 | `bc6d115eef34` | 标准 | 《立法法》第107条、第108条、第110条、第111条、第112条、第118条 | 证明监察法规依第118条须备案，却同时被第109条30日期限及第108、110–112条审撤条款遗漏。 | `legislation_art118_supervision_reg_review_and_deadline_gap` |
| 宪法相关法 | `788f6ed86d42` | 标准 | 《中国人民解放军选举全国人民代表大会和县级以上地方各级人民代表大会代表的办法》第30条、第31条 | 以10票中各得3票（3×3<10）证明军人直接另行选举全体不足1/3门槛时无当选人且缺后续规则。 | `plaElection_art30_witness_10ballots_3votes_no_winner` |
| 宪法相关法 | `d5407a972567` | 标准 | 《全国人民代表大会和地方各级人民代表大会代表法》第39条 | 证明乡镇人大闭会期间既非会期又无常委会，第39条第4款“立即报告乡镇人大”无常设接收机关。 | `deputy_art39_township_recess_immediate_report_gap` |
| 宪法相关法 | `585d3bbcd547` | 标准 | 《全国人民代表大会和地方各级人民代表大会代表法》第46条 | 证明第46条第2款覆盖“各级人民政府”但统筹主体仅列“本级人大常委会”，乡镇层级无常委会且漏列主席团替代。 | `deputy_art46_township_lacks_standing_committee_coordinator` |
| 宪法相关法 | `cb8d64e5a08e` | 标准 | 《全国人民代表大会和地方各级人民代表大会选举法》第31条、第32条 | 证明选举法第32条间接选举10席仅提11人（5×11<6×10）时既不符合差额又不超上限，属三分遗漏。 | `plaElection_art20_under_minimum_unhandled`、`election_art32_witness_10seats_11cands`、`election_diffRatio_patched_exhaustive` |
| 宪法相关法 | `f8e658801235` | 标准 | 《全国人民代表大会和地方各级人民代表大会选举法》第35条 | 证明选举法第35条第1款禁止全部参加选举公民接受境外资助，第2款后果仅针对候选人，普通选民落空。 | `election_art35_voter_funding_sanction_gap` |
| 宪法相关法 | `4da2c258116a` | 标准 | 《监察法》第33条、第56条 | 证明监察法第33条限制出境覆盖非监察对象“相关人员”，但第56条复审复核仅限“监察对象”，存在主体救济缺口。 | `supervision_art33_art56_related_person_remedy_gap` |
| 宪法相关法 | `0da2e1624f3a` | 标准 | 《立法法》第91条、第95条 | 证明立法法第91条授权央行、审计署与直属机构制定规章，第95条决定程序却仅列部务会议/委员会会议。 | `legislation_art95_omits_non_ministry_meetings` |
| 宪法相关法 | `8fff04a70ce3` | 标准 | 《立法法》第110条、第113条 | 证明立法法第113条反馈义务仅覆盖第110条第2款“审查建议”，漏列第110条第1款国家机关“审查要求”。 | `legislation_art113_omits_art110_para1_request` |
| 宪法相关法 | `bd55854f9038` | 标准 | 《缔结条约程序法》第2条、第5条、第6条、第8条 | 证明第8条要求核准的“其他具有条约性质的文件”被第5、6条签署前决定与代表委派程序遗漏。 | `treaty_art5_art6_omits_other_treaty_nature_requiring_art8` |
| 宪法相关法 | `6a27ed37a8e2` | 标准 | 《领海及毗连区法》第14条 | 证明仅小艇进入毗连区而母船在区外时，第14条首句允许启动紧追但次句不触发第13条事由限制，补丁后闭合。 | `territorialSea_art14_boat_only_bypasses_art13_restriction`、`territorialSea_art14_patched_closes_boat_gap` |
| 民法商法 | `b8a6905e8415` | 高优先级 | 《拍卖法》第64条 | 证明拍卖法第64条委托人参与竞买罚款仅按成交价30%计算，未成交（成交价为0）时罚款上限归零。 | `auction_art64_unsold_fine_collapses_zero` |
| 民法商法 | `e9b92f1eaad2` | 高优先级 | 《海商法》第57条、第58条 | 证明海商法第58条复合损害整体转用第57条件重限额，1件0.5kg运费1000 SDR时总限额反由1000 SDR降至666.67 SDR，并给出精确充要条件与单调补丁。 | `maritime_art58_compound_inversion_witness`、`maritime_art58_inversion_iff`、`maritime_art58_patched_never_below_delay` |
| 民法商法 | `454e82e54474` | 高优先级 | 《证券法》第210条 | 【同时证成 Z3 发现 5ae7d687730c】证明证券法第210条第1款零违法所得最高罚50万元、1元违法所得最高仅罚10元，(0元, 5万元)全区间倒挂，补丁后全区间单调。 | `securities_art210_one_yuan_inversion_witness`、`securities_art210_inversion_band`、`securities_art210_patched_monotone` |
| 民法商法 | `8916b4aad393` | 高优先级 | 《票据法》第107条 | 证明票据法第107条期限计算仍指向2021年1月1日已废止的《民法通则》，构成跨法失效引用。 | `negotiable_art107_and_ruralLand_art32_repealed_refs` |
| 民法商法 | `db18654231f3` | 高优先级 | 《企业破产法》第93条 | 用精确交叉乘法证明企业破产法第93条第3款适用于全体同顺位债权人时，任意清偿比例不等即陷入双向死锁；改为低比例先受偿后恒可推进。 | `bankruptcy_art93_bidirectional_deadlock`、`bankruptcy_art93_witness_20pct_vs_0pct`、`bankruptcy_art93_patched_always_progresses` |
| 民法商法 | `9f722164421b` | 高优先级 | 《公司法》第256条 | 证明公司法第256条将虚假记载列为独立应罚行为，但5%–10%罚款基数仅绑定隐匿或提前分配金额，单纯虚假记载罚款上下限均归零。 | `company_art256_pure_false_record_zero_fine` |
| 民法商法 | `427da2cbf41c` | 高优先级 | 《拍卖法》第63条 | 证明拍卖法第63条拍卖人自卖自拍唯一罚则是没收拍卖所得，未达保留价依第50条流拍时没收额归零。 | `auction_art63_below_reserve_zero_confiscation` |
| 民法商法 | `7530a1da3564` | 高优先级 | 《民法典》第220条 | 证明民法典第220条15日异议登记维持仅认起诉，存在有效仲裁协议排除法院管辖时必然失权；增补申请仲裁分支后保全维持。 | `civilCode_art220_arbitration_clause_deadlock`、`civilCode_art220_patched_preserves_on_arbitration` |
| 民法商法 | `c1a1cdebe6a9` | 高优先级 | 《海商法》第226条 | 证明海商法第226条将“仍不能避免对生态环境造成损害”设为统一免责要件，致纯财产油污损害永不能适用战争等免责事由。 | `maritime_art226_pure_property_damage_never_exempt`、`maritime_art226_patched_exempts_unavoidable_property_loss` |
| 民法商法 | `4ec24114cbd0` | 高优先级 | 《海商法》第226条 | 证明在法定免责事由与正额财产损失下，成功避免生态损害须全额赔偿而未避免生态损害反全额免责，形成严格责任倒挂。 | `maritime_art226_preventing_eco_damage_inverts_liability`、`maritime_art226_patched_exempts_unavoidable_property_loss` |
| 民法商法 | `40e3970903e9` | 高优先级 | 《证券投资基金法》第119条 | 证明证券投资基金法第119条第2款（50万分界）在[50万, 100万)全区间上下限均严格反超更重的第1款（100万分界），补丁后全称保序。 | `fundLaw_art119_600k_double_inversion_witness`、`fundLaw_art119_inversion_band`、`fundLaw_art119_patched_order_preserving` |
| 民法商法 | `ea2f4e9bf090` | 高优先级 | 《农村土地承包法》第32条 | 证明农村土地承包法第32条仍援引2021年1月1日已废止的《继承法》，构成失效引用。 | `negotiable_art107_and_ruralLand_art32_repealed_refs` |
| 民法商法 | `fb163c0d6415` | 高优先级 | 《农村集体经济组织法》第40条、第42条 | 证明农村集体经济组织法第40条允许不量化份额（总份额为0）与第42条强制按量化份额分配断裂。 | `ruralCollective_art40_art42_unquantified_no_denominator` |
| 民法商法 | `ca75a9afa105` | 高优先级 | 《农村集体经济组织法》第60条 | 证明完全民事行为能力成员总数不足10人时第60条“十名以上”前置请求在自然数域严格无解，按 min 10 total 修补后恒可满足。 | `ruralCollective_art60_small_org_unsat`、`ruralCollective_art60_patched_always_satisfiable` |
| 民法商法 | `a4e3eeba51a7` | 高优先级 | 《证券法》第42条 | 证明交易终止致文件永不公开（disclosedAt = none）时，证券法第42条第2款对任意后续时刻均禁止买卖，增设终止后5日终点后解除。 | `securities_art42_undisclosed_permanent_lockup`、`securities_art42_patched_ends_after_termination` |
| 民法商法 | `2a6a3596f15f` | 标准 | 《公司法》第15条、第23条 | 证明一人公司唯一股东依第15条回避后其他股东表决权总数为0，严格过半数（2*yes > 0 且 yes ≤ 0）无自然数解。 | `company_art15_one_person_llc_guarantee_unsat` |
| 民法商法 | `01c74559f48c` | 标准 | 《公司法》第178条 | 证明公司法第178条缓刑禁任期字面锚定“缓刑考验期满之日起未逾二年”，考验期内本身评估为不禁任。 | `company_art178_probation_period_gap` |
| 民法商法 | `23513c342968` | 标准 | 《民法典》第1121条 | 证明数人均无其他继承人时民法典第1121条首句“推定没有其他继承人的人先死亡”破坏严格先序的非对称性。 | `civilCode_art1121_both_no_other_heirs_not_asymmetric` |
| 民法商法 | `c6d904603bf8` | 标准 | 《海商法》第115条、第116条、第118条、第123条 | 证明海商法第123条多人被诉总限额未排除第116条故意情形，50万SDR故意致损被字面压回17.5万SDR。 | `maritime_art123_caps_intentional_loss_below_art116` |
| 民法商法 | `f9e641bd76d4` | 标准 | 《证券法》第24条 | 证明证券法第24条对(已发行, 已上市, 非欺诈)注册瑕疵组合在两款分支中均无覆盖。 | `securities_art24_omits_listed_non_fraudulent_defect` |
| 民法商法 | `479bbfebae89` | 标准 | 《民法典》第262条、第264条、第265条 | 证明民法典第262、264条承认村民小组代表权与公开义务，但第265条决议撤销权清单遗漏村民小组。 | `civilCode_art265_omits_villagers_group` |
| 民法商法 | `edf019f848e9` | 标准 | 《企业破产法》第117条 | 证明对同时附生效与解除条件债权，破产法第117条第2款两互斥分配指令当且仅当两条件同真或同假时同时触发。 | `bankruptcy_art117_dual_condition_conflict_iff` |
| 民法商法 | `89b85b0bb3f4` | 标准 | 《保险法》第37条 | 证明保险法第37条在(已达复效协议, 未补交保费)状态下既不复效又不满足“未达成协议”解除条件。 | `insurance_art37_agreed_unpaid_stuck_state` |
| 民法商法 | `0626dec49189` | 标准 | 《保险法》第37条 | 证明保险法第37条将复效拆为达成协议与补费两要件，而满二年解除权仅系于未达成协议，致已协议未补费状态悬空。 | `insurance_art37_agreed_unpaid_stuck_state` |
| 民法商法 | `09e7fbb90618` | 标准 | 《保险法》第82条 | 证明保险法第82条仍静态援引旧公司法第146条，而2023年公司法第146条已变为类别股表决、原任职禁令移至第178条。 | `insurance_art82_stale_company_art146_ref` |
| 民法商法 | `172b0dcf4a85` | 标准 | 《公司法》第52条 | 证明公司法第52条失权“发出生效”与异议“接到起算”在送达空窗期及未送达时致股权已失而异议期未开启。 | `company_art52_dispatch_receipt_gap`、`company_art52_unreceived_never_opens_objection` |
| 民法商法 | `ef6b4677ad17` | 标准 | 《公司法》第139条、第153条 | 以精确离散人数定理证明：关联董事数r满足3*r>n（如9名董事4名回避、余5≥3人）时，即便全体无关联董事赞成亦无法满足第153条全体2/3票数。 | `company_art139_art153_recusal_blocks_two_thirds`、`company_art139_art153_witness_9directors_4recused` |
| 民法商法 | `ce9a3f595323` | 标准 | 《农村集体经济组织法》第22条、第27条、第29条 | 以归纳可达性证明新设农村集体经济组织在无理事会初始状态下，第22、27、29条形成召集与选举的循环依赖死锁。 | `ruralCollective_art22_bootstrap_deadlock` |
| 民法商法 | `8c6028280338` | 标准 | 《农民专业合作社法》第41条、第44条 | 证明全体成员交易量为0且存在正额非成员交易可分配盈余时，按成员交易量返还额恒为0，严格违反第44条不低于60%下限。 | `coop_art44_zero_member_volume_violates_60pct_floor` |
| 民法商法 | `2668da0ee101` | 标准 | 《合伙企业法》第29条、第30条 | 证明二人普通合伙发生争议（yes+no=2 且双方各≥1）时，第30条过半数规则（2*v>2）致赞成与反对双方均无法通过。 | `partnership_art29_art30_two_partner_dispute_deadlock` |
| 民法商法 | `74dbe717045e` | 标准 | 《招标投标法》第48条、第58条 | 证明招投标法第48条禁止四类违规分包，第58条无效处罚清单仅列主体关键工作与再分包两类，漏列未经同意与无资质两支。 | `bidding_art48_art58_subcontract_sanction_gap` |
| 民法商法 | `9761e68739d0` | 标准 | 《民法典》第49条、第51条 | 证明被宣告死亡人本人再婚而原配偶未再婚且未拒绝时，民法典第49条维持新婚与第51条自动恢复原婚字面并存。 | `civilCode_art49_art51_bigamy_clash` |
| 民法商法 | `8aec866968cd` | 标准 | 《民法典》第768条 | 以精确交叉乘法证明兼有保理融资款与服务报酬时（甲100/20、乙100/0），三种自然比例口径（100/200、20/20、120/220）两两严格不等。 | `civilCode_art768_three_denominators_pairwise_distinct` |
| 民法商法 | `b250192e1269` | 标准 | 《民法典》第1079条、第1081条 | 证明现役军人被宣告失踪且无重大过错、无法表意同意时，民法典第1079条第4款应当准予离婚与第1081条须经同意直接冲突。 | `civilCode_art1079_art1081_missing_military_clash` |
| 民法商法 | `39330c961b8b` | 标准 | 《海商法》第109条、第117条 | 证明自带行李于离船后交还前受损（tDisembark < tDamage ≤ tNotice）时，第117条“离船前或离船时通知”严格早于损害发生。 | `maritime_art117_notice_deadline_before_damage` |
| 民法商法 | `c26304359f8d` | 标准 | 《海商法》第189条、第190条、第192条 | 以精确整数算术证明海商法第190条未设获救价值非负下限时，货值-30致船东分摊45>总报酬30、货方分摊-15<0；截断为非负后分摊恒不超总报酬。 | `maritime_art190_art192_negative_salved_value_distortion`、`maritime_art190_patched_share_bounded` |
| 民法商法 | `e9fd2d7df140` | 标准 | 《海商法》第250条 | 证明双方均知标的订约前已全损时，海商法第250条保险人有权收保费与被保险人有权退保费两句同时满足。 | `maritime_art250_mutual_knowledge_total_loss_clash` |
| 民法商法 | `254894fcce42` | 标准 | 《海商法》第276条、第282条 | 证明不足额保险接受委付时（0<保额<保价），第276条100%权利移转严格大于第282条按比例取得（例：100 vs 60、400 vs 200）。 | `maritime_art276_art282_underinsurance_divergence_witness`、`maritime_art276_art282_strict_divergence_universal` |
| 民法商法 | `c0892530751c` | 标准 | 《票据法》第40条、第61条、第63条 | 证明见票后定期付款汇票因付款人逃匿致不能提示承兑时，第61条赋予追索权与第40条未按期提示失权直接冲突。 | `negotiable_art40_art61_absconded_drawee_clash` |
| 民法商法 | `684da268f1b4` | 标准 | 《证券投资基金法》第81条、第88条 | 证明非公开基金依第88条约定不设托管人时，不满足第81条强制三方清算组组成要件。 | `fundLaw_art81_art88_no_custodian_blocks_liquidation_group` |
| 民法商法 | `eb224ccede3e` | 标准 | 《信托法》第43条、第46条、第50条、第53条 | 证明初始合规信托[0,1]经另一受益人1放弃后依第46条转归受托人0，直接破坏第43条“受托人不得为唯一受益人”不变式。 | `trust_art43_art46_renunciation_violates_invariant` |
| 民法商法 | `7762c6e95365` | 标准 | 《公司法》第42条、第52条 | 证明一人公司唯一股东失权后剩余股东数为0，第52条“其他股东”兜底主体为空且减资注销后不满足第42条至少1名股东要件。 | `company_art52_one_person_llc_no_other_shareholders` |
| 民法商法 | `5da430fce295` | 标准 | 《公司法》第144条、第146条 | 证明第144条第(二)项未排除每股0票类别股时，总表决权恒为0，任何正赞成票（yes>0 且 yes≤0）均无解。 | `company_art144_art146_zero_vote_class_shares_unsat` |
| 民法商法 | `33e333df86a5` | 标准 | 《农村集体经济组织法》第22条、第26条、第28条 | 证明第28条未排除成员代表大会选举理事会，但第22条登记前置要件仅列成员大会选举。 | `ruralCollective_art22_art28_assembly_mismatch` |
| 民法商法 | `317e381f59d2` | 标准 | 《民法典》第85条、第89条、第91条、第94条 | 证明民法典第85、94条分别覆盖营利法人与捐助法人决议撤销权，漏列社会团体法人与事业单位法人。 | `civilCode_art85_art94_omit_association_and_institution` |
| 民法商法 | `1300da42a1e1` | 标准 | 《民法典》第560条 | 证明民法典第560条法定抵充规则仅在至少一项债务到期时触发，两项债务均未到期分支无覆盖。 | `civilCode_art560_all_unmatured_unhandled` |
| 民法商法 | `55a1044253f2` | 标准 | 《民法典》第768条 | 证明两份保理登记时间戳完全相同时，民法典第768条严格先后判断与无登记比例分支均不触发，顺位落入未定态。 | `civilCode_art768_simultaneous_registration_undetermined` |
| 民法商法 | `6ea6be239030` | 标准 | 《海商法》第261条 | 证明保证违约后保险人仅加费不解除（terminationNoticeAt = none）时，海商法第261条第3款除外期间对任意后续事故均无终点。 | `maritime_art261_surcharge_without_termination_unbounded_exclusion` |
| 民法商法 | `f7cb471dd706` | 标准 | 《海商法》第276条、第282条 | 证明不足额保险（保价1000万、保额500万、残骸400万）接受委付时第276条400万与第282条200万严格分歧，且对全部不足额情形普遍成立。 | `maritime_art276_art282_underinsurance_divergence_witness`、`maritime_art276_art282_strict_divergence_universal` |
| 民法商法 | `ab21828de6de` | 标准 | 《电子签名法》第12条 | 证明电子签名法第12条对无主营业地主体统一指向“经常居住地”，但该属性仅自然人具备、法人缺失。 | `eSignature_art12_legal_person_no_habitual_residence` |
| 民法商法 | `218aea2c57c7` | 标准 | 《票据法》第8条 | 证明票据金额仅写大写或仅写数码时既不满足第8条双重记载合规要件，又不触发“二者不一致无效”分支。 | `negotiable_art8_single_format_unhandled` |
| 行政法 | `4aa2037341bc` | 高优先级 | 《公务员法》第107条 | 证明公务员法第107条对接收单位罚款仅按离职个人违法所得1–5倍计算，个人无所得时罚款归零，增设定额下限补丁后恒为正。 | `civilServant_art107_zero_personal_gain_collapses_employer_fine`、`civilServant_art107_patched_positive_floor` |
| 行政法 | `8e4fe227e627` | 高优先级 | 《出境入境管理法》第60条、第61条、第63条 | 证明出境入境管理法第60条以“查清国籍身份之日”起算使60日上限在未查清或延迟查清时被严格突破，改为自拘留起算补丁后受60日硬上限约束。 | `exitEntry_art60_unidentified_defeats_60day_cap`、`exitEntry_art60_delayed_ascertainment_exceeds_60days`、`exitEntry_art60_patched_enforces_absolute_cap` |
| 行政法 | `244d3d66716a` | 高优先级 | 《治安管理处罚法》第27条 | 证明2025年治安管理处罚法第27条“情节较重”仅处拘留未并处罚款（罚款上限0元），对全部违法所得严格低于一般档下限（100万元案由100万–500万降至0）。 | `security_art27_aggravated_fine_inverts_for_all_gains`、`security_art27_one_million_witness`、`security_art27_patched_preserves_monetary_order` |
| 行政法 | `dd4a0191ca6a` | 高优先级 | 《行政复议法》第39条、第41条 | 证明行政复议法第41条第(五)项满60日终止仅列第39条第1、2、4项，漏列第3项“下落不明”致对任意天数均无法终止。 | `recon_art41_omits_item3_missing_for_all_days`、`recon_art41_patched_terminates_all_grounds` |
| 行政法 | `b1f6c33e8fca` | 高优先级 | 《人民警察法》第2条、第18条 | 证明人民警察法第2、18条仍列2013年已废止的劳动教养管理机关人民警察，属失效制度引用。 | `policeLaw_art2_art18_lists_abolished_rtl_branch` |
| 行政法 | `863abda24d76` | 高优先级 | 《核安全法》第27条、第28条 | 证明核安全法第27、28条在设计寿期<5年（如3年）时，届满前5年延期申请截止日严格早于许可证生效日。 | `nuclear_art28_short_design_life_deadline_before_start`、`nuclear_art28_3year_witness` |
| 行政法 | `5b2a714e0a57` | 高优先级 | 《公共文化服务保障法》第62条 | 证明公共文化服务保障法第62条在4,999元至5,001元间，强制罚款下限由0元跃升至10,002元并直接超过低档10,000元上限。 | `publicCulture_art62_floor_cliff_4999_to_5001` |
| 行政法 | `d60755110c4a` | 高优先级 | 《户口登记条例》第4条 | 证明户口登记条例第4条在农村合作社废止后致非合作社农村户字面一律不发户口簿，补丁后全覆盖。 | `hukou_art4_post_cooperative_rural_household_denied_booklet`、`hukou_art4_patched_covers_all_households` |
| 行政法 | `61ef340a68b7` | 高优先级 | 《教育法》第77条 | 证明教育法第77条第4款组织顶替者禁考0年严格轻于第3款串通出借身份者（1–3年）与第2款直接顶替者（2–5年），补丁后恢复轻重顺序。 | `education_art77_organizer_lighter_than_lender`、`education_art77_patched_organizer_at_least_lender` |
| 行政法 | `eca9ced0b90d` | 高优先级 | 《核安全法》第79条、第90条、第93条 | 证明核安全法第93条将营运单位限定为“申请或持有许可证”，致从未申请的无证建造运行者逃逸第79条罚则。 | `nuclear_art93_never_applied_unlicensed_escapes_art79` |
| 行政法 | `0ba52fae25ed` | 高优先级 | 《测绘法》第65条 | 证明测绘法第65条对无测绘资质保管利用单位泄露国家秘密强制并处资质罚不可执行，且罚款0元反低于未登记20万元上限。 | `surveying_art65_unlicensed_leak_unexecutable_and_inverted` |
| 行政法 | `69c52abac8a7` | 高优先级 | 《海警法》第43条 | 证明中国海警局作为最高海警机构无上一级，直接办案时第43条指定居所监视居住报批主体为空。 | `coastGuard_art43_national_apex_approval_empty` |
| 行政法 | `d5bd7d3c5737` | 高优先级 | 《现役军官法》第45条、第47条 | 证明排级军官服役5年（低于第43条8年）且遇编制员额限制（第47条第3项、不在第45条例外内）时同时触发禁退与应退。 | `activeDutyOfficer_art45_art47_direct_deontic_conflict` |
| 行政法 | `77743d706c5e` | 高优先级 | 《现役军官法》第54条 | 证明2000年公布的现役军官法第54条仍写1989年1月1日施行，在1989–1999年形成12年溯及力冲突窗口。 | `activeDutyOfficer_art54_1989_vs_2000_conflict` |
| 行政法 | `691d587c7330` | 高优先级 | 《药品管理法》第117条 | 证明药品管理法第117条第2款中药饮片（尚不影响安全性/有效性）50万上限在零售货值<2.5万元全区间严格高于第1款一般劣药（9000元上限20万），补丁后消除。 | `drug_art117_retail_9000_inversion_witness`、`drug_art117_retail_inversion_band`、`drug_art117_patched_no_retail_inversion` |
| 行政法 | `25d30ddcc197` | 高优先级 | 《行政处罚法》第72条 | 证明分期缴款结束月m<3时，行政处罚法第72条第2款3个月申请期与行政强制法第53条6个月起诉期届满条件交集为空，改为max 6 m起算后恒非空。 | `adminPenalty_art72_enforcement_window_empty`、`adminPenalty_art72_patched_window_always_nonempty` |
| 行政法 | `3a24049225a6` | 高优先级 | 《军事设施保护法》第34条、第57条 | 证明军事设施保护法第34条禁止在边防海防管控设施上搭建民用设施，但第57条罚则仅列拆除、移动。 | `militaryFacilities_art34_art57_build_facility_gap` |
| 行政法 | `6fd77daaf6cb` | 高优先级 | 《律师法》第59条 | 证明律师法第59条无证执业按违法所得1–5倍罚款无定额兜底，零违法所得时上限为0元、1元所得上限仅5元。 | `lawyer_art59_zero_gain_zero_fine` |
| 行政法 | `175a9fddfda9` | 高优先级 | 《文物保护法》第70条、第71条、第90条 | 证明文物保护法第70、71条并列禁止跨业经营与设立关联企业，第90条罚则漏列“设立”行为。 | `culturalRelics_art70_art90_establish_sanction_gap` |
| 行政法 | `c699079bf8c2` | 高优先级 | 《文物保护法》第74条、第93条 | 证明文物保护法第74条要求购买、销售、拍卖均作记录，第93条第(九)项漏列“购买”未记录。 | `culturalRelics_art74_art93_purchase_record_gap` |
| 行政法 | `9fa704318b40` | 高优先级 | 《档案法》第48条 | 证明非公职人员实施档案法第48条第6–10项违法行为时，既不适用第48条处分又不在第49条第1–5项罚款范围内。 | `archives_art48_art49_items6to10_non_official_sanction_gap` |
| 行政法 | `29edd307e42e` | 高优先级 | 《精神卫生法》第44条 | 证明依第30条第2款第(二)项住院患者经第44条第5款评估无需继续住院时，既无第44条第2款要求出院权亦无强制出院后果。 | `mentalHealth_art44_para5_item2_discharge_gap` |
| 行政法 | `0a685fb5f000` | 高优先级 | 《道路交通安全法》第94条 | 证明道路交通安全法第94条第2款虚假检验按所收检验费用5–10倍罚款，免费检验（费用为0）时罚款上下限均归零。 | `traffic_art94_free_inspection_zero_fine` |
| 行政法 | `07df4dd3fec5` | 高优先级 | 《预备役人员法》第37条、第61条 | 证明预备役人员法第37条第2款对单位和个人均设优先运送义务，第61条罚则主体仅限机关团体企事业单位。 | `reserve_art37_art61_individual_transport_sanction_gap` |
| 行政法 | `aecd00f51c54` | 高优先级 | 《食品安全法》第97条 | 证明食品安全法第97条中文标签义务并列预包装食品与食品添加剂，末句“不得进口”仅列预包装食品。 | `foodSafety_art97_food_additive_import_ban_gap` |
| 行政法 | `f3fe33b5bcfd` | 高优先级 | 《食品安全法》第103条、第104条、第128条 | 证明食品安全法第103条报告义务并列事故单位与接收治疗单位，第128条罚则仅限事故单位。 | `foodSafety_art103_art128_hospital_report_sanction_gap` |
| 行政法 | `3633d3080395` | 标准 | 《体育法》第97条、第98条、第99条 | 证明体育法第97条未设“裁决被撤销除外”但书，裁决依第98条撤销后字面仍排斥再仲裁与起诉，补丁后恢复救济入口。 | `sports_art97_art98_vacated_award_still_barred_literally` |
| 行政法 | `fae10209690b` | 标准 | 《预备役人员法》第52条、第53条、第54条 | 证明预备役人员法第53条(¬minMet∨¬maxAgeMet)与第54条(minMet∨maxAgeMet)前提当且仅当minMet≠maxAgeMet时重叠（如满最低年限未达最高年龄）。 | `reserve_art53_art54_premise_overlap_iff` |
| 行政法 | `f35c16872c8b` | 标准 | 《公务员法》第84条、第95条 | 证明公务员法第84条禁止扣减与拖欠工资，第95条第(七)项申诉列举仅含确定与扣减、漏列拖欠。 | `civilServant_art84_art95_salary_delay_appeal_gap` |
| 行政法 | `eca0a7ae4cb5` | 标准 | 《核安全法》第66条、第75条、第77条 | 证明核安全法第66条要求征求意见并以适当形式反馈，第77条第(五)项仅罚未征求，已征求未反馈无罚则。 | `nuclear_art66_art77_no_feedback_unsanctioned` |
| 行政法 | `0b92a912c319` | 标准 | 《中医药法》第28条 | 证明直辖市与省直辖县级行政区不存在“设区的市级人民政府”，致中医药法第28条备案机关字面缺位。 | `tcm_art28_and_firearms_art30_prefecture_city_gap` |
| 行政法 | `97f03b48ff68` | 标准 | 《保守国家秘密法》第20条、第24条 | 证明保守国家秘密法第20条并列保密期限、解密时间与解密条件，第24条自行解密仅覆盖保密期限已满。 | `secrets_art20_art24_date_and_condition_gap` |
| 行政法 | `46b636f05c16` | 标准 | 《公务员法》第95条、第96条 | 证明公务员选择复核且原机关超30日未作决定时，第30日后直接申诉期已过且复核后申诉入口因无决定未开启，双通道均锁死。 | `civilServant_art95_art96_overdue_review_locks_both_appeals` |
| 行政法 | `745727cf2367` | 标准 | 《医师法》第13条、第16条、第17条 | 证明医师法第16条第(二)项禁注期字面锚定“刑罚执行完毕不满二年”，正在服刑期间反而不在字面区间内。 | `physician_art16_during_sentence_gap` |
| 行政法 | `e0970e02d781` | 标准 | 《律师法》第11条、第12条 | 证明律师法第11条部级特殊准入（层级2）与第12条一律由省级撤销（层级1<2）存在行政层级倒置。 | `lawyer_art11_art12_provincial_cannot_revoke_ministry_grant` |
| 行政法 | `4ad788346184` | 标准 | 《律师法》第42条、第51条 | 证明律师法第42条“本人或者其近亲属”（析取）与第51条第(三)项“本人及其近亲属”（合取）在单方冲突情形下出现漏罚。 | `lawyer_art42_art51_or_vs_and_gap` |
| 行政法 | `3f285a6c8e9d` | 标准 | 《枪支管理法》第9条、第10条、第30条 | 证明直辖市与省直辖县级行政区无“设区的市级”建制，致枪支管理法第9、10、30条受理机关字面缺位。 | `tcm_art28_and_firearms_art30_prefecture_city_gap` |
| 行政法 | `b12b2180ca99` | 标准 | 《治安管理处罚法》第104条、第105条、第118条 | 证明治安管理处罚法第118条排除鉴定/听证期间使办案期可达270日，严格超过第105条180日无主扣押物拍卖节点。 | `security_art105_art118_auction_before_case_close`、`security_art105_art118_witness_270_vs_180` |
| 行政法 | `86b81548f8d1` | 标准 | 《测绘法》第65条 | 证明测绘法第65条第2款违法所得2倍罚款在0元归零，且违法所得<10万元全区间上限严格低于第1款未登记20万元上限。 | `surveying_art65_para2_zero_and_inversion_band` |
| 行政法 | `705bc1f4291e` | 标准 | 《行政处罚法》第33条、第57条 | 证明行政处罚法第33条允许裁量处罚或不罚，而第57条第(二)项字面将“依法可以不予处罚”转为不得处罚的强制决定。 | `adminPenalty_art33_art57_discretion_vs_mandate_clash` |
| 行政法 | `08ecbc089e16` | 标准 | 《行政处罚法》第61条 | 证明民事诉讼法公告送达自发出公告起30日视为送达（start+30），对任意起始日均严格无法满足行政处罚法第61条7日送达完成期限。 | `adminPenalty_art61_7day_vs_30day_public_notice_unsat` |
| 行政法 | `ccd3a1757471` | 标准 | 《行政处罚法》第66条、第72条 | 证明分10期缴10,000元罚款首期1,000元逾期时，按总额3%（300元/日）与按未缴额3%（30元/日）存在精确10倍加处分歧。 | `adminPenalty_art72_installment_base_tenfold_divergence` |
| 行政法 | `393593acde2f` | 标准 | 《行政复议法》第19条、第30条 | 证明原行政机关被撤销且无职权承继机关（successor = none）时，第19条被申请人为空、无法满足第30条受理条件。 | `recon_art19_art30_abolished_no_successor_unadmissible` |
| 行政法 | `12a372087964` | 标准 | 《行政复议法》第65条、第67条、第72条 | 证明行政复议法第72条第2款无赔偿请求时的主动返还责令仅列撤销、部分撤销、变更，漏列确认无效。 | `recon_art72_omits_confirm_void_restitution` |
| 行政法 | `d6a92d77ef48` | 标准 | 《行政许可法》第42条、第43条 | 证明下级依第43条合法用满20日初审期限时，若第42条20日决定期仍自下级受理日起算，上级剩余审查时间为0日、任何额外天数均逾期。 | `licensing_art42_art43_zero_remaining_days_for_superior` |
| 行政法 | `3a5474962fa5` | 标准 | 《防震减灾法》第29条 | 证明防震减灾法第29条发布权限矩阵覆盖全国长中期与单省全时段，唯独遗漏跨省短期/临震预报。 | `earthquake_art29_cross_province_short_term_no_publisher` |
| 行政法 | `797cb5428794` | 标准 | 《预备役人员法》第51条、第54条 | 证明未满本衔级最低年限但已达最高年龄（minMet=false, maxAgeMet=true）时，第51条禁止申请退出与第54条后款允许申请退出直接冲突。 | `reserve_art51_art54_max_age_under_min_years_clash` |
| 行政法 | `2ccd01cc0ed7` | 标准 | 《预备役人员法》第53条、第54条 | 证明第53条强制退出前提与第54条禁止退出前提在已满最低年限未达最高年龄（minMet≠maxAgeMet）区间严格重叠。 | `reserve_art53_art54_premise_overlap_iff` |
| 行政法 | `18416ab3b6d0` | 标准 | 《食品安全法》第81条、第82条 | 证明食品安全法第81条覆盖全部婴幼儿配方食品备案，第82条按备案配方生产仅列乳粉与液态乳，漏列其他形态。 | `foodSafety_art81_art82_other_infant_formula_gap` |
| 行政法 | `f9707215fa27` | 标准 | 《人民警察警衔条例》第19条、第22条 | 证明人民警察警衔条例第19、22条列明离退休、调离、辞职退职与开除，遗漏“辞退”情形的警衔去向。 | `policeRank_art19_art22_omits_dismissal` |
| 行政法 | `1799f24893d6` | 标准 | 《反恐怖主义法》第7条、第31条 | 证明反恐怖主义法第7条允许县级不设反恐领导机构，此时第31条报“本级”领导机构备案主体为空。 | `counterTerror_art7_art31_county_office_absent_gap` |
| 行政法 | `1d59a067e0c5` | 标准 | 《基本医疗卫生与健康促进法》第99条 | 证明基本医疗卫生与健康促进法第99条第2款对无证伪造许可证者情节严重仍要求吊销医疗机构执业许可证，但无合法许可证可供吊销。 | `healthLaw_art99_forger_without_license_cannot_revoke` |
| 行政法 | `bac8945dd692` | 标准 | 《律师法》第44条、第51条 | 证明律师法第44条第1款二年禁业仅限曾任法官/检察官，但第51条第(四)项字面处罚一切从法院/检察院离任者（如书记员）。 | `lawyer_art44_art51_sanction_broader_than_prohibition` |
| 行政法 | `3d791888713d` | 标准 | 《海警法》第76条 | 证明中国海警局作为最高海警机构无上一级海警机构，第76条字面向上一级海警机构申请复议在顶层为空。 | `coastGuard_art76_national_reconsideration_empty` |
| 行政法 | `8c2a4f921ed1` | 标准 | 《消防法》第46条、第49条 | 证明消防法第49条前句对火灾与非火灾应急救援均禁止收费，后句政府损耗补偿却仅限扑救外单位火灾。 | `fireLaw_art46_art49_non_fire_rescue_compensation_gap` |
| 行政法 | `ccfc919e5a09` | 标准 | 《监狱法》第31条 | 证明在逃罪犯于收到交付材料30日后才追捕归案时，任何抓获后的送监时间均严格无法满足监狱法第31条收件起1个月送监期限。 | `prison_art31_fugitive_capture_after_30days_unsat` |
| 行政法 | `99b360c24e69` | 标准 | 《精神卫生法》第83条 | 证明精神卫生法第83条监护人定义仍静态援引2021年1月1日已废止的《民法通则》，构成失效旧法引用。 | `mentalHealth_art83_stale_gpcl_guardian_ref` |
| 行政法 | `e1e5408d945b` | 标准 | 《职业教育法》第55条 | 证明职业教育法第55条允许省级仅制定公用经费标准，致民办学校“参照生均经费标准”在本省规范来源落空。 | `vocEd_art55_public_only_standard_leaves_private_reference_empty` |
| 行政法 | `e9757eca06f3` | 标准 | 《行政许可法》第50条 | 证明行政许可法第50条有效期不足30日（如10日）的可延续许可，其届满前30日延续申请截止日严格早于许可取得日。 | `licensing_art50_short_permit_deadline_before_grant` |
| 行政法 | `19898b0ba66b` | 标准 | 《食品安全法》第16条 | 证明国务院卫生行政部门作为最高层级无上级卫生行政部门，食品安全法第16条向上级卫生部门报告义务在顶层为空。 | `foodSafety_art16_state_council_no_superior_health_dept` |
