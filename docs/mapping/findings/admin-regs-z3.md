# 法条与 Lean 4 声明映射：国务院 584 部现行行政法规 Z3 全网体检（M3.4 扩展）

> 本分片由 `python scripts/sync_registry.py --sync-mapping` 自动汇总至 [`docs/legal-mapping.md`](../../legal-mapping.md)。

## 国务院 584 部现行行政法规 Z3 数值、罚则与期限全网体检与纯 Lean 4.36.0 证明

本专题将面向全国 300 部法律打磨成熟的 Z3 自动数值求解与防误报引擎（`scripts/legal_numeric_parse.py` + `scripts/national_z3_sweep.py`）扩展至与司法部国家行政法规库对账锁定的全部 **584 部现行有效国务院行政法规**（`22,155` 条编号条文、`33,156` 款，另含 `22` 部无条号全文 `2,379` 行，锚定固定官方原文镜像 `lexifina/china-law@8cfb75cfc5`）。经 Z3 `4.15.4` 精确整数/有理数求解与多道防误报守门过滤后，全网共检出 **95 处**跨 **50 部**现行行政法规的高置信规范瑕疵（全部诚实标注为 `underReview` 待法学专家复核），并在纯 Lean 4.36.0 模块 [`CnLaw/Findings/AdminRegsZ3Discoveries.lean`](../../../CnLaw/Findings/AdminRegsZ3Discoveries.lean) 中完成 **62 条公开定理**的纯内核形式化证明（零 Mathlib、零 `sorry`/`admit`/`native_decide`、零自定义公理、仅依赖 `{propext, Classical.choice, Quot.sound}`）。

- **完整体检报告**：[`reports/admin_regs_z3_audit.md`](../../../reports/admin_regs_z3_audit.md)
- **机读发现数据表**：[`results/admin_regs_z3/z3_findings.json`](../../../results/admin_regs_z3/z3_findings.json) · [`results/admin_regs_z3/z3_findings.csv`](../../../results/admin_regs_z3/z3_findings.csv)
- **确定性求解脚本与测试**：[`scripts/admin_regs_z3_sweep.py`](../../../scripts/admin_regs_z3_sweep.py) · [`scripts/tests/test_admin_regs_z3_sweep.py`](../../../scripts/tests/test_admin_regs_z3_sweep.py)

### 四大求解类别汇总

| 求解大类 | 检出条文数 | 覆盖法规数 | 证明与防误报核心结论 |
|---|---:|---:|---|
| Class A · 罚则上下限与轻重倒挂 | **50** | 18 | 含 10 处阈值上限倒挂、1 处纯下限倒挂（2026 年《道路运输条例》第 74 条）、1 处较重情节全区间倒挂（2025 年《麻醉药品和精神药品管理条例》第 82 条）及 38 处零基数兜底倒挂；同时验证 179 条单调罚则与 2 条兜底折算规则无误。 |
| Class B · 离散人数/席位比例无解 | **0** | 0 | **诚实阴性结果**：584 部行政法规中未见选举法式离散比例无解；Z3 与 Lean 4 均构造性验证 5 处离散人数/单数委员会规则恒有自然数解。 |
| Class C · 临界边界真空与重叠冲突 | **10** | 7 | 检出 5 处严格不等号真空（含《飞行基本规则》第 72 条恰好 8 公里能见度真空与 2026 年《道路运输条例》第 63 条 1 万/2 万元真空）与 5 处实质重叠（含《地质灾害防治条例》第 4 条全部 6 个分级临界点重叠）；自动过滤 5 部自带“以下不包括本数”的同类安全法规与 1 处显性等号条款。 |
| Class D · 跨层级复议与直接起诉期限冲突 | **35** | 27 | 检出 20 部法规 21 处 15 日行政复议期（违背 2023 年《行政复议法》第 20 条 60 日底线与法律位阶保留）及 14 部法规 14 处 15 日直接起诉期（违背《行政诉讼法》第 46 条 6 个月底线）；自动排除《集会游行示威法实施条例》第 14 条 3 日加急轨道与复议后 15 日起诉条款。 |
| **合计** | **95** | **50（去重）** | **100% 由 `AdminRegsZ3Discoveries.lean`（62 条公开定理）提供纯内核见证与修法补丁证明** |

### 代表性行政法规与 Lean 4 公开定理映射表

| 监管领域 | 代表行政法规与条款 | 形式化证成结论摘要 | 代表公开定理（`CnLaw.Findings.AdminRegsZ3Discoveries.*`） |
|---|---|---|---|
| 数字与电信监管 | 《互联网信息服务管理办法》（2025-01-20）第 19 条、《电信条例》（2016-02-06）第 67–70 条 | 证成 5 万元临界点法定上限由 100 万元骤降至 25 万元（`[5 万, 20 万)` 倒挂），1 万元临界点由 10 万元骤降至 5 万元/3 万元，并证成调高分界线后的全局单调补丁。 | `internetInfo_art19_telecom_art69_ceiling_inversion`、`internetInfo_art19_telecom_art69_patch_monotone`、`telecom_art67_art68_ceiling_inversion`、`telecom_art70_ceiling_inversion` |
| 出口管制与宏观经济 | 《两用物项出口管制条例》（2024-12-01）第 42 条、《统计法实施条例》（2017-08-01）第 54 条 | 证成 50 万元临界点上限分别由 300 万元降至 250 万元（`[50 万, 60 万)`）及由 200 万元降至 150 万元（`[50 万, 200/3 万)`），附单调补丁证明。 | `dualUseExport_art42_ceiling_inversion`、`dualUseExport_art42_patch_monotone`、`statisticsReg_art54_ceiling_inversion` |
| 金融与货币监管 | 《证券公司监督管理条例》（2014-07-29）第 84、86、87 条、《人民币管理条例》第 39、40、43 条、《金融违法行为处罚办法》第 7–28 条（15 处） | 证成 3 万元/10 万元临界点上限倒挂（30 万→15 万、60 万→50 万）以及 18 处零违法所得高定额 vs 1 元所得极低比例上限的全区间倒挂。 | `securitiesFirm_art84_ceiling_inversion`、`securitiesFirm_art86_art87_ceiling_inversion`、`rmbReg_arts39_40_43_complete_inversion`、`financialPenalty_zero_fallback_complete_inversion` |
| 交通与航空安全 | 《道路运输条例》（2026-03-20）第 63、74 条、《飞行基本规则》（2007-11-22）第 72 条 | 证成第 74 条 1 万元分界最低罚款由 3 万元跌至 2 万元（**纯下限倒挂**，`[1 万, 1.5 万)`）；第 63 条 1 万/2 万元严格不等号真空；第 72 条恰好 8,000 米水平能见度航空通行规则真空及安全优先补丁。 | `roadTransport_art74_floor_inversion`、`roadTransport_art74_patch_monotone`、`roadTransport_art63_exact_threshold_gaps`、`flightRules_art72_exact_8km_visibility_gap`、`flightRules_art72_patch_partition` |
| 应急与生态环境 | 《地质灾害防治条例》（2004-03-01）第 4 条、《危险废物经营许可证管理办法》第 23 条、《水生/陆生野生动物保护实施条例》第 26/32 条 | 证成《地质灾害防治条例》全 49 条遗漏“以下不包括本数”导致死亡 3/10/30 人与损失 100/500/1000 万元全部 6 个分级点同时命中两级应急响应，并证成半开分区补丁；证成危废 10 万元真空与野生动物无捕获物 1 万 vs 10 元倒挂。 | `geologicalDisaster_art4_all_six_boundaries_overlap`、`geologicalDisaster_art4_patched_half_open_boundaries`、`hazWaste_art23_exact_100k_gap`、`wildlifeReg_zero_catch_inversion` |
| 卫生健康与民生保障 | 《麻醉药品和精神药品管理条例》（2025-01-20）第 81、82 条、《殡葬管理条例》（2026-03-30）第 68 条、《血液制品管理条例》第 34、37、39 条 | 证成麻精药品第 82 条“情节严重”按 2–5 倍计罚在 `[0, 1 万元)` 最高罚反低于一般档 5 万元最低罚（全区间倒挂）；第 81 条、殡葬第 68 条与血液制品零所得全区间倒挂及保序修法补丁。 | `narcotics_art82_severity_complete_inversion`、`narcotics_art82_patch_order_preserving`、`narcotics_art81_zero_fallback_complete_inversion`、`funeralReg_art68_zero_fallback_complete_inversion`、`bloodProducts_art34_art39_complete_inversion` |
| 市场秩序与知识产权 | 《消费者权益保护法实施条例》（2024-07-01）第 50 条、《价格违法行为行政处罚规定》第 4–10 条、《公共文化体育设施条例》第 31 条、《著作权法实施条例》第 36 条、《信息网络传播权保护条例》第 18、19 条、《博物馆条例》第 39、40 条 | 证成消保条例 30 万→5 元 / 50 万→10 元倒挂、价格处罚规定 7 条全区间倒挂、5,000 元三维度重叠冲突及 5 万元上限连续但下限 5 万 vs 0 元冲突。 | `consumerReg_art50_zero_fallback_inversion`、`pricePenalty_arts4_to_10_complete_inversion`、`publicCultureSports_art31_overlap_at_5000`、`copyrightReg_art36_networkReg_art18_art19_floor_overlap_at_50k`、`museumReg_art39_art40_complete_inversion` |
| 跨层级行政救济 | 20 部行政法规 21 处 15 日行政复议条款 × 《行政复议法》（2023）第 20 条；14 部行政法规 14 处 15 日直接起诉条款 × 《行政诉讼法》（2017）第 46 条 | 双重证成行政法规既无权突破“法律规定”位阶保留、15 日又违反 60 日复议底线（第 16–60 日冲突）与 6 个月直接起诉底线（第 16–180 日冲突）；同时证成复议后 15 日起诉符合第 45 条。 | `adminReg_reconsideration_15day_clashes_with_art20`、`adminReg_reconsideration_hierarchy_bar`、`adminReg_direct_litigation_15day_clashes_with_art46`、`adminReg_litigation_patch_and_art45_control` |
| Class B 阴性对照与反误报守门 | 《上海航运交易所管理规定》第 6 条、《医疗事故处理条例》第 25 条、《人体器官捐献和移植条例》第 18 条、《人类遗传资源管理条例》第 36/41/42 条、1955 年《工作年限暂行规定》第 9 条 | 构造性证成 3 类行政法规离散委员会/单数比例规则恒有自然数解；全称证成 2024 年《人类遗传资源管理条例》罚则单调不降与 1955 年“六个月和不满六个月”无真空。 | `shanghaiShipping_art6_council_sat`、`medicalAccident_art25_panel_sat`、`organTransplant_art18_ethics_sat`、`humanGeneticResources_art36_art41_art42_monotone`、`workYears1955_item9_exhaustive_no_gap` |
