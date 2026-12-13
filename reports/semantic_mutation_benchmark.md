# Lean 4 法律语义证明变异测试基准报告（8 大法律部门实测）

> 本报告由 [`scripts/semantic_mutation_check.py`](../scripts/semantic_mutation_check.py) 基于真实 [`results/semantic_mutation/benchmark.json`](../results/semantic_mutation/benchmark.json) 确定性渲染，直接回应社区 [Discussion #1739](https://github.com/lean-cn-law/lean-cn-law/discussions/1739)（`@zaenzhang`）：**「法律语义模型发生实质变化后，现有 Lean 证明能否发现？」**

## 一、核心结论总览

- **实测工具链**：`Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`（基准提交 `3c7ceb62ab78`）
- **覆盖范围**：中国现行法律体系全部 **8 大法律部门**（8 个代表性旗舰模块）
- **抽样与隔离策略**：确定性分层轮询抽样（每模块上限 `24` 个，从 708 个候选中确定性选取 167 个单点模型变异）；全过程仅在独立临时目录编译，零仓库原地修改；下游依赖复编检验：`开启`。
- **总体变异击杀率（Kill Rate）**：**`135 / 167`（`80.8%`）**
  - `KILLED`：**135**（本模块定理击杀 **135** + 下游模块定理击杀 **0**）
  - `SURVIVED`（弱证明覆盖预警）：**32**
  - `INVALID`（模型自身语法/类型/终止性失败，已从有效分母剔除以免虚增击杀率）：**0**

## 二、8 大法律部门分部门击杀率明细

| 编号 | 法律部门 | 旗舰模块 | 候选数 | 实测有效变异 | KILLED（本模块 / 下游） | SURVIVED | INVALID | 击杀率 |
|---|---|---|---:|---:|---:|---:|---:|---:|
| 01 | 宪法与宪法相关法 | [`RecordReview.lean`](../CnLaw/Semantics/Constitutional/Legislation/RecordReview.lean) | 74 | 24 | **17** (17 / 0) | 7 | 0 | **70.8%** |
| 02 | 民法商法 | [`Basic.lean`](../CnLaw/Semantics/CivilCommercial/Bankruptcy/Basic.lean) | 112 | 24 | **24** (24 / 0) | 0 | 0 | **100.0%** |
| 03 | 行政法 | [`LateSurcharge.lean`](../CnLaw/Semantics/Administrative/AdministrativePenalty/LateSurcharge.lean) | 11 | 11 | **11** (11 / 0) | 0 | 0 | **100.0%** |
| 04 | 经济法 | [`IncomeTax.lean`](../CnLaw/Semantics/Economic/Taxation/IncomeTax.lean) | 251 | 24 | **13** (13 / 0) | 11 | 0 | **54.2%** |
| 05 | 社会法 | [`Basic.lean`](../CnLaw/Semantics/Social/LaborContract/Basic.lean) | 109 | 24 | **19** (19 / 0) | 5 | 0 | **79.2%** |
| 06 | 生态环境法 | [`Ecological.lean`](../CnLaw/Findings/NationalAudit/Ecological.lean) | 115 | 24 | **15** (15 / 0) | 9 | 0 | **62.5%** |
| 07 | 刑法 | [`SentenceMerge.lean`](../CnLaw/Semantics/Criminal/Sentencing/SentenceMerge.lean) | 21 | 21 | **21** (21 / 0) | 0 | 0 | **100.0%** |
| 08 | 诉讼与非诉讼程序法 | [`AppealPeriods.lean`](../CnLaw/Semantics/Procedural/CivilProcedure/AppealPeriods.lean) | 15 | 15 | **15** (15 / 0) | 0 | 0 | **100.0%** |
| — | **合计（8 部门）** | **8 个旗舰模块** | **708** | **167** | **135** (135 / 0) | **32** | **0** | **80.8%** |

## 三、按四类法律语义变异算子统计

| 变异算子家族 | 算子说明 | 有效变异数 | KILLED | SURVIVED | INVALID | 击杀率 |
|---|---|---:|---:|---:|---:|---:|
| `comparison_flip` | 边界比较符翻转 (`<`↔`≤` / `>`↔`≥`) | 38 | **30** | 8 | 0 | **79.0%** |
| `threshold_perturb` | 法定阈值扰动 (`+1` / `-1` / 比例偏移) | 50 | **40** | 10 | 0 | **80.0%** |
| `guard_branch_swap` | 守卫与分支互换 (`&&`↔`||` / `∧`↔`∨` / `if` 翻转) | 45 | **41** | 4 | 0 | **91.1%** |
| `option_branch_omit` | 返回值/分支省略 (`some`→`none` / 枚举臂遗漏) | 34 | **24** | 10 | 0 | **70.6%** |

## 四、幸存变异清单与针对性加固建议（共 32 项）

以下有效变异在修改法定模型定义后，原模块及已检查的直接下游模块中的全部 Lean 定理仍编译通过。需要注意：**幸存变异不代表上游现行法模型写错，而是精确暴露出「哪一处法律边界/条件尚未被独立锚定理锁死」**。

| 编号 | 部门与模块 | 定义函数（行号） | 算子 | 语义变动 | 下游检查 | 建议补充的证明加固措施 |
|---|---|---|---|---|---|---|
| `constitutional-01` | 宪法与宪法相关法 · [`RecordReview.lean`](../CnLaw/Semantics/Constitutional/Legislation/RecordReview.lean#L16) | `ordinaryReviewTarget` (L16) | `option_branch_omit` / `or_pattern_drop` | `.admin \|` → `(省略)` | 无直接下游 | 为 `ordinaryReviewTarget` 的枚举清单补充逐项主体/类型覆盖定理（对每一项法定枚举值分别锚定输出），防止删除单个法定主体或文书类型后无人察觉。 |
| `constitutional-03` | 宪法与宪法相关法 · [`RecordReview.lean`](../CnLaw/Semantics/Constitutional/Legislation/RecordReview.lean#L26) | `requestBody` (L26) | `option_branch_omit` / `or_pattern_drop` | `.stateCouncil \|` → `(省略)` | 无直接下游 | 为 `requestBody` 的枚举清单补充逐项主体/类型覆盖定理（对每一项法定枚举值分别锚定输出），防止删除单个法定主体或文书类型后无人察觉。 |
| `constitutional-04` | 宪法与宪法相关法 · [`RecordReview.lean`](../CnLaw/Semantics/Constitutional/Legislation/RecordReview.lean#L40) | `intake` (L40) | `guard_branch_swap` / `or_to_and` | `\|\|` → `&&` | 无直接下游 | 为 `intake` 补充单变量对照测试定理（仅翻转单个合取/析取条件、保持其余条件不变），独立区分 `\|\|` 与 `&&` 的真值表行为。 |
| `constitutional-06` | 宪法与宪法相关法 · [`RecordReview.lean`](../CnLaw/Semantics/Constitutional/Legislation/RecordReview.lean#L69) | `proactive` (L69) | `option_branch_omit` / `or_pattern_drop` | `.localRegulation \|` → `(省略)` | 无直接下游 | 为 `proactive` 的枚举清单补充逐项主体/类型覆盖定理（对每一项法定枚举值分别锚定输出），防止删除单个法定主体或文书类型后无人察觉。 |
| `constitutional-08` | 宪法与宪法相关法 · [`RecordReview.lean`](../CnLaw/Semantics/Constitutional/Legislation/RecordReview.lean#L87) | `writtenOpinion` (L87) | `guard_branch_swap` / `and_to_or` | `&&` → `\|\|` | 无直接下游 | 为 `writtenOpinion` 补充单变量对照测试定理（仅翻转单个合取/析取条件、保持其余条件不变），独立区分 `&&` 与 `\|\|` 的真值表行为。 |
| `constitutional-18` | 宪法与宪法相关法 · [`RecordReview.lean`](../CnLaw/Semantics/Constitutional/Legislation/RecordReview.lean#L174) | `coordinationComplete` (L174) | `guard_branch_swap` / `and_to_or` | `&&` → `\|\|` | 无直接下游 | 为 `coordinationComplete` 补充单变量对照测试定理（仅翻转单个合取/析取条件、保持其余条件不变），独立区分 `&&` 与 `\|\|` 的真值表行为。 |
| `constitutional-19` | 宪法与宪法相关法 · [`RecordReview.lean`](../CnLaw/Semantics/Constitutional/Legislation/RecordReview.lean#L180) | `otherRecipientSetsProcedure` (L180) | `option_branch_omit` / `or_pattern_drop` | `.localRegulation \|` → `(省略)` | 无直接下游 | 为 `otherRecipientSetsProcedure` 的枚举清单补充逐项主体/类型覆盖定理（对每一项法定枚举值分别锚定输出），防止删除单个法定主体或文书类型后无人察觉。 |
| `economic-01` | 经济法 · [`IncomeTax.lean`](../CnLaw/Semantics/Economic/Taxation/IncomeTax.lean#L32) | `comprehensiveIncomeAmountFen` (L32) | `threshold_perturb` / `pct_shift` | `80` → `85` | 3 个下游均通过 | 为 `comprehensiveIncomeAmountFen` 补充非零输入下的精确比例/费率计算锚定理（避免仅验证 0 或封顶区），锁定法定系数 `80`。 |
| `economic-02` | 经济法 · [`IncomeTax.lean`](../CnLaw/Semantics/Economic/Taxation/IncomeTax.lean#L47) | `rentDeductionMonthlyFen` (L47) | `threshold_perturb` / `threshold_inc` | `150_000` → `150_001` | 3 个下游均通过 | 为 `rentDeductionMonthlyFen` 补充直接命中阈值 `150_000` 及相邻整数点的具体边界见证定理，防止常量偏移后定理仍空洞或绕过该分支通过。 |
| `economic-03` | 经济法 · [`IncomeTax.lean`](../CnLaw/Semantics/Economic/Taxation/IncomeTax.lean#L47) | `rentDeductionMonthlyFen` (L47) | `option_branch_omit` / `match_arm_collapse` | `150_000` → `0` | 3 个下游均通过 | 为 `rentDeductionMonthlyFen` 的各个 `match` 分支补充独立输出锚定理，避免分支塌缩至默认返回值后仍通过编译。 |
| `economic-04` | 经济法 · [`IncomeTax.lean`](../CnLaw/Semantics/Economic/Taxation/IncomeTax.lean#L48) | `rentDeductionMonthlyFen` (L48) | `option_branch_omit` / `match_arm_collapse` | `110_000` → `0` | 3 个下游均通过 | 为 `rentDeductionMonthlyFen` 的各个 `match` 分支补充独立输出锚定理，避免分支塌缩至默认返回值后仍通过编译。 |
| `economic-05` | 经济法 · [`IncomeTax.lean`](../CnLaw/Semantics/Economic/Taxation/IncomeTax.lean#L49) | `rentDeductionMonthlyFen` (L49) | `option_branch_omit` / `match_arm_collapse` | `80_000` → `0` | 3 个下游均通过 | 为 `rentDeductionMonthlyFen` 的各个 `match` 分支补充独立输出锚定理，避免分支塌缩至默认返回值后仍通过编译。 |
| `economic-09` | 经济法 · [`IncomeTax.lean`](../CnLaw/Semantics/Economic/Taxation/IncomeTax.lean#L66) | `elderlyMonthlyCapFen` (L66) | `threshold_perturb` / `threshold_inc` | `300_000` → `300_001` | 3 个下游均通过 | 为 `elderlyMonthlyCapFen` 补充直接命中阈值 `300_000` 及相邻整数点的具体边界见证定理，防止常量偏移后定理仍空洞或绕过该分支通过。 |
| `economic-10` | 经济法 · [`IncomeTax.lean`](../CnLaw/Semantics/Economic/Taxation/IncomeTax.lean#L88) | `SpecialAdditionalDeductions.valid` (L88) | `comparison_flip` / `le_to_lt` | `≤` → `<` | 3 个下游均通过 | 为 `SpecialAdditionalDeductions.valid` 补充紧贴临界点两侧的独立具体边界锚定理（`decide` 精确等式或临界点双向不等式），显式锁定 `≤` 而非 `<` 的法条边界。 |
| `economic-11` | 经济法 · [`IncomeTax.lean`](../CnLaw/Semantics/Economic/Taxation/IncomeTax.lean#L88) | `SpecialAdditionalDeductions.valid` (L88) | `threshold_perturb` / `threshold_inc` | `12` → `13` | 3 个下游均通过 | 为 `SpecialAdditionalDeductions.valid` 补充直接命中阈值 `12` 及相邻整数点的具体边界见证定理，防止常量偏移后定理仍空洞或绕过该分支通过。 |
| `economic-13` | 经济法 · [`IncomeTax.lean`](../CnLaw/Semantics/Economic/Taxation/IncomeTax.lean#L89) | `SpecialAdditionalDeductions.valid` (L89) | `comparison_flip` / `le_to_lt` | `≤` → `<` | 3 个下游均通过 | 为 `SpecialAdditionalDeductions.valid` 补充紧贴临界点两侧的独立具体边界锚定理（`decide` 精确等式或临界点双向不等式），显式锁定 `≤` 而非 `<` 的法条边界。 |
| `economic-14` | 经济法 · [`IncomeTax.lean`](../CnLaw/Semantics/Economic/Taxation/IncomeTax.lean#L103) | `specialAdditionalTotalFen` (L103) | `threshold_perturb` / `threshold_inc` | `12` → `13` | 3 个下游均通过 | 为 `specialAdditionalTotalFen` 补充直接命中阈值 `12` 及相邻整数点的具体边界见证定理，防止常量偏移后定理仍空洞或绕过该分支通过。 |
| `economic-16` | 经济法 · [`IncomeTax.lean`](../CnLaw/Semantics/Economic/Taxation/IncomeTax.lean#L163) | `comprehensiveTaxableIncomeFen` (L163) | `threshold_perturb` / `threshold_inc` | `6_000_000` → `6_000_001` | 3 个下游均通过 | 为 `comprehensiveTaxableIncomeFen` 补充直接命中阈值 `6_000_000` 及相邻整数点的具体边界见证定理，防止常量偏移后定理仍空洞或绕过该分支通过。 |
| `social-03` | 社会法 · [`Basic.lean`](../CnLaw/Semantics/Social/LaborContract/Basic.lean#L43) | `maxProbationMonths` (L43) | `comparison_flip` / `lt_to_le` | `<` → `≤` | 3 个下游均通过 | 为 `maxProbationMonths` 补充紧贴临界点两侧的独立具体边界锚定理（`decide` 精确等式或临界点双向不等式），显式锁定 `<` 而非 `≤` 的法条边界。 |
| `social-04` | 社会法 · [`Basic.lean`](../CnLaw/Semantics/Social/LaborContract/Basic.lean#L43) | `maxProbationMonths` (L43) | `threshold_perturb` / `threshold_inc` | `3` → `4` | 3 个下游均通过 | 为 `maxProbationMonths` 补充直接命中阈值 `3` 及相邻整数点的具体边界见证定理，防止常量偏移后定理仍空洞或绕过该分支通过。 |
| `social-05` | 社会法 · [`Basic.lean`](../CnLaw/Semantics/Social/LaborContract/Basic.lean#L47) | `maxProbationMonths` (L47) | `option_branch_omit` / `match_arm_collapse` | `6` → `0` | 3 个下游均通过 | 为 `maxProbationMonths` 的各个 `match` 分支补充独立输出锚定理，避免分支塌缩至默认返回值后仍通过编译。 |
| `social-11` | 社会法 · [`Basic.lean`](../CnLaw/Semantics/Social/LaborContract/Basic.lean#L325) | `countedHalfMonths` (L325) | `comparison_flip` / `ge_to_gt` | `≥` → `>` | 3 个下游均通过 | 为 `countedHalfMonths` 补充紧贴临界点两侧的独立具体边界锚定理（`decide` 精确等式或临界点双向不等式），显式锁定 `≥` 而非 `>` 的法条边界。 |
| `social-24` | 社会法 · [`Basic.lean`](../CnLaw/Semantics/Social/LaborContract/Basic.lean#L716) | `doubleWagePenaltyMonths` (L716) | `comparison_flip` / `le_to_lt` | `≤` → `<` | 3 个下游均通过 | 为 `doubleWagePenaltyMonths` 补充紧贴临界点两侧的独立具体边界锚定理（`decide` 精确等式或临界点双向不等式），显式锁定 `≤` 而非 `<` 的法条边界。 |
| `ecology-05` | 生态环境法 · [`Ecological.lean`](../CnLaw/Findings/NationalAudit/Ecological.lean#L101) | `grasslandArt69PatchedMaxFineFen` (L101) | `threshold_perturb` / `threshold_inc` | `12` → `13` | 无直接下游 | 为 `grasslandArt69PatchedMaxFineFen` 补充直接命中阈值 `12` 及相邻整数点的具体边界见证定理，防止常量偏移后定理仍空洞或绕过该分支通过。 |
| `ecology-09` | 生态环境法 · [`Ecological.lean`](../CnLaw/Findings/NationalAudit/Ecological.lean#L124) | `qinghaiTibetArt56PatchedMinFineFen` (L124) | `threshold_perturb` / `threshold_inc` | `10_000_000` → `10_000_001` | 无直接下游 | 为 `qinghaiTibetArt56PatchedMinFineFen` 补充直接命中阈值 `10_000_000` 及相邻整数点的具体边界见证定理，防止常量偏移后定理仍空洞或绕过该分支通过。 |
| `ecology-10` | 生态环境法 · [`Ecological.lean`](../CnLaw/Findings/NationalAudit/Ecological.lean#L135) | `energyArt71FineValid` (L135) | `comparison_flip` / `le_to_lt` | `≤` → `<` | 无直接下游 | 为 `energyArt71FineValid` 补充紧贴临界点两侧的独立具体边界锚定理（`decide` 精确等式或临界点双向不等式），显式锁定 `≤` 而非 `<` 的法条边界。 |
| `ecology-11` | 生态环境法 · [`Ecological.lean`](../CnLaw/Findings/NationalAudit/Ecological.lean#L135) | `energyArt71FineValid` (L135) | `threshold_perturb` / `threshold_inc` | `2` → `3` | 无直接下游 | 为 `energyArt71FineValid` 补充直接命中阈值 `2` 及相邻整数点的具体边界见证定理，防止常量偏移后定理仍空洞或绕过该分支通过。 |
| `ecology-12` | 生态环境法 · [`Ecological.lean`](../CnLaw/Findings/NationalAudit/Ecological.lean#L146) | `wildlifeArt52Para3FineValid` (L146) | `comparison_flip` / `le_to_lt` | `≤` → `<` | 无直接下游 | 为 `wildlifeArt52Para3FineValid` 补充紧贴临界点两侧的独立具体边界锚定理（`decide` 精确等式或临界点双向不等式），显式锁定 `≤` 而非 `<` 的法条边界。 |
| `ecology-15` | 生态环境法 · [`Ecological.lean`](../CnLaw/Findings/NationalAudit/Ecological.lean#L148) | `wildlifeArt52Para3PatchedValid` (L148) | `guard_branch_swap` / `prop_and_to_or` | `∧` → `∨` | 无直接下游 | 为 `wildlifeArt52Para3PatchedValid` 补充单变量对照测试定理（仅翻转单个合取/析取条件、保持其余条件不变），独立区分 `∧` 与 `∨` 的真值表行为。 |
| `ecology-17` | 生态环境法 · [`Ecological.lean`](../CnLaw/Findings/NationalAudit/Ecological.lean#L159) | `renewableArt30FineValid` (L159) | `comparison_flip` / `le_to_lt` | `≤` → `<` | 无直接下游 | 为 `renewableArt30FineValid` 补充紧贴临界点两侧的独立具体边界锚定理（`decide` 精确等式或临界点双向不等式），显式锁定 `≤` 而非 `<` 的法条边界。 |
| `ecology-19` | 生态环境法 · [`Ecological.lean`](../CnLaw/Findings/NationalAudit/Ecological.lean#L264) | `circularArt54OverdueRevocation` (L264) | `option_branch_omit` / `match_arm_collapse` | `true` → `false` | 无直接下游 | 为 `circularArt54OverdueRevocation` 的各个 `match` 分支补充独立输出锚定理，避免分支塌缩至默认返回值后仍通过编译。 |
| `ecology-24` | 生态环境法 · [`Ecological.lean`](../CnLaw/Findings/NationalAudit/Ecological.lean#L411) | `biosecurityArt61Para3AssistBanned` (L411) | `option_branch_omit` / `match_arm_collapse` | `true` → `false` | 无直接下游 | 为 `biosecurityArt61Para3AssistBanned` 的各个 `match` 分支补充独立输出锚定理，避免分支塌缩至默认返回值后仍通过编译。 |

## 五、分类纪律与复现命令

1. **只变模型、不动定理**：词法与作用域隔离确保仅对顶层 `def` / `abbrev` 的定义体（`:=` 或首条模式匹配 `|` 之后）施加单点变异，绝不改动 `theorem` / `lemma` / `example` 声明、类型签名、注释或字符串。
2. **严格剔除 `INVALID`**：若变异导致被修改的 `def` 自身语法错误、类型失配或递归终止失败，一律归入 `INVALID` 并移出有效分母 `valid_total = KILLED + SURVIVED`，杜绝用无效编译错误虚增击杀率。
3. **零污染临时编译**：所有变异文件与下游 `.olean` 仅写入系统临时目录，仓库源码与 `.lake/build` 零改动。
4. **离线同步核验与单文件试跑**：

```sh
# 离线逐字节核验 benchmark.json 与本报告一致
python3 scripts/semantic_mutation_check.py --check

# 对任意单个 Lean 语义模块执行干跑预览或真实变异测试
python3 scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/LaborContract/Basic.lean --dry-run
python3 scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/LaborContract/Basic.lean --check-downstream

# 重跑完整 8 部门实测基准并刷新产物
python3 scripts/semantic_mutation_check.py --benchmark --max-mutants-per-module 24 --jobs 4 --check-downstream --write
```
