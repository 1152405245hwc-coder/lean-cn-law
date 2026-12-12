# 国内中文形式化法学开源生态联络与兼容模块深度集成审计报告

> **工作日期**：2026-12-13 · **主导社区**：[`lean-cn-law/lean-cn-law`](https://github.com/lean-cn-law/lean-cn-law)（Apache-2.0）
> **工作范围**：(A) 向 6 个代表性中文形式化法学开源项目发出基于源码实证的个性化合作与核心 Maintainer 邀请；(B) 严格核查全部上游仓库许可协议，对兼容的 MIT 开源模块实施零 Mathlib 纯 Lean 4.36.0 架构深度重构、官本语料 SHA-256 锚定与 `NOTICE` 完整归属登记（对无许可及 CC BY 4.0 仓库严格执行零代码复制红线）。

---

## 一、Part A：国内形式化法学开源项目个性化合作与核心 Maintainer 邀请清单

在发出每一封邀请前，均已先通过 GitHub API 实勘目标仓库元数据、README、目录结构、核心 Lean 源码及已有 Issue 列表（确认 Issues 开启且 `YinkaiYu` 未曾重复发帖），确保每封邀请均准确致敬对方独创成果、呈现 `lean-cn-law` 实时核验数据（142+ Stars、41+ Forks、300/300 部全国性法律双层编译、Z3 全网扫雷、1,765+ Lean 文件与 11,198+ 纯内核公理审计定理），并正式提供 **`lean-cn-law` 核心 Maintainer 席位**。

| # | 上游仓库 | 核心亮点（实勘核验） | 许可协议 | 邀请状态 | 公开邀请 Issue 链接 |
|---|---|---|---|---|---|
| 1 | [`vespertinewater/PRCLaw`](https://github.com/vespertinewater/PRCLaw) | 中山大学柯晨皓：纯 Lean 4.36.0（2,591 LOC / 91 定理），立法法偏序、《民法典》动产担保 6 类病理与任意 k-环清算不可能性、3S-SLPA 与第 409 条第 1 款非不利算子、比较法公示序论 | **MIT** | 已发送（含核心 Maintainer 邀请） | [vespertinewater/PRCLaw#1](https://github.com/vespertinewater/PRCLaw/issues/1) |
| 2 | [`ctf714/lean-china-law`](https://github.com/ctf714/lean-china-law) | 纯 Lean 4.36.0 编译 1,327 部中央级法规（55,026 条 / 118,932 款项）为 17 个 O(1) `FastAct` 分片，证成 11,252 互引与 165 缺陷、485 机构旧称，《立法法》偏序与 `STANDARDS.md` 评测体系 | **MIT (Code) / CC0-1.0 (Data)** | 已发送（含核心 Maintainer 邀请） | [ctf714/lean-china-law#1](https://github.com/ctf714/lean-china-law/issues/1) |
| 3 | [`ai-yang/china-law-lean-atlas`](https://github.com/ai-yang/china-law-lean-atlas) | 《民法典》+ 三部税法（1,380 条 / 2,760 规则分支）三维交互图谱，原生 Lean 校验 951,510 条文对 / 3,804,786 跨条规则对，前后端一致性机器复核 | **无 LICENSE（未授权）** | 已发送（含核心 Maintainer 邀请） | [ai-yang/china-law-lean-atlas#1](https://github.com/ai-yang/china-law-lean-atlas/issues/1) |
| 4 | [`hrf666666/china-tax-lean`](https://github.com/hrf666666/china-tax-lean) | 中国大陆 18 税种注册表、个税/企税/增值税参数化模型、扣除证据门与防重复校验、发票及申报/缴款/退税/检查/滞纳金/复议诉讼状态机 | **MIT** | 已发送（含核心 Maintainer 邀请） | [hrf666666/china-tax-lean#1](https://github.com/hrf666666/china-tax-lean/issues/1) |
| 5 | [`OdeenChang/cn-law-lean`](https://github.com/OdeenChang/cn-law-lean) | 基于 `LawRefBook/Laws` 扫描 4,456 部法规（151,694 条 / 28,494 援引），纯内核 Lean 4 证成 733 条跨法缺陷（691 僵尸援引、14 悬空条号、20 循环援引、8 重复词） | **无 LICENSE（未授权）** | 已发送（含核心 Maintainer 邀请） | [OdeenChang/cn-law-lean#1](https://github.com/OdeenChang/cn-law-lean/issues/1) |
| 6 | [`laubeing-droid/legal-math-modeling`](https://github.com/laubeing-droid/legal-math-modeling) | LEGAL·MATH 统一法律数学 `ULM01–16` 与 `JurisLean`（663 文件 / 7,300+ 定理 / 476 公理审计），道义四模态、证据准入、Dung 论证语义、中/港/美三法域对齐及 fail-closed 发布证书管线 | **CC BY 4.0** | 已发送（含核心 Maintainer 邀请） | [laubeing-droid/legal-math-modeling#142](https://github.com/laubeing-droid/legal-math-modeling/issues/142) |

---

## 二、Part B：上游开源许可合规审查矩阵（严格零侵权红线）

对全部候选仓库的根目录 `LICENSE` 与附属许可声明进行了逐字核验，严格遵守 **Apache-2.0 向下兼容 MIT / Apache-2.0、绝不从无许可或非兼容代码协议仓库复制源码** 的合规原则：

| 仓库 | 实勘 `LICENSE` 原文 | 与 `lean-cn-law` (Apache-2.0) 兼容性 | 集成决策与理由 |
|---|---|---|---|
| `vespertinewater/PRCLaw` | **MIT License** (`Copyright (c) 2026 Chenhao Ke (柯晨皓)`) | **完全兼容（MIT → Apache-2.0）** | **深度重构集成**至 `CnLaw/Semantics/CivilCommercial/Property/MovableSecurityPriority.lean`（与既有 `MortgagePriority`/`PurchaseMoneyPriority`/`SecurityPriority` 零重复，补齐 3S-SLPA、任意 k-环不可能性、第 409 条第 1 款多债权人非不利算子与比较法序论） |
| `hrf666666/china-tax-lean` | **MIT License** (`Copyright (c) 2026 hrf666666`) | **完全兼容（MIT → Apache-2.0）** | **深度重构集成**至 `CnLaw/Semantics/Economic/Taxation/PeerTaxAdministration.lean`（剥离全部上游 Mathlib/`ℚ` 依赖为纯 Lean 4.36.0 整数算术，与既有 `IncomeTax`/`TaxRecovery`/增值税系列零重复，补齐 18 税种注册表、效期窗、发票/申报状态机、第 31/32 条与第 88 条双轨救济） |
| `ctf714/lean-china-law` | **MIT (Code) / CC0-1.0 (Results)** (`Copyright (c) 2026 lean-china-law contributors`) | **兼容（MIT + CC0-1.0）** | **暂缓直接搬运，优先邀约 Maintainer 协同**：其核心价值为 1,327 部中央法规全量分片验证，与本仓正在推进的 M3.5/M3.6 行政法规与司法解释扩展高度重叠，待与作者本人联合规划架构汇合更佳 |
| `futuremeng/OpenLaw` | **Apache-2.0 (Code) / CC BY 4.0 (Data compilation)** | **代码兼容（Apache-2.0）** | **审计记录，不引入代码**：主栈为 Go 1.27 + SQLite 离线知识底座，仓库内 Lean 文件为药监局单向规则快照，且标注为滞后公开镜像（Repo class B），不适合直接并入 `CnLaw/Semantics/` |
| `yanadsl/tw-law-lean` | **Apache-2.0** | **兼容（Apache-2.0）** | **审计记录，不引入代码**：面向中国台湾地区 11,809 部法规的 Python 引用校验工具链（仓库内无手写 Lean 语义模块），法域对象不同，保留作为跨法域静态引用校验工程参考 |
| `ai-yang/china-law-lean-atlas` | **无 LICENSE 文件** | **不兼容（默认保留所有权利）** | **零代码复制**；仅发出 Maintainer 邀请探讨作者主动共建 |
| `OdeenChang/cn-law-lean` | **无 LICENSE 文件** | **不兼容（默认保留所有权利）** | **零代码复制**；仅发出 Maintainer 邀请探讨作者主动共建 |
| `laubeing-droid/legal-math-modeling` | **CC BY 4.0** (`Copyright (c) 2026 Laupinco`) | **非软件代码协议（暂不直接混入代码树）** | **零代码复制**；仅发出 Maintainer 邀请探讨协议协同与生态接口对接 |

---

## 三、深度重构模块架构与法条忠实度升级清单

本次共在 `CnLaw/Semantics/` 新增 **2 个纯 Lean 4.36.0 模块、65 条经内核公理审计的公开定理**（0 Mathlib、0 `sorry`、0 `admit`、0 `native_decide`、0 `maxRecDepth`、0 自定义公理），同步落地中英双语分片映射与 `NOTICE` 完整归属：

### 1. `CnLaw/Semantics/CivilCommercial/Property/MovableSecurityPriority.lean`（37 条公开定理）

- **上游来源**：`vespertinewater/PRCLaw`（MIT License，柯晨皓 / Chenhao Ke，中山大学）
- **相对 `lean-cn-law` 架构的深度改造与法条忠实度增强**：
  1. **官本语料 SHA-256 锚定**：新增 `sources_exist` 定理，通过 `TextPosition.ofPath? Generated.corpusDigest?` 将《民法典》第 403、404、409、414、415、416、429、447、456、641、745 条及《担保制度解释》第 54、56、57、67 条共计 20 处条文款项路径绑定至仓内逐字官本；
  2. **补全《担保制度解释》第 56 条第 1 款全部五项除外情形**：上游 `BuyerAcquisition` 仅编码前 3 项（超量、生产设备、担保目的）；本模块依 `corpus/civil_code_security_interp.md` 逐字补全第（四）项（买受人与出卖人直接或间接控制关系）与第（五）项（应当查询抵押登记而未查询的其他情形），并证明任一项成立均排除 BIOCB 资格且保全在先已登记抵押权；
  3. **第 416 条 10 日宽限期下界显式收紧**：要求 `collateralAcqTime ≤ tReg ∧ tReg ≤ collateralAcqTime + 10`，避免交付前预登记静默混入交付后 10 日条款；
  4. **统一整数分计量**：本金与清算行全部采用 `Nat`（整数分），零浮点。
- **双语映射分片**：`docs/mapping/civil-commercial/movable-security-priority.md` · `docs/en/mapping/civil-commercial/movable-security-priority.md`

### 2. `CnLaw/Semantics/Economic/Taxation/PeerTaxAdministration.lean`（28 条公开定理）

- **上游来源**：`hrf666666/china-tax-lean`（MIT License，`hrf666666`）
- **相对 `lean-cn-law` 架构的深度改造与法条忠实度增强**：
  1. **彻底剥离 Mathlib 与 `ℚ` 依赖**：上游全仓依赖 `import Mathlib` 与 `ℚ`（有理数）；本模块全部重铸为纯 Lean 4.36.0 零外部依赖整数算术，以精确自然数半入公式 `(2 * num + den) / (2 * den)` 替代 `Int.floor (amount * 100 + 1/2)`，并证明整除精确性、半位向上入 1 与含税价拆分守恒；
  2. **18 税种法定层级精准校正**：上游将全部 18 个税种统一标为 `.enacted`；本模块按 2026 年中国税收法定现状精确区分 14 部全国人大税法（`.enacted`，含 2026 年 1 月 1 日施行的《增值税法》及《关税法》）与 4 部国务院暂行条例（`.administrative`：消费税、房产税、城镇土地使用税、土地增值税）；
  3. **《税收征收管理法》第 88 条双轨救济严格分流**：上游 `advanceDispute` 未区分纳税争议与处罚争议；本模块按 `CnLawNational.S.Economic.S012` 第 88 条逐字原文，分轨证明第 1 款纳税争议的“清税/担保 + 复议前置、禁止直诉”与第 2 款处罚/强制/保全争议的“复议/直诉任选”；
  4. **第 31 条第 2 款 3 个月上限与第 32 条 2,000 日临界定理**：锁定省级批准延期缴税不超过 3 个月，以精确 `1/10000 分` 计量按日万分之五滞纳金，并证明满 2,000 日达本金 100%、超 2,000 日突破本金的精确算术临界点（客观记录与《行政强制法》第 45 条第 2 款之实务衔接张力）；
  5. **防御性 `Option` 证据门**：锚定 `corpus/income_tax_law.md` 第 2、6、11 条，专项附加扣除缺失凭证或存在重复扣除时显式返回 `none`，拒绝静默归零。
- **双语映射分片**：`docs/mapping/economic/peer-tax-administration.md` · `docs/en/mapping/economic/peer-tax-administration.md`

---

## 四、本地纯内核核验记录（WSL Lean 4.36.0）

- `lake build CnLaw.Semantics.CivilCommercial.Property.MovableSecurityPriority CnLaw.Semantics.Economic.Taxation.PeerTaxAdministration`：0 错误、0 警告；
- `#print axioms` 全量审计（65/65 公开定理）：全部仅依赖 Lean 4 标准逻辑公理子集 `{propext, Classical.choice, Quot.sound}`（0 `sorryAx`、0 `Lean.ofReduceBool`、0 自定义公理）；
- `scripts/lean_inventory.lean` 原生定理清单与 `scripts/sync_registry.py` 扫描器对账：65/65 精确一致；全库 848 个 Lean 文件扫描 0 `sorry`/0 `admit`/0 `native_decide`/0 自定义 `axiom`；
- 仓库隔离核验流水线：`build_skeleton.py --check`、`sync_registry.py --check-topic`、`build_site.py --check-topic`、`sync_contributors.py --check` 与 WSL Linux `unittest` 套件全项通过，并经 GitHub Actions `verify` 与 `verify-national` 线上全量核验；
- 编码与换行规范：全部 8 个变更文件 UTF-8 无 BOM + LF (`\n`)，零改动冻结的一/二期归档页与受禁全局热点文件。
