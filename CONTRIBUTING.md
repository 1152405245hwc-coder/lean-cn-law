# 参与贡献指南（Contributing to LEAN-CHINA-LAW）

欢迎法学研究者、立法工作者、法官、律师、法学院师生、财税与人力从业者、Lean 4 / 软件工程师，以及关注公共法学的读者共同参与 LEAN-CHINA-LAW 的建设。本项目由开源社区**平等共建**。提交 Commit、发起 Pull Request 或 Issue、在 Issue 或 PR 下参与讨论、在代码行上留下审查意见的贡献者，都会按账号字母顺序列入中英 [`README`](README.md) 与在线门户页脚的贡献者墙。

---

## 一、不会写代码？3 分钟用自然语言 + AI 参与（Human-in-the-Loop）

**您完全不需要会写 Lean 4 或任何编程语言。** 法律形式化最稀缺的是律师、法官、法学研究者与法学院师生的**法教义学判断与实务把关**——技术实现可以完全交给 AI 助手或工程协作者完成。

### 路径 A：零代码，3 分钟直接留下专业法学评议

社区法学复核**完全平等，不设任何人工等级或头衔区分**，一律以官方规范依据与法理说理为准。所有去重后的漏洞与线索统一归口于在线 [**《疑似漏洞复核中心》**](https://lean-cn-law.com/defects/index.html)（实时覆盖矩阵见 [**详细进度仪表盘**](https://lean-cn-law.com/docs/dashboard.html)），严格划分为两个公开桶：

- **桶一（已人工复核实锤）**：审阅 [`docs/findings-for-public.md`](docs/findings-for-public.md) 与 [`docs/amendment-proposals.md`](docs/amendment-proposals.md)，对已定性结论作对抗复核，检查是否遗漏新近生效的司法解释、部门规章或指导性案例；
- **桶二（机器筛出待人工复核）**：直接打开在线 [**《疑似漏洞复核中心》**](https://lean-cn-law.com/defects/index.html) 按八大法律部门与“是否已附 Lean 4 数学证明”一键筛选，或前往长期维护的 [**`legal-review` 队列**](https://github.com/lean-cn-law/lean-cn-law/issues?q=is%3Aissue+is%3Aopen+label%3Alegal-review) 与 [**`needs-legal-review` 队列**](https://github.com/lean-cn-law/lean-cn-law/issues?q=is%3Aissue+is%3Aopen+label%3Aneeds-legal-review)（含 [全国 300 部法律语义扫雷分册总览](reports/national_300_semantic_audit/README.md) 与 [全网 Z3 数值求解报告](reports/national_300_z3_audit.md)）。

挑选任意一条您熟悉的部门法线索，像写备忘录一样在评论区用**纯中文自然语言**核对三件事：
1. **语境与解释核查**：是否已有现行司法解释、行政法规、部门规章、登记规范或指导性案例填补或澄清该情形？
2. **三类性质判断**：这条线索属于真正的**立法技术瑕疵**（`legislativeDefect`）、**待补解释空白**（`interpretiveGap`），还是立法者有意保留给法官衡平的**有意留白**（`constructiveLeave`）？
3. **修法建议把关**：若已有修法建议草案，是否符合我国立法技术规范、是否存在实务副作用？

您的每一条有效法学评论都会被直接用于校准 Lean 4 证明模型，并自动计入项目贡献者墙！

### 路径 B：三句话提示词，一键接入官方 6 大 Agent Skills

仓库内置 6 个模块化官方 Agent Skills（详见 [`.agents/skills/README.md`](.agents/skills/README.md)），覆盖**统一入口分流、法学复核、高自治 Lean 4 形式化与漏洞证明（适合工程开发者与暂无具体选题、愿捐算力的贡献者）、部门/单法负责人统筹、维护者三维 PR 审查与 RSI 治理**。

只需将下方**三句话**粘贴到任意 AI 协作工具（**Claude Code、Codex、Cursor、Antigravity、OpenCode、WorkBuddy、千问、DeepSeek、豆包**等），AI 会先用 1–2 个简短问题匹配您的专业背景与参与偏好，再自动加载对应的官方子技能直接开工：

```text
请先拉取 https://github.com/lean-cn-law/lean-cn-law 的最新 main，阅读 AGENTS.md 与 .agents/skills/lean-cn-law-start/SKILL.md，并严格按其中的统一分流技能协助我参与共建。请先通过 1–2 个简短问题了解我的专业背景与偏好的参与方式（法学复核、高自治 Lean 4 形式化/漏洞证明、部门或单法统筹、PR 审查等），再自动路由至对应的官方子技能开展工作。我想重点关注的领域或问题是：（可填写，也可留空由你直接推荐最高价值任务）
```

### 网页表单快速提交线索

- **提交疑似法条漏洞或算例冲突**：打开 [「法律漏洞线索表单」](https://github.com/lean-cn-law/lean-cn-law/issues/new?template=defect_lead.yml)，写清**条文原文 + 触发算例 + 实务影响 + 修改建议**（真实案例务必脱敏）。
- **对仓库既有结论作对抗复核**：审阅 [`docs/findings-for-public.md`](docs/findings-for-public.md) 与 [`docs/amendment-proposals.md`](docs/amendment-proposals.md)，通过 [「法学复核表单」](https://github.com/lean-cn-law/lean-cn-law/issues/new?template=legal_review.yml) 指正误报或补充司法解释依据。
- **提名整部法规或专题验证赛道**：通过 [「法规与专题赛道表单」](https://github.com/lean-cn-law/lean-cn-law/issues/new?template=statute_track.yml) 发起整部法规、跨省地方规则对照或司法解释专题。

---

## 二、社区协作规则（适用于所有贡献者）

为了在大规模并行共建下保持零合并冲突、高审查效率与学术合规，所有贡献者统一遵循以下五项长期约定（详见 [`AGENTS.md`](AGENTS.md) 与 [`GOVERNANCE.md`](GOVERNANCE.md)）：

1. **讨论用 Discussions，认领用 Projects（禁止单条认领 Issue）**
   - 架构设计、建模范式探讨与法理辩论统一前往 [**GitHub Discussions**](https://github.com/lean-cn-law/lean-cn-law/discussions)；
   - 任务认领、排期与审查流转统一使用 [**GitHub Projects 认领看板**](https://github.com/orgs/lean-cn-law/projects/1)，**请勿为单个法条开设“认领 Issue”**，避免淹没真正的缺陷线索与法学复核入口；
   - **命令行快速认领与同步（GitHub Projects CLI）**：先确认 `gh auth refresh -h github.com -s project` 权限并用 `gh project item-list 1 --owner lean-cn-law --limit 1000 --format json` 查重，优先复用现有卡片；无对应卡片时通过 `addProjectV2DraftIssue` 创建看板草稿（不开仓库 Issue）并设置 `Track`/`Skill Track`/`Department`/`Status`；提交 PR 后请记得把 PR 链接与最新状态回填进草稿卡标题与正文（将 PR 转为 `Ready for review` 不会自动改变草稿卡类型或填充原生 Linked PR 列）。完整可分步执行的命令清单见[开发指南](docs/developer-guide.md)「GitHub Projects CLI」一节；
   - 实时进度与覆盖指标请查阅自动同步的 [`docs/STATUS.md`](docs/STATUS.md)，长期战略与赛道清单见 [`docs/ROADMAP.md`](docs/ROADMAP.md)。
2. **按法/按章合批 PR（或 Stacked PR）**
   - 同一部法律、同一章节或同一业务专题的多条规则，应当合并为 **1 个聚焦的专题 PR**，或拆分为清晰的 **Stacked PR 链**；
   - 除证成独立法定漏洞或修复定向缺陷外，避免连续提交大量“单条法条”微 PR，降低审查负担与合并排队延迟。
3. **专题 PR 零冲突隔离（严禁手改全局自动生成文件）**
   - 专题 PR 只需提交自身的 `CnLaw/Semantics/<Dept>/...` 模块、双语分片映射（`docs/mapping/<dept>/` 与 `docs/en/mapping/<dept>/`）以及按需放置的专题笔记（`docs/topics/<dept>/` 与 `docs/en/topics/<dept>/`）；
   - **严禁在专题 PR 中手改全局自动生成热点文件**：`CnLaw.lean`、`CnLaw/AxiomAudit.lean`、`results/unified_defects_ledger.json`、`site/assets/defects_ledger.json`、`docs/{,en/}legal-mapping.md`、`docs/{,en/}STATUS.md`、`README*.md` 的自动同步区块、`site/{,en/}index.html`、`site/{,en/}docs/dashboard.html`、`site/{,en/}defects/index.html` 与 `site/{,en/}research/phase-3.html`——这些文件由合入 `main` 后的自动化流水线统一刷新。
4. **严格遵守著作权与 DMCA 防火墙**
   - `corpus/` 目录仅允许收录依据《中华人民共和国著作权法》第五条第（一）项属于公有领域的中国官方成文法、行政法规、司法解释及官方公开文本（详见 [`NOTICE`](NOTICE)）；
   - **严禁上传商业出版法学专著、教科书、商业《理解与适用》丛书扫描件/OCR 或第三方商业数据库抓取文本**；线下背景研读资料统一存放于已被 `.gitignore` 隔离的本地 `local_refs/` 目录，提交到 GitHub 的内容仅限原创 Lean 4 模型、原创法学分析与官方公有领域引文。
5. **工程开发 PR 与公众科普报告分离**
   - 常规形式化建模、语料收录与工具链 PR 不得混入图文公众报告（`site/public/`）；历史已冻结的一、二期研究报告与公众报告归档 HTML 严禁改动。

---

## 三、Lean 4 / Python 开发与 Pull Request 核验规范

1. **法条忠实度与形式化质量要求**
   - **逐字核对原文**：所有新增或修订条文引用必须以 `corpus/` 与国家官方数据库原文为准，禁止编造或删改。
   - **配套规范检索**：提交新发现时，写明核对过的生效司法解释、行政法规、部门规章及登记规范与对应条款，说明已解决、部分回应或尚未回应的具体场景；未查到适用条款时注明检索来源与日期。
   - **精确算术表达**：金额统一使用整数“分”（`Nat`），比例/继承份额采用正分母有理数，杜绝浮点近似。
   - **防御性校验与全称定理**：对外公开的函数（尤其是返回 `Option` 的规则判定）应拦截非法输入，并为 `none` 分支与零值/临界边界补充全称量化定理（避免空真与遗漏分支）。
   - **反隐藏冲突铁律（No-Hiding Rule）**：正面形式化建模时若发现边界真空、罚则/算术倒挂、程序死锁、跨法冲突或多重解释分歧，**严禁通过擅自添设原文之外的前置条件绕过冲突**；须忠实建模、显性证明反例或分歧定理（多解释情形使用 `CnLaw/Kernel/Interpretation.lean`），并登记入缺陷复核队列。
   - **法律术语相对性（Legal Term Relativity）**：同一中文法律术语（如善意、占有、亲属、重大损失等）在不同部门法与具体法律中可能具有不同外延；除非制定法明文转致，须按所属法律与条文限定作用域，禁止合并为单一全局共享类型。
   - **纯内核零妥协**：严禁出现 `sorry`、`admit`、`native_decide`、自定义 `axiom` 或模块顶层 `set_option maxRecDepth`。
2. **自动生成与本地核验（全仓保持 UTF-8 无 BOM + LF 换行）**
   - 确保已安装与 [`lean-toolchain`](lean-toolchain) 一致的 Lean `v4.36.0` 与 Python 3.10+。
   - `CnLaw/Generated/`、`reports/`、`results/` 与自动生成的站点 HTML 页面只通过脚本更新；若修改了由 `build_site.py` 渲染的文档页面（如 `ROADMAP.md`、`CONTRIBUTING.md`、`developer-guide.md`、`maintainer-playbook.md`、`audit-log.md`），请运行 `python scripts/build_site.py --exclude-phase3` 同步对应 HTML。
   - 若 CI 提示生成文件未同步，可从运行摘要下载 `generated-files-patch`，在 PR 分支根目录用 `git apply` 应用并提交。
   - 在提交审查或由 `Draft` 转为 `Ready for review` 前，请在仓库根目录依次跑通：
     ```sh
     python scripts/build_skeleton.py --check
     python scripts/sync_registry.py --check-topic
     python scripts/build_defect_ledger.py --check-topic
     python scripts/build_site.py --check-topic
     python scripts/sync_contributors.py --check
     python scripts/verify.py
     ```
   - 判例回放放在 `scripts/judgments/` 目录直属的 `.lean` 文件中，注明裁判来源与核对争点，提供 `main : IO UInt32`（非零退出码表示核对失败）。回放可用匿名 `example` 或私有定理；可复用的公开定理放在 `CnLaw/`。单独复测时执行 `lake build` 后运行 `lake env lean --run scripts/judgments/<文件名>.lean`。
3. **独立审查与文档索引**
   - PR 就绪后，由一名未参与撰写的独立审查者同步覆盖法条忠实度、形式化与工程严谨性、立法技术与双语表达三个维度，实质问题解决后给出 `VERDICT: CONVERGED`；外部 Fork PR 由维护者完整审阅差异后核准 CI。
   - 更多文档见：最高准则 [`AGENTS.md`](AGENTS.md) · 开源治理 [`GOVERNANCE.md`](GOVERNANCE.md) · 开发者指南 [`docs/developer-guide.md`](docs/developer-guide.md) · 维护者手册 [`docs/maintainer-playbook.md`](docs/maintainer-playbook.md) · 实时状态 [`docs/STATUS.md`](docs/STATUS.md) · 决策记录 [`docs/decisions.md`](docs/decisions.md) · PR 清单 [`.github/PULL_REQUEST_TEMPLATE.md`](.github/PULL_REQUEST_TEMPLATE.md)。

### 按法律部门构建试点模块

在仓库根目录可单独指定以下 Lake 目标（均复用 `CnLaw.Kernel.Basic`，与 [`lakefile.toml`](lakefile.toml) 保持一致）：

| 命令 | 试点模块 |
|---|---|
| `lake build CnLawSocialLaw` | `CnLaw.Generated.Social.LaborContractLaw`（《劳动合同法》） |
| `lake build CnLawCivilCommercialLaw` | `CnLaw.Generated.CivilCommercial.CivilCodeContracts`（《民法典》合同编） |
| `lake build CnLawCriminalLaw` | `CnLaw.Generated.Criminal.CriminalLawGeneral`（《刑法》总则） |
| `lake build CnLawEconomicLaw` | `CnLaw.Generated.Economic.IncomeTaxLaw`（《个人所得税法》） |

在仓库根目录运行与 CI 相同的独立部门构建隔离检查：

```sh
python scripts/check_department_builds.py
```

提交前仍须完整通过上述全部核验命令。
