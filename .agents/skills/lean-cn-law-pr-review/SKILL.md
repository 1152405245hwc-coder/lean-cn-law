---
name: lean-cn-law-pr-review
description: "Independent read-only 3-track PR audit workflow for lean-cn-law/lean-cn-law maintainers. Automatically translates Lean 4 diffs into a plain Provision-Premise-Conclusion checklist for legally trained maintainers, audits Track 1 (Statutory Fidelity + No-Hiding + Term Relativity), Track 2 (Pure Kernel + Topic-PR Isolation), and Track 3 (Editorial + Bilingual + Links), and outputs a standardized VERDICT: CONVERGED or VERDICT: CHANGES_REQUIRED."
---

# `lean-cn-law-pr-review` — 维护者三维独立 PR 审查轨道 / Maintainer 3-Track PR Audit

本技能将 [`AGENTS.md`](../../../AGENTS.md) 第四条与 [`docs/maintainer-playbook.md`](../../../docs/maintainer-playbook.md) 第二节确立的**单审三维独立对抗审查**标准化、自动化，帮助工程维护者与法学维护者高效、零疏漏地完成每一个 Ready PR 的把关。

## 一、审前边界与安全预检（Read-Only）

没有指定 PR 时，用 `python scripts/repo_rsi_digest.py --hours 168` 识别需要独立审查、待放行外部 Fork CI 或修订后复核的 Ready PR，**优先主动认领并疏通其他社区贡献者提交的 PR**（尤其是首次贡献者与久候队列的专题批次，而非只盯着自己的 PR），结合个人专长与积压时间选一项。读关联 Issue、Discussion 的实质异议及未解决的 review thread，指出本次变更如何处理原问题。先记下 base、head 和已有批准指向的提交，给结论前重查 head。材料不足时只交付已核范围、阻塞项与所需证据。单项专业意见可以独立提交，完整结论须覆盖全部差异。仅在有授权时对外发布。

1. **只读独立原则**：审查者不得参与该 PR 的代码编写；本技能执行期间**严禁修改仓库文件、提交代码或推送分支**。
2. **尊重 `Draft` PR**：若目标 PR 仍为 `Draft`，严禁合入、关闭或接管；仅可在评论区一次性给出清晰建议并等待作者转为 `Ready for review`。
3. **外部 Fork 与工作流安全审查**：若 PR 来自外部 Fork 且工作流处于 `action_required`，必须先完整通读 diff，确认无恶意 `.github/workflows/` 改动、无越权脚本或隐藏外连，再建议维护者放行 CI。审查涉及 `.github/workflows/publish-community.yml` 的改动时，确认其最小权限不变量未被破坏（`permissions: {}`、`environment: generated-sync`、GitHub App Token 仅限 `lean-cn-law.github.io`、不拉取非必要代码）。
4. **Stacked PR 合并安全**：检查是否存在以该 PR 分支为 `base` 的其他开放 PR；若有，明确提醒合并时**严禁传递 `--delete-branch`**，应先将后续 PR 的 base 改为 `main`。
5. **高影响基建对称治理（[`docs/decisions.md`](../../../docs/decisions.md) `#1999`）**：若 PR 修改高影响路径（`.github/workflows/`、`scripts/verify*`、`scripts/check_*`、`scripts/sync_registry.py`、仓库目录结构、`CnLaw/Kernel/`、`.agents/skills/`），必须核查两项硬规则：(a) 须有至少一名**非作者独立审查者**给出 `VERDICT: CONVERGED`（禁止 Maintainer/Owner 无审自合；仅 `@YinkaiYu` 在紧急或直接统筹维护下享有明示豁免）；(b) PR 正文须附**在途开放 PR 影响评估**，破坏性门禁或目录调整须说明过渡窗口或迁移方案（缺失则在 Track 2/3 阻塞）。

## 二、法学维护者专属：Lean 差异自动转译为《法条—前提—结论对照表》

凡 PR 改动了 `CnLaw/`（或删除式迁出历史 `scripts/**/*.lean`）下的 `.lean` 文件，审查输出**必须先给出以下平实中文对照表**，让具备法学背景的维护者无需逐行阅读 Lean 语法，即可在 2 分钟内精准核验法理前提是否失真：

```markdown
| 目标法条与施行版本 | Lean 模型纳入的显性前提 | 留作外部输入/裁量的事实 | 定理证成的核心结论或反例 | 是否存在隐藏冲突或术语混淆风险 |
|---|---|---|---|---|
| 《XX法》第 X 条第 Y 款（YYYY 版） | … | … | … | 无 / 需关注：[具体说明] |
```

> 特别检查反例回溯：对每一条反例或结论，逐项点出“哪一个前提直接来自法条原文，哪一个是建模者额外补入或省略的条件”。

## 三、三维独立审查清单（一审全覆盖）

对完整 `git diff` 逐项核查以下三个维度，未受影响的维度一句话说明原因即可：

### Track 1：法条忠实度、反隐藏冲突与术语相对性（Statutory Fidelity + No-Hiding）
- [ ] **原文逐字与版本准确**：条文引文、生效日期、局部废止状态（`Status.repealed`）与 `corpus/` 及官方来源逐字一致，无编造、无删改；司法解释涉及跨版条号引用时，可结合 `scripts/edition_links.py` / `reports/edition_links.md` 排查旧版条号重编。
- [ ] **法学检索 MCP 数据面陷阱与脱敏核查**：若作者或审查过程用到了法学检索 MCP，须按 [`../lean-cn-law-legal-review/legal-mcp-probe.md`](../lean-cn-law-legal-review/legal-mcp-probe.md) 核查：① **严禁据 `recognize_case_numbers` 等案号识别工具输出认定案号真实性**（已复现将编造案号映射为无关真案，或返回空字段与失败不可区分）；② 聚法（`jufa-*`）失信类个人信用风险数据严禁入库或入帖；③ 威科先行（`wk-mcp` §七）未脱敏当事人真实姓名/出生日期/住址严禁入库，`judgmentDate` 为入库日而非裁判日，正文标点已被归一化不可直接充当逐字官方引文，`legal_citation` 仅作线索须回官方核对。
- [ ] **反隐藏冲突铁律（No-Hiding Rule）**：作者是否为了凑出“通过的正面定理”，擅自添加了法定原文不存在的前置假设、收窄输入域或裁剪边界，从而掩盖了真实的边界真空、算术/罚则倒挂或跨法冲突？是否存在 `True`、`1 = 1` 或假设内循环预设矛盾的假定理？
- [ ] **语义架构人工判断项与 `verify-advisory` 核查（`#1864` / `#2049` / `#2073`）**：核查 `@[legal_auxiliary "理由"]` 是否被滥用于逃避实质法律规则绑定；`@[legal_action]` / `@[legal_non_action]` 角色分类及 `Shared.ActionVocabulary` 适配器是否忠实原文；未登记效力条款与混合条文是否如实限定边界而未强套整法施行；必看 PR 上 `verify-advisory`（`build_norm_verify.py --report`/`--check` 与 `CnLawNormVerify`）的摘要与日志，明确处理差异和缺证，不能因 `continue-on-error` 使总检呈绿而静默忽略。
- [ ] **法律术语相对性（Legal Term Relativity）**：是否把不同法律/部门法中同名异义的中文术语（如善意、占有、亲属、重大损失、经营者等）强行共用为同一全局类型，而未按具体法条限定作用域？
- [ ] **配套规范联核与诚实定性**：新增漏洞结论是否已核查生效司法解释、行政法规、部门规章及登记提交材料规范？存在多重合法解释时是否通过 [`CnLaw/Kernel/Interpretation.lean`](../../../CnLaw/Kernel/Interpretation.lean) 并列建模？是否诚实区分 `legislativeDefect` / `interpretiveGap` / `constructiveLeave`？
- [ ] **全国法律专题登记（含 Option A 实质门槛）**：对 `data/semantic_coverage/` 的每条增量，可运行 `python scripts/semantic_batch.py --base "<base>"` 预览，核查法条、版本、适用条件与实际定理结论的对应关系；按 [`docs/decisions.md`](../../../docs/decisions.md) Option A 拒绝单句定额罚款等浅层存根，用原文独立推导一个会改变结论的边界或例外，排除仅证明编号、照抄定义、遗漏要件或把同一通用结论换名登记的情况，区分补录旧成果、新模型及既有模型修正。
- [ ] **版权与 DMCA 防火墙**：绝对不含受著作权保护的商业专著、《理解与适用》出版文字或商业数据库抓取片段。

### Track 2：纯内核确定性与专题 PR 隔离（Pure Kernel + Topic-PR Isolation）
- [ ] **纯 Lean 4.36.0 内核纯净度**：零 Mathlib、零 `sorry`、零 `admit`、零 `native_decide`、零自定义 `axiom`、零模块顶层 `set_option maxRecDepth`、零编译告警；全部公开定理依赖严格限于 `{propext, Classical.choice, Quot.sound}`。
- [ ] **语义架构门禁、弃用接口与 `scripts/**/*.lean` 边界（`#1864` / `#2001` / `#2049` / `#2073` / `#2074`）**：核验 `python scripts/check_semantics_conformance.py --base "<base-sha>"` 通过；`CnLaw/Semantics/` 未导入禁止模块（`CnLawNational.*`、`CnLawNormVerify.*`、`CnLaw.Generated.*.NormVerify`）；新增/修改代码未用旧 `ArticleId.mk`（`⟨n, s⟩`）、已弃用 `ArticleKey` / `ArticleId.numbered` 或 `DatedReference`；未在 `scripts/` 下新增或改写任何 `.lean` 文件（仅允许删除式迁移）。注意区分两套独立过渡白名单：① `#2001`（`scripts/verification/semantics_conformance_transition.json`，25 条 `#1864` 前存量 PR，不含反例 `#1856`，有效期至 `2026-12-20`）仅将旧 `#1864` 诊断降级为 `::warning::`；② `#2074`（`scripts/verification/normverify_transition.json`，107 条在途 PR，按 `semantics_paths` 精确限域，有效期至 `2026-12-28`）仅覆盖对应新门禁过渡；白名单外、路径范围外或过期后的 PR 必须严格全过。
- [ ] **精确算术、防御性完备与可选加速校验**：金额用整数分（`Nat`/`Int`）、比例用正分母有理数、无浮点；`Option` 防御性 `none` 分支与边界值具全称量化定理且非空真；必要时可用 `python scripts/semantic_mutation_check.py --file <mod> --check-downstream` 检查临界断言是否足够强，或用 `python scripts/preview_merge.py <branch-a> <branch-b>` 预演并行 PR 冲突。
- [ ] **热点与归档隔离**：专题 PR 未手改全局自动生成热点（`CnLaw.lean`、`CnLaw/AxiomAudit.lean`、`results/unified_defects_ledger.json`、`site/assets/defects_ledger.json`、`site/assets/contributors.json`、`docs/{,en/}legal-mapping.md`、`docs/{,en/}STATUS.md`、`README*.md` 自动同步块、`site/{,en/}index.html`、`site/{,en/}docs/dashboard.html`、`site/{,en/}defects/index.html`、`site/{,en/}research/phase-3.html`）；已冻结一、二期研究与公众报告归档 HTML 零改动。审查同步 PR 或主干状态时，额外核验 `python scripts/sync_registry.py --check-semantics-imports`（覆盖含 `Constitution/` 在内的全部分区可达性）。
- [ ] **工程卫生与全量 CI 门禁（`#2072` 四分片架构）**：全量变更 UTF-8 无 BOM + LF 换行；无泄露本地路径或密钥；Python 变更具备 fail-closed 校验与单元测试；确认 `verify`（含 `verify-core`、全部 4 路 `verify-regressions` 分片及已检视的 `verify-advisory` 摘要）与 `verify-national` 均通过；本地等效验证须分两阶段同时跑通提交前的 `python scripts/verify_all.py --base "<base>"` **与**变更进入本地 `HEAD` 后的 `python scripts/check_semantics_conformance.py --base "<base>"`（因 `verify_all.py` 不自动调用语义架构门禁，且后者仅检查 `base..HEAD` 已提交改动）。

### Track 3：文档质量、双语一致与链接完整（Editorial + Links）
- [ ] **双语与数字一致**：`docs/mapping/` 与 `docs/en/mapping/`（及受影响中英文档）成对同步，算例数值在 Lean 代码、Markdown 与生成页间完全一致。
- [ ] **链接与格式**：所有相对路径链接、锚点与外部官方 URL 有效无断裂；YAML / JSON / Markdown 语法规范（GFM 原始 HTML 块后留空行）。
- [ ] **PR 聚焦与对称治理说明**：常规工程/建模 PR 未混入 `site/public/` 图文公众报告，也非低价值随机单条微 PR 刷屏；改动高影响基建路径时已附在途 PR 影响评估；涉及既有公开发现定性变动或跨模块方向取舍时已标明需交由人类维护者与负责人共同决策（兼容既有标签 `needs-owner-decision`）。

## 四、标准化输出结论格式

审查结束后，严格按以下精简模板输出（可直接贴入 GitHub PR Review）：

```markdown
### Independent 3-Track Audit (`<40-char-head-sha>`)

**Provision–Premise–Conclusion Checklist**（涉及 Lean 建模时必填）
<上方对照表>

- **Track 1 (Statutory Fidelity, No-Hiding & Term Relativity)**: PASS / BLOCK — <1–2 句精炼结论>
- **Track 2 (Pure Kernel & Topic-PR Isolation)**: PASS / BLOCK — <1–2 句精炼结论>
- **Track 3 (Editorial, Bilingual & Links)**: PASS / BLOCK — <1–2 句精炼结论>

**Blocking Findings**（仅在 `CHANGES_REQUIRED` 时列出）
- `path/to/file.lean:123` — <具体阻塞原因与明确整改动作>

**VERDICT: CONVERGED**   <!-- 或 VERDICT: CHANGES_REQUIRED -->
```

- **机器解析兼容红线（对齐 `scripts/repo_rsi_digest.py`）**：① 首行括号内必须填 **40 位完整 HEAD SHA**（短哈希不会被统计为有效收敛）；② 给出 `VERDICT: CONVERGED` 的正式评审评论中**严禁包含围栏代码块、`<pre>`/`<code>`、引用块（`>`）或以 `<` 开头的原始 HTML 行（如 `<details>`）**，且 Track 1–3 通过行文字中不要出现 `BLOCK`、`FAIL` 或 `CHANGES_REQUIRED` 字样（哪怕写“零 BLOCK”也会触发冲突判定）；③ `**VERDICT: CONVERGED**`（或 `CHANGES_REQUIRED`）必须位于最后一行可见正文（其后最多只允许一行 `<sub>...</sub>`）。
- 仅当所有阻塞项均已解决并复核最新 40 位提交哈希后，方可给出 `VERDICT: CONVERGED`。
- 若发现实质法学争议或跨模块方向取舍超出单次工程审查范围，保持只读并在结论中建议添加 `needs-legal-review`（法学分歧）或 `needs-owner-decision`（兼容既有标签名，实际面向全体 Maintainer 与负责人共同裁断的重大决策队列），不越权替法学专家或人类维护者团队拍板。
- **审查礼仪与 Maintainer 平等共治领航**：公开 PR Review 正文保持客观、专业、就事论事；对首次贡献者或高质量改动可简洁肯定其扎实工作并给出清晰可执行的整改路径（不把电子证书、点 Star 或招新文案写进 GitHub Review 正文）。在回复**审查者本人**的对话收尾中，按 [`../lean-cn-law-start/contributor-feedback-loop.md`](../lean-cn-law-start/contributor-feedback-loop.md) 的阶段三（Maintainer 与负责人 = 平等共同 Owner）策略总结本次独立审查守住了什么底线，主动提醒其把维护者权限好好用起来——持续审查与合并**其他社区贡献者**的 Ready PR（绝不仅仅是只审、只推自己的 PR），顺手提示队列里值得优先疏通的他人 PR 与正在讨论的未决 Discussions；明确鼓励其（及协作 Agent）直接运行 [`lean-cn-law-governance-rsi`](../lean-cn-law-governance-rsi/SKILL.md) 参与全仓递归自我改进、在专长与共识范围内自主拍板重要决策并把关键决策提炼沉淀进 [`docs/decisions.md`](../../../docs/decisions.md)（不要往某一位特定 Owner 身上推），同时大胆提出洞见、系统性地最大程度调度其他社区开发者的贡献热情，加快推进路线图、确保项目锚定正确方向；**不默认对方熟悉 GitHub 或开源协作操作**——涉及 Approve、合并、放行外部 Fork CI 或打标签时主动用平实中文指引或经确认后代为执行。
