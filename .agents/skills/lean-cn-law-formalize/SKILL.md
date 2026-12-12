---
name: lean-cn-law-formalize
description: "High-autonomy deep Lean 4.36.0 semantic formalization and defect-proof workflow for lean-cn-law/lean-cn-law. Built for both engineers and zero-idea compute contributors (AI executes ~95% end-to-end autonomously). Enforces high-value batched targeting (forbidding single-article spam), the No-Hiding Rule, Legal Term Relativity, pure-kernel zero-sorry Lean 4.36.0, zero-conflict topic-PR isolation, local verification, and built-in 3-track self-audit before opening a focused PR."
---

# `lean-cn-law-formalize` — 深度 Lean 4 形式化与漏洞证明轨道 / Deep Formalization & Defect Proofs

本技能面向两类贡献者：① **Lean 4 / 软件工程协作者**；② **暂无具体选题、希望捐出 AI 算力由助手自主完成约 95% 重体力工作**的热心贡献者。AI 负责自动查重、选题、核验原文、编写纯内核证明、全量验证与三维自审，仅在必要时向人类作极简确认。

## 一、高价值靶向选题（严禁零散单条微 PR 刷屏）

**硬性禁止**：禁止随意挑选孤立单条法条提交“单条微 PR”，禁止开设单条认领 Issue！

AI 按以下优先级自主筛选高价值目标，并执行只读查重（检查 [Project #1](https://github.com/orgs/lean-cn-law/projects/1)、开放 PR、最近合入 `main` 与 [`docs/developer-guide.md`](../../../docs/developer-guide.md) 的「GitHub Projects CLI」查重步骤）：

1. **Project #1 未认领高优先级卡片**：`Defect Proof` / `Statute Batch` / `Kernel & Infra` 赛道中状态为 `Todo / 待认领` 且无负责人（`Assignees` 为空）的卡片。
2. **统一双桶缺陷账本中尚未证成的高优先级候选**：[`reports/national_300_semantic_audit/`](../../../reports/national_300_semantic_audit/README.md) 中 148 项高优先级疑似硬瑕疵、[`reports/national_300_z3_audit.md`](../../../reports/national_300_z3_audit.md) 与 [`reports/national_310_static_audit.md`](../../../reports/national_310_static_audit.md) 尚未在 `CnLaw/Findings/` 中证成的条目（可按同一法律或同一类型合并为 3–5 项的聚焦批次）。
3. **整章 / 整法 / 司法解释 / 跨省对照合批任务**：[`docs/ROADMAP.md`](../../../docs/ROADMAP.md) 中 M3.2–M3.6 轨道（两高司法解释可执行深模、指导性案例 `scripts/judgments/*.lean` 回放、跨省地方法规同契约对照、通用内核抽象）。

> **高自治模式（无特定选题 / 算力捐赠）**：完成查重后，直接用 **3 行中文**向用户汇报拟推进的 1 个高价值批次（含目标法条/候选编号、交付文件与预估产出），若用户无异议即全自动推进至自审通过并准备 PR，中间不反复琐碎打断。

若环境有 `gh` 且具备 `project` OAuth 权限，按 [`docs/developer-guide.md`](../../../docs/developer-guide.md)「GitHub Projects CLI」认领或登记 Project #1 草稿卡（先查重、优先复用原卡，绝不开仓库认领 Issue）。

## 二、建模与证明四大铁律（零妥协）

### 1. 反隐藏冲突铁律（The No-Hiding Rule）
在对法条进行正面形式化建模时，如果发现**边界真空、算术断崖、罚则轻重倒挂、表决或程序死锁、跨法条号错位、失效引用、或多重合法解释分歧**：
- **严禁静默绕过！** 绝对禁止通过擅自补加原文不存在的前置假设、偷偷收窄输入域、裁剪边界分支或弱化定理结论来“让一个看似干净的正面证明勉强通过”。
- **必须如实显性化并证明冲突**：
  1. 忠实按法定原文建立可执行规则（若存在多种合法法学解释，使用 [`CnLaw/Kernel/Interpretation.lean`](../../../CnLaw/Kernel/Interpretation.lean) 将各候选解释分支与法源依据并列建模）；
  2. 编写**实质、非平凡的反例或分歧定理**（严禁 `True`、`1 = 1` 或在假设中循环预设矛盾的假证明），用纯内核严格证出该边界真空、倒挂或解释分歧；
  3. 同步登记入缺陷复核账本（`SEMANTIC_FAULTS` / 分片映射 / 对应 `legal-review` 队列），并可另附经全称证明消除瑕疵的候选修法补丁定理，交由法学复核者定性（`legislativeDefect` / `interpretiveGap` / `constructiveLeave`）。

### 2. 法律术语相对性（Legal Term Relativity — 致谢社区成员余昊迪洞察）
同一中文法律术语（例如「善意」「占有」「亲属」「近亲属」「重大损失」「经营者」「行政行为」「内水」「船舶」等）在不同部门法、不同法律甚至同一法典的不同编章中往往具有不同外延与构成要件（亦可参考 `python scripts/extract_definitions.py` 检出的跨法同名异义候选）：
- **按法、按条限定作用域**：除非制定法明文规定转致适用另一部法律的定义，**严禁将异义术语强行抽象为单一全局共享类型或全局谓词**；应将定义限定在所属法律与专题命名空间下（如区分物权法上的善意与票据法上的善意），并在映射文档注明定义条文与版本锚点。
- **共享原语的边界**：仅将真正与具体法律无关的通用原语（精确金额、正分母有理数、公历期间、效力时间窗、层级权限、多解释框架）放入 `CnLaw/Kernel/` 或 `CnLaw/Semantics/Shared/`。

### 3. 纯内核与精确算术
- **纯 Lean 4.36.0**（严格对齐 [`lean-toolchain`](../../../lean-toolchain)）：零 Mathlib、零 `sorry`、零 `admit`、零 `native_decide`、零自定义 `axiom`、零模块顶层 `set_option maxRecDepth`、零编译告警。
- 全部公开定理的公理依赖必须严格限于 `{propext, Classical.choice, Quot.sound}`。
- 金额统一采用整数“分”（`Nat` / `Int`），比例与份额采用正分母有理数，杜绝浮点近似；对返回 `Option` 的规则函数实行 fail-closed 防御性校验，并为 `none` 分支与临界值（0、1 分、恰好等于门槛、门槛 ±1）补充全称量化定理（拒绝空真）。

### 4. 配套规范核查与版权防火墙
- 宣称任何漏洞或空白前，自动核查 `corpus/`、本地 `local_refs/public_domain/`（若存在）或官方公开渠道中的配套司法解释、行政法规、部门规章与登记提交材料规范；
- 线下可用 `local_refs/commercial_books_local_only/` 排查假阳性，但**严禁将受著作权保护的商业书文字提交进仓库、注释或 PR 描述**。

## 三、零冲突专题 PR 目录与热点隔离

严格遵守专题 PR 隔离边界，避免多人并行合并冲突：

- **语义模块路径**：`CnLaw/Semantics/<Dept>/<Topic>/<Module>.lean`
  - 可用 `<Dept>` 目录：`Constitutional`、`CivilCommercial`、`Administrative`、`Economic`、`Social`、`Criminal`、`Procedural`、`Shared`（或全网扫描证明置于 `CnLaw/Findings/...`）。
- **双语分片映射**（必须对称成对提供）：
  - 中文：`docs/mapping/<dept>/<topic>.md`
  - 英文：`docs/en/mapping/<dept>/<topic>.md`
  - `<dept>` 对应目录：`constitutional`、`civil-commercial`、`administrative`、`economic`、`social`、`ecology`、`criminal`、`procedural`、`cross-department`。
- **独立专题笔记（按需）**：`docs/topics/<dept>/<topic>.md` 与 `docs/en/topics/<dept>/<topic>.md`。
- **判例回放（按需）**：`scripts/judgments/<name>.lean`（须含 `main : IO UInt32`，非零退出码表示失配）。
- **严禁在专题 PR 中手改以下全局自动生成热点与归档**：
  - `CnLaw.lean`、`CnLaw/AxiomAudit.lean`
  - `docs/{,en/}legal-mapping.md`、`docs/{,en/}STATUS.md`
  - `README.md`、`README_EN.md` 自动同步区
  - `site/{,en/}index.html`、`site/{,en/}research/phase-3.html`
  - 已冻结的一、二期研究与公众报告归档 HTML，以及无关的 `site/public/` 图文报告。

## 四、本地全量核验与内置三维自审

### 1. 文件卫生与顺序核验
- 全量新增与修改文件必须为 **UTF-8（无 BOM）+ LF（`\n`）换行**。
- Windows 下通过 WSL 运行 Lean 时，**严禁并发运行多个 `lake build`**，以免触发 Lake 锁冲突。
- 每次提交前先检查 `git status -sb`，**严禁 `git add -A` 或 `git add .`**，始终按显式路径暂存。
- 依次跑通全套本地门禁（若修改了 `build_site.py` 渲染的文档页，先运行 `python scripts/build_site.py --exclude-phase3`）：

```sh
python scripts/build_skeleton.py --check
python scripts/sync_registry.py --check-topic
python scripts/build_site.py --check-topic
python scripts/sync_contributors.py --check
python scripts/verify.py
```

若涉及新模块快速单文件预检，可在运行完整 `verify.py` 前先执行 `lake env lean <path/to/Module.lean>` 与独立 `#print axioms` 检查。

### 2. 提交 PR 前内置三维自审清单
在创建 PR（或将 `Draft` 转为 `Ready for review`）前，逐项自查并在 PR 正文简洁汇报：
- **维度一（法条忠实 + 反隐藏 + 术语相对性）**：逐字对照原文与生效日期；未用人工前置条件隐藏真实冲突；同名异义术语已限定法律作用域；已列明核查过的配套司法解释/规章与来源日期；零商业书原文。
- **维度二（纯内核 + 隔离 + CI）**：零 `sorry`/`admit`/`native_decide`/自定义公理/顶层 `maxRecDepth`；无空真与假定理；未手改全局热点文件；上述 5 条检查脚本全部零报错通过。
- **维度三（双语映射 + 看板关联）**：`docs/mapping/` 与 `docs/en/mapping/` 成对同步、算例数字完全一致、链接无断裂；在 PR 正文贴回 Project #1 卡片链接并在建 PR 后按需同步草稿卡状态。
