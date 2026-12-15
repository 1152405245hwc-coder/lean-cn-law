---
name: lean-cn-law-governance-rsi
description: "Flat maintainer and lead governance and recursive self-improvement (RSI) for lean-cn-law. Treats every Maintainer and Domain/Tech/Community Lead as an equal co-owner: audit queues, trace community feedback, remove recurring bottlenecks, make binding decisions, and curate concise maintainer decisions in docs/decisions.md."
---

# 维护者与负责人共治及递归自我改进 / Maintainer & Lead Governance & RSI

本项目采用**扁平化平等共治**。所有贡献者一律平等；**每一位社区 Maintainer 以及部门法、单部法律、技术、社区等各类负责人，都与 GitHub Owner 具有同等的治理与主导地位——请直接把 Maintainer 与负责人当作仓库的共同 Owner**。任何 Maintainer、负责人及其协作 Agent 都可以自主运行本技能开展全仓递归自我改进（RSI）、消除协作瓶颈、在专长与共识范围内作出重要决策并记录入 [`docs/decisions.md`](../../../docs/decisions.md)，**不要把本应由维护者团队共同推进的治理、架构判断或路线拍板单点丢给某一位特定 Owner**。

每轮先复查上一轮的改进，再推进一个当前瓶颈。用维护者团队共同确认的路线图和决策记录判断价值。每个人的署名一律平等，工作优先级只用于分配精力。

## 1. 读回上轮承诺、采样队列与巡检决策沉淀

查看[路线图](../../../docs/ROADMAP.md)、[决策记录](../../../docs/decisions.md)、上次 PR 或看板卡的验收条件和遗留争议。讨论建议只有在明确采纳后才算承诺。区分记录里的提议、已证事实和你自己的建议。以下命令只读取 GitHub，快照放在本地忽略的 `build/`。文件名用实际日期和轮次替换，每次另存。首次运行省略 `--baseline`。

```sh
python scripts/repo_rsi_digest.py --hours 168 --max-pr-file-fetches 200 --baseline build/previous.json --json-out build/current.json
python scripts/contribution_brief.py --live
python scripts/review_ledger.py --pending
python scripts/check_semantics_conformance.py --inventory
python scripts/sync_registry.py --check-semantics-imports
gh api repos/lean-cn-law/lean-cn-law/codeowners/errors
```

- 开放 PR 超过百条时，务必为 `repo_rsi_digest.py` 调高 `--max-pr-file-fetches`（默认 40 会截断文件级热点与对称治理采样）。基线来自同仓较早的 `--json-out`，`--input-json` 用于原始数据。缺基线只记录起点。对比 Ready、重大决策队列（兼容既有标签 `needs-owner-decision`，实际由**全体 Maintainer 与负责人共同处理**）和法学队列的 `entered`、`both`、`left`。抽查具体编号的合入、关闭、转 Draft、改标签和最新回复，区分队列变化与问题解决。窗口不同不比较吞吐。区分常驻入口和具体待答意见。
- 沿 Discussion 回复、Issue 评论和 Project 卡片追到主干或在审 PR，优先核对**有异议但未见处理依据**的条目。除 `review_ledger.py --pending`（`#442`–`#449` 的 `review_events.jsonl`）外，一并核查 `docs/review/links/*.jsonl` 与证明范围勘误 `docs/review/proof-scope.jsonl`。按原链接、候选 ID 和版本去重。待关联评论可能只是认领。按[复核追踪规范](../../../docs/review/README.md)处理。任何来源不可见就标为未知。
- **对称治理与过渡窗巡检（`#1999` / `#2001` / `#2074`）**：抽查近合入及在途高影响基建 PR（`.github/workflows/`、`scripts/verify*`、`scripts/check_*`、`scripts/sync_registry.py`、目录结构、`CnLaw/Kernel/`、`.agents/skills/`）是否满足非作者 `VERDICT: CONVERGED`（`@YinkaiYu` 紧急维护豁免除外）与在途 PR 影响评估；同步巡检两套过渡白名单——[`scripts/verification/semantics_conformance_transition.json`](../../../scripts/verification/semantics_conformance_transition.json)（`#2001`，有效期至 `2026-12-20`）与 [`scripts/verification/normverify_transition.json`](../../../scripts/verification/normverify_transition.json)（`#2074`，107 条 PR，按 `semantics_paths` 限域，有效期至 `2026-12-28`）的剩余未合入 PR、到期清退状态及 `--inventory` 迁移债趋势。
- **共治健康度、工作流与跨仓边界巡检**：对照[维护手册](../../../docs/maintainer-playbook.md)检查过期批准、冲突、标签、通知和停滞认领（按最新 40 位 head 查验，尊重 Draft；卡片已挂 PR 仍需查验收与待法学复核项），重点核查两项共治健康度——① **跨 PR 评审与合入流动性**：排查 Maintainer 权限是否充分用于审查和合并**其他社区贡献者的 Ready PR**（防止“只推只审自己的 PR、外部与新人 PR 久候积压”），以及活跃 Discussions 是否有维护者持续提出洞见、锚定路线图方向；② **决策日志共治覆盖度与冗余度**：回查近期已合入的关键架构、内核、CI/门禁、法学复核、前端体验与社区协作 PR 及 Discussions，识别由各位 Maintainer 或负责人确立却尚未提炼记入 `docs/decisions.md` 的重要决策，并排查冗余或被取代的旧条目。同步巡检线上工作流结论——含 `ci.yml`（`#2072` 四分片耗时平衡、`scripts/verification/lake_cache_key.py` 缓存命中与 `verify-advisory` 建议性告警）、`sync-status.yml`（`bot/sync-status`）、`contributors.yml`（`bot/sync-contributors`）、`pages.yml`、`publish-community.yml`（`#2002` 官网发布）、`national-z3-replay.yml`（`#2059` 每周一全国 Z3 独立重放与差异诊断）及 `triage-and-label.yml` 的 `archive-done`（`scripts/archive_project_done.py` 干跑/生效状态），并核查跨仓库固定版本与许可边界（`lean-cn-law.github.io`、`lexifina/china-law` 锁定提交，以及 `lean-cn-law/cn-law-files`、`LeanLawBench` `#2000` 等组织项目），未经 [`docs/decisions.md`](../../../docs/decisions.md) 记录的外部语料依赖不得静默并入主干。
- **按需诊断工具**：`python scripts/preview_merge.py <branch-a> <branch-b>`（并行 PR 冲突预演）、修改前后分别运行 `python scripts/review_impact.py snapshot --lean -o before.json` / `after.json` 再执行 `diff before.json after.json`（Lean 改动对复核题的影响面）、`python scripts/semantic_mutation_check.py --check`（变异测试基准健康度）。

## 2. 选择、修复、复测

1. 先复跑上轮的同一用例和一件新样本。根据实际结果保留、修正或建议撤回，未到观察期的标明待复测。单条标题、文件抽样和 PR 数量只能提示排查方向。
2. 按影响的路线图任务、重复出现次数和能解除的阻塞选一个问题。用来源链接说明谁遇到什么困难。约定一个可观察指标及其分母，再选一个不能变差的对照项。例如，同一批有实质异议的评论中能追到处置依据的比例，同时复查是否把未裁断的意见记成已采纳。
3. 在权限与共识范围内直接修正产生问题的脚本、测试、技能、文档或模板（高影响基建变更按对称治理原则走非作者独立审查）。凡重复出现两次以上的协作摩擦，禁止长期依赖人工救火，优先下沉至确定性根治杠杆：
   - **脚本 / CI**：fail-closed 校验、热点消除、构建提速、`repo_rsi_digest.py` 指标扩展（如同步 `CONSTITUTIONAL_PATHS` / `KNOWN_HOTSPOT_FILES` 与 `#1999` 对称治理路径）；
   - **工作流 / 标签 / Ruleset**：`triage-and-label.yml` 路径路由与 `archive-done`、`publish-community.yml`、`national-z3-replay.yml`、`CODEOWNERS` 防轰炸与分支保护校准；
   - **官方 Agent Skills 与模板**：升级 `.agents/skills/*/SKILL.md`、YAML Issue Forms、PR 模板与 Project #1 视图；
   - **决策提炼与宪法沉淀**：将各位 Maintainer 与负责人确立的长期共识提炼写入 [`docs/decisions.md`](../../../docs/decisions.md)（并清理冗余旧表述），仅恒久准则精炼入 [`AGENTS.md`](../../../AGENTS.md)。
   用修复前后的同一输入实跑，包含失败和权限不足场景。改动入口时照[技能试用表](../README.md)试跑不同人群。将可重复的失败加入回归测试，按[开发指南](../../../docs/developer-guide.md)完成验证和独立审查。
4. 将**原始反馈链接、基线与样本、改动 PR、实际结果、下次复测条件与跟进人**留在原卡或 PR，不创建重复台账。将下次可复跑的命令留给接手者。跨会话缺原始数据时从可查证的记录恢复，不推算缺失值。

## 3. 维护者自主决策、共识沉淀与决策日志提炼

1. **面向当前 Maintainer / 负责人的三行状态摘要**：先用三行直接向正在运行本技能的维护者或负责人说明——上轮复测结果、当前最重要的瓶颈、本轮已交付的证据与下一轮检查点。常规修复、复查、跨 PR 疏通与任务推进留在工作队列直接推进，不向上层层汇报。
2. **平等拍板，不把决策推给单个 Owner**：
   - 凡涉及架构规范、核心模块、验证门禁、复核流程、公众呈现、路线图优先级或公开发现定性的重要取舍，**由具备相应专长的 Maintainer 与负责人直接拍板，或在 PR / Discussion 中与同行维护者形成共识后落地**——维护者就是项目的共同主人，不需要也不应该把这些问题统一丢给某一位特定 GitHub Owner 处理；
   - 标签只提示查证（`needs-owner-decision` 作为历史兼容标签名，代表**需要维护者与负责人共同裁断的重大决策队列**）。专业法学分歧交由具备法学背景的维护者与领域专家把关；
   - 仅在确实存在**需要跨组对齐的重大方向取舍、维护者间僵持分歧，或涉及 GitHub 组织级行政权限**（如组织域名、协议、仓库归属）时，列出至多三项清晰选项，逐项写清依据、推荐方案、代价和替代方案，提请相关维护者/负责人或组织管理员协同拍板；没有就写“本轮无需跨组协调”。
3. **持续提炼全体 Maintainer 的重要决策并清理 `docs/decisions.md` 冗余**：
   - **明确文档定位与中文单语规范**：[`docs/decisions.md`](../../../docs/decisions.md) 主要面向 **AI Agent 与社区维护者/负责人**（面向外部人类读者的 `README`、官网门户与研究/公众报告才保持中英双语），**统一用精炼中文单语书写，无需中英双写**，以降低冗余并节省上下文开销。
   - **平等记录所有维护者的关键决策**：凡由任意 Maintainer 或负责人拍板、或经同行审查合入确立并影响后续协作的重大决定，均应提炼写入 [`docs/decisions.md`](../../../docs/decisions.md)，写明**日期、主导/共识维护者、精炼决定内容、核心理由、适用范围与出处链接（PR / Discussion / Issue）**，并同步更新受影响的指南与技能——绝不让 `docs/decisions.md` 只记录某一个人的历史决策而忽略其他维护者的重要贡献；
   - **主动去冗提纯**：每轮巡检时检查 `docs/decisions.md` 是否存在已被新决定取代的旧条目、彼此重复的条款或过时阶段快照数字，适时合并精简、显式标注取代关系（保留关键出处链接与历史可追溯性），让决策日志始终短小精悍、高信噪比，成为每一位 Maintainer 与 AI Agent 都能直接信赖的行动依据。
