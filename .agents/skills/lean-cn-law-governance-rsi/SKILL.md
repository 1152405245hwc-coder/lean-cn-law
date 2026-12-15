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
python scripts/repo_rsi_digest.py --hours 168 --baseline build/previous.json --json-out build/current.json
python scripts/contribution_brief.py --live
python scripts/review_ledger.py --pending
gh api repos/lean-cn-law/lean-cn-law/codeowners/errors
```

- 基线来自同仓较早的 `--json-out`，`--input-json` 用于原始数据。缺基线只记录起点。对比 Ready、重大决策队列（兼容既有标签 `needs-owner-decision`，实际由**全体 Maintainer 与负责人共同处理**）和法学队列的 `entered`、`both`、`left`。抽查具体编号的合入、关闭、转 Draft、改标签和最新回复，区分队列变化与问题解决。窗口不同不比较吞吐。区分常驻入口和具体待答意见。
- 沿 Discussion 回复、Issue 评论和 Project 卡片追到主干或在审 PR，优先核对**有异议但未见处理依据**的条目。按原链接、候选 ID 和版本去重。待关联评论可能只是认领。按[复核追踪规范](../../../docs/review/README.md)处理。任何来源不可见就标为未知。
- 对照[维护手册](../../../docs/maintainer-playbook.md)检查过期批准、冲突、CI、遗漏标签、过度通知和停滞认领；同时重点核查两项共治健康度：
  1. **跨 PR 评审与合入流动性**：排查 Maintainer 权限是否充分用于审查和合并**其他社区贡献者的 Ready PR**（防止出现“只推只审自己的 PR、外部与新人 PR 久候积压”的结构性瓶颈），以及活跃 Discussions 是否有维护者持续提出洞见、锚定路线图方向；
  2. **决策日志共治覆盖度与冗余度**：回查近期已合入的关键架构、内核、CI/门禁、法学复核、前端体验与社区协作 PR 及 Discussions，识别**由各位 Maintainer 或负责人主导确立、却尚未提炼记入 `docs/decisions.md` 的重要决策**，同时排查 `docs/decisions.md` 中已被新决定取代、重复或偏琐碎的历史条目。
- 按最新 head 查验，尊重 Draft。卡片已挂 PR 仍需查验收与待法学复核项。核实代码已交付后保留未决问题。

## 2. 选择、修复、复测

1. 先复跑上轮的同一用例和一件新样本。根据实际结果保留、修正或建议撤回，未到观察期的标明待复测。单条标题、文件抽样和 PR 数量只能提示排查方向。
2. 按影响的路线图任务、重复出现次数和能解除的阻塞选一个问题。用来源链接说明谁遇到什么困难。约定一个可观察指标及其分母，再选一个不能变差的对照项。例如，同一批有实质异议的评论中能追到处置依据的比例，同时复查是否把未裁断的意见记成已采纳。
3. 在权限与共识范围内直接修正产生问题的脚本、测试、技能、文档或模板（高影响基建变更按对称治理原则走非作者独立审查）。凡重复出现两次以上的协作摩擦，禁止长期依赖人工救火，优先下沉至确定性根治杠杆：
   - **脚本 / CI**：fail-closed 校验、热点消除、构建提速、`repo_rsi_digest.py` 指标扩展；
   - **工作流 / 标签 / Ruleset**：`triage-and-label.yml` 路径路由、`CODEOWNERS` 防轰炸与分支保护校准；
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
