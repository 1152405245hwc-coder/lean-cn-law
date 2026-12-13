---
name: lean-cn-law-feishu
description: "飞书组织协作与内部知识库可选接入。帮助尚未加入团队的维护者申请入组、配置 @larksuiteoapi/lark-mcp 接入飞书，并在法学复核或资料同步时按需渐进检索组织知识库与公有领域法源多维表格；未接入时无感降级离线工作。Optional Feishu team onboarding, lark-mcp setup, and on-demand internal knowledge-base retrieval."
---

# `lean-cn-law-feishu` — 维护者飞书协作与内部知识库渐进接入 / Optional Feishu & Internal KB Integration

本技能是**面向核心维护者、部门负责人与组织 Owner 的可选增强能力**。公开仓库（`corpus/`、`CnLaw/`、`verify.py` 与全部 CI 门禁）始终 100% 离线确定性可复现，**绝不依赖飞书账号或任何在线 MCP**。

## 0. 渐进式披露与不可逾越红线

- **按需加载，严禁预读全部参考文档**：先判断当前用户处于下方哪一阶段，**只读取对应的一份参考文档**；无需飞书或未接入时立刻退出本技能，切勿把三份参考文档一次性全部灌入上下文。
- **零密钥与零私有链接入仓**：严禁将飞书 `App Secret`、OAuth 令牌、免审入组邀请链接/邀请码、未脱敏个人联系方式或内部私有文档原文提交至公开 Git 仓库、Issue 或 PR。
- **版权与三层证据防火墙（[`AGENTS.md`](../../../AGENTS.md)）**：组织飞书知识库仅存放**公有领域官方规范/指导性案例**（如 `local_refs/public_domain/` 索引与清洗包）及**团队原创复核笔记、多维表格与协作文档**；受著作权保护的商业出版专著（`local_refs/commercial_books_local_only/`）严禁上传公开 GitHub，亦严禁放入面向社区共享的飞书组织知识库。
- **15 GB 共享存储池纪律**：免费基础版飞书的邮箱（`@lean-cn-law.com`）、云空间、知识库与聊天共用存储配额；避免上传大体积视频或重复备份压缩包，防止挤占域名邮箱收信空间。

---

## 1. 状态探测与按需分流（Decision Tree）

不要盲目询问用户所有背景；先通过当前对话意图与已挂载工具列表自动判断所处阶段，**仅按需加载对应一份参考指南**：

| 当前状态 / 用户意图 | 立即执行的动作（只读对应 1 份文档） |
| :--- | :--- |
| **情形 A：维护者尚未加入 `Lean CN Law` 飞书组织**（想自助入组、开通 `@lean-cn-law.com` 个人邮箱、共用 `hello@lean-cn-law.com` 公共邮箱，或海外/港澳台成员咨询接入方式） | 读取 [`references/team-onboarding.md`](references/team-onboarding.md)，优先用维护者本机 `gh` 权限自助读取私有仓库 `lean-cn-law/maintainer-portal` 获取最新免审邀请链接（符合 `lean-cn-law` 组织成员或主仓库 `write+` 权限即自动放行，零人工打扰 Owner）；无权限时静默提示并保持离线协作。 |
| **情形 B：已加入飞书组织，但当前 AI 环境未挂载 `lark-mcp`**（工具列表中无 `wiki_v2_*` / `bitable_v1_*` / `drive_v1_*` 工具，用户希望配置 Antigravity / Claude Code / Cursor / Codex 接入飞书） | 读取 [`references/mcp-setup.md`](references/mcp-setup.md)，核查本机 Node.js 环境，指导从组织内部文档或开放平台获取凭证、写入本机配置，并在外部浏览器完成一次性 OAuth 授权。 |
| **情形 C：当前环境已挂载 `lark-mcp`，需要检索或沉淀内部资料**（如配合[`法学复核`](../lean-cn-law-legal-review/SKILL.md)查公有领域司法解释/指导性案例多维表格、查团队历史复核笔记、或整理内部协作文档） | 读取 [`references/kb-retrieval.md`](references/kb-retrieval.md)，严格执行**三级渐进式检索协议**（先查索引与摘要 → 仅按需读取 1–3 篇目标文档 → 避免全库遍历）。 |
| **情形 D：普通外部贡献者，或当前任务无需飞书资料** | **立即静默降级**，不提及或强推飞书配置，直接回到本地 `corpus/`、`local_refs/public_domain/`（若存在）与 GitHub 仓库完成主线任务。 |

---

## 2. 回流公开仓库的边界

1. 飞书知识库中的**法学复核笔记、讨论草稿与内部多维表格**仅作研究协作与快速定位辅助；凡需进入公开仓库的结论、修法建议或法条模型，须回到对应 GitHub Issue / PR / 专题分片，按 [`AGENTS.md`](../../../AGENTS.md) 与 [`GOVERNANCE.md`](../../../GOVERNANCE.md) 走完逐字官本核对与独立只读审查。
2. 引用公有领域司法解释或指导性案例时，公开产出只保留官方名称、文号、施行/发布日期与权威出处，不附带仅限组织内部可访问的飞书私有链接作为公开证据链的唯一来源。
