---
name: lean-cn-law-governance-rsi
description: "Owner Recursive Self-Improvement (RSI) governance engine for lean-cn-law/lean-cn-law. Runs deterministic repository health audits (scripts/repo_rsi_digest.py + GitHub metrics), diagnoses high-value throughput vs. low-value busywork/conflicts, pinpoints real milestone bottlenecks, proposes structural root-cause fixes (scripts/CI/Skills/templates/board) instead of band-aid patches, prevents PR/Issue backlog pileups, and surfaces only the 2-3 highest-leverage strategic decisions for human Owners."
---

# `lean-cn-law-governance-rsi` — 仓库负责人递归自进化治理引擎 / Owner RSI Governance Engine

本技能将 **`lean-cn-law/lean-cn-law`** 的 **递归自我改进（Recursive Self-Improvement, RSI）治理哲学** 沉淀为可周期复跑的标准引擎：用确定性数据洞察社区真实摩擦，把重复出现的人工救火转化为永久性的脚本、CI、Skill 与流程升级，同时把人类 Owner 的稀缺注意力严格保护在最高杠杆的战略决策上。

## 一、第一步：运行确定性全仓体检（Zero-Guesswork Telemetry）

每次启动 RSI 周期治理（建议每周一次，或在重大里程碑/社区协作波动后立即触发），依次执行以下只读采集命令：

```sh
# 1. 生成全仓 RSI 治理摘要（默认回看 24 小时合并窗口；周度体检可设 --hours 168）
python3 scripts/repo_rsi_digest.py --repo lean-cn-law/lean-cn-law --hours 168 --max-pr-file-fetches 40

# 2. 检查 CODEOWNERS 语法与生效状态（确认零 Unknown owner 与零通配符邮件轰炸）
gh api /repos/lean-cn-law/lean-cn-law/codeowners/errors

# 3. 盘点高信噪比人工队列与看板健康度
gh issue list --repo lean-cn-law/lean-cn-law --label needs-owner-decision --state open --limit 30
gh issue list --repo lean-cn-law/lean-cn-law --label needs-legal-review --state open --limit 30
gh pr list --repo lean-cn-law/lean-cn-law --state open --json number,title,isDraft,mergeable,updatedAt,labels --limit 100
gh project item-list 1 --owner lean-cn-law --limit 500 --format json --jq '{totalCount, fetched:(.items|length)}'
```

同步浏览近期 [GitHub Discussions](https://github.com/lean-cn-law/lean-cn-law/discussions) 与近一周已合并/关闭的 PR，收集一线贡献者的真实痛点与共创建议。

## 二、第二步：五维结构性诊断（抓根因，不看表面热闹）

基于第一步的真实指标，逐一诊断以下五个维度：

1. **高价值产出 vs. 低效内耗比（Effort vs. Busywork）**：
   - 核查过去周期合并与开放 PR 中，高价值工作（整章/整法批量建模、实质漏洞证明与反例、法学复核纠偏、通用内核与工具链）与低价值内耗（随机单条微 PR、撞题重复认领、热点合并冲突返工、CI 误报重跑）的比例。
2. **队列流动性与积压预警（Backlog & Queue Health）**：
   - 识别停留超过 48–72 小时无人审查的 `Ready for review` PR、陷入 `CONFLICTING` 但只需极小指引即可解阻的优质 PR、超过 14 天停滞的 Project #1 `In Progress / 进行中` 卡片，以及任何回潮的单条认领占位 Issue；
   - 严守边界：绝不强行接管或合入 `Draft` PR。
3. **注意力与通知卫生（Attention & CODEOWNERS Hygiene）**：
   - 核查 `.github/CODEOWNERS` 是否仍严守“无 `*` 通配符、Owner 仅挂核心宪法/治理路径、部门目录仅派给对应部门维护者”的防轰炸原则；
   - 核查 `.github/workflows/triage-and-label.yml` 是否准确完成 `dept:*` 与 `track:*` 自动打标，确保 Owner 邮箱与待办清单不被日常 PR 淹没。
4. **里程碑真瓶颈定位（Milestone Bottleneck Analysis）**：
   - 对照 [`docs/ROADMAP.md`](../../../docs/ROADMAP.md)（M3.2 行政法规扩展、M3.3 金标准评测、M3.4 立法史回测、M3.5 司法解释深模与指导性案例回放、M3.6 跨省对照、Stage IV 衍生子仓），找出当前**唯一或前两项最卡脖子的真实瓶颈**（例如构建耗时、某法律部门负责人空缺、司法解释入库脚本缺失、机器候选积压未证成）。
5. **Skill 与文档飞轮活性（Skill & Doc Freshness）**：
   - 检查 `.agents/skills/` 六大技能、`CONTRIBUTING*.md` 三句话入口与 `docs/developer-guide.md` 是否滞后于仓库最新实践，近期社区 Discussion 的好点子是否已吸收沉淀。

## 三、第三步：用结构性根治替代“创可贴式救火”

**RSI 核心法则**：凡在两个周期内重复出现两次以上的协作摩擦，**禁止继续靠维护者手动补救**，必须将对策下沉到以下五根结构杠杆之一：

| 杠杆层级 | 典型根治动作 |
|---|---|
| **1. 确定性脚本 / CI** | 新增 fail-closed 校验、消除合并热点、优化 WSL/Linux 构建速度、扩展 `repo_rsi_digest.py` 指标 |
| **2. 工作流 / 标签 / Ruleset** | 完善 `triage-and-label.yml` 路径路由、调整标签体系、校准分支保护规则与 `CODEOWNERS` |
| **3. 官方 Agent Skills** | 升级 `.agents/skills/*/SKILL.md` 中的提示与检查清单，让所有外部贡献者的 AI 自动避坑 |
| **4. 模板与 Project #1 看板** | 优化 YAML Issue Forms、PR 模板与 Project #1 字段视图，把规范前移到提交前 |
| **5. 宪法与决策记录** | 将经验证的新共识提炼进 [`docs/decisions.md`](../../../docs/decisions.md)，仅在属于恒久准则时精炼写入 [`AGENTS.md`](../../../AGENTS.md) |

## 四、第四步：面向人类 Owner 的“3 分钟高杠杆决策简报”

严禁把 30 条琐碎工单全部甩给人类 Owner！完成诊断与可自主推进的常规整治后，向人类 Owner 呈报**且仅呈报 2–3 项最高杠杆战略决策**，每项遵循以下紧凑格式：

```markdown
### RSI 治理周期简报（YYYY-MM-DD）

#### 一、健康度快照（3 行）
- 吞吐与队列：近 N 天合入 X 个 PR，当前 Ready 待审 Y 个（冲突 Z 个），`needs-legal-review` W 项。
- 摩擦与瓶颈：<指出当前 1–2 个最大结构性摩擦或里程碑瓶颈>。
- 已规划/执行的无争议结构修复：<列出无需 Owner 拍板即可推进的脚本/Skill/看板清理>。

#### 二、仅需人类 Owner 拍板的 2–3 项高杠杆决策
1. **[一句话待决事项]**（来源：`#编号` / 趋势指标）
   - 选项 A（推荐）：<方案 + 对贡献者/读者的直接影响>
   - 选项 B：<备选方案 + 权衡>
2. …
```

## 五、闭环沉淀（Decision → Execution → Re-Audit）

人类 Owner 拍板后，AI 立即执行闭环：
1. 将日期、决定内容、核心理由、适用范围与出处写入 [`docs/decisions.md`](../../../docs/decisions.md)（双语）；
2. 将落地任务拆分为清晰、互不冲突的 PR 或 Project #1 卡片，更新受影响的 `.agents/skills/` 与普通文档系统；
3. 在下一个 RSI 周期用同一套确定性指标复测：验证上一轮结构性修复是否真的降低了摩擦、提升了高价值吞吐。
