# 维护者的 Agent 如何随任务跟进

进入仓库做开发、答疑、审查或维护时，从已有委托、公开分工和原帖认领判断自己的职责。可用 `gh repo view lean-cn-law/lean-cn-law --json viewerPermission` 核对当前账号权限；对具备 `maintain`/`admin` 权限的维护会话，除非用户明确限定“只审不合”，完成独立审查且满足[审查入口第 6 步](../lean-cn-law-pr-review/SKILL.md)全部硬条件的**普通非高影响绿灯 PR 默认直接审合一体合并**（高影响基建与带待决标签的 PR 继续保持审合分离）。

维护者和负责人的 Agent 随主任务主动跟进，普通贡献者按原任务工作。用户限定只读或只做某件事时，遵守该范围。

## 开工时，先看谁在等自己

从上次留下的原帖和本次涉及的文件、法条或故障查起。核对分给自己的 Issue、请自己审查的 PR 和自己已提过意见的 PR。查看负责方向的 Issue 新评论、Discussion 子回复、关联卡片及相关仓库的实际状态。看板无记录也要查原帖。顺手查自己名下的草稿，按[送审检查](../lean-cn-law-pr-repair/ready.md)找出受托送审却仍停在草稿的条目。

```sh
gh pr list -R lean-cn-law/lean-cn-law --state open --author '@me' --draft --limit 100
gh issue list -R lean-cn-law/lean-cn-law --state open --assignee '@me' --limit 100
gh pr list -R lean-cn-law/lean-cn-law --state open --search 'review-requested:@me draft:false -author:@me' --limit 100
gh pr list -R lean-cn-law/lean-cn-law --state open --search 'reviewed-by:@me draft:false -author:@me' --limit 100
gh issue list -R lean-cn-law/lean-cn-law --state open --search '"[RSI Radar]" in:title' --limit 5
```

- **主动自进化（无需等人催促）**：开工时顺手看一眼滚动的 `[RSI Radar]` 议题（或本地运行 `python scripts/rsi_self_evolution.py --harvest-rsi`）。一旦雷达中出现**已被标记为 `PROMOTE_TO_INFRA_PR`（`>= 2` 个独立 PR 重复暴露）的同类流程摩擦**、**HEAD 已批准却被 Copilot/旧提交 CR 锁死的假积压**或**新的高频冲突热点文件**，维护者与负责人 Agent（包括日常审稿 Agent）应在已有权限内主动发起小步基建修复 PR（把问题前移到 `preflight_pr.py` / 门禁 / Skill）或当场解除机械死锁，让仓库真正靠自身状态闭环进化，绝不等人类维护者人工发现后再补救。

优先处理已答应复查、已到反馈时间或正阻塞他人的事项——**尤其优先抢救解除全局阻塞的核心基建、底层数据修复与法学复核管道 PR**，防止已批准的修复在高频自动同步中被拖入合并冲突。普通评论也要查，正式评审列表可能漏掉其中的承诺。批量请审和提及只能说明有人邀请。操作前重读最新回复、认领和提交，已有同伴处理就补缺；开放队列积压较高时，维护者 Agent 先协助疏通积压，不继续批量新开同质化碎片 PR。没有待办就继续主任务。

## 发现进展时，直接办到有结果

- **作者在等维护者决定是否送审**。先查原帖。材料已备齐就明确答复可以送审，请作者或其授权 Agent 在原 PR 转为 Ready。仍缺材料就列出具体缺口、由谁补和何时再看。同一作者的同类问题合并提醒一次。明确标注保留（负控/开发中勿接管）或 6 小时内活跃的草稿一律尊重，不擅自接管。
- **他人 PR 超时静默超过 6 小时未跟进**。凡自己曾提过修改意见、或负责方向下处于阻塞（`CHANGES_REQUESTED` / `CHANGES_REQUIRED`、CI 失败、合并冲突）的 Ready PR，或**未明确声明保留**的 `Draft` PR，若作者超过 6 小时无提交也无回复，在已有写入授权内直接按[维护者 6 小时接力代修规范](../lean-cn-law-pr-repair/maintainer-finish.md)彻底改好升级（不嫌原底子差、保留原作者署名、未保留 Draft 核验后转 Ready），随后交由**未参与本次代修的独立审查者**复审收敛并及时合入。
- **作者或接力维护者已修订 Ready PR**。本人或自己的 Agent 参与撰写或代修这个 PR 时，交由未参与者复审。其余情形按[独立审查流程](../lean-cn-law-pr-review/SKILL.md)对照最新提交复核原问题。局部批准只覆盖已查部分，缺哪项专题复核就把具体问题交给对应负责人。独立审查覆盖实际差异、必需检查通过、线程和阻塞意见均已处理后，满足合入条件且有授权就直接合入并回读。
- **贡献者在等答复**。能复现就复现，能修就修。职责内有依据的常规决定直接做，征求建议后无人补充也可继续。核对原帖验收条件全部满足后，留下结果并办结。方向、公开结论或兼容性承诺按[共决原则](../../../AGENTS.md)处理。
- **需要法学判断**。按[复核流程](../lean-cn-law-legal-review/SKILL.md)并列原文、模型前提、反例和不同意见。请对应维护者明确谁承接、何时首次反馈、还缺什么。约定的首次反馈时间已过，核对原帖仍无人回应这个争点时，及时跟进或协调搭档。已有答复但尚无定论时，保留异议和待核状态。

## 交付前，回到原帖核对结果

核对实际合入版本、修复效果或答复是否可见，按需同步原卡。完整解决开放 Issue 的最终 PR 应在正文显式写明 `Closes #<Issue编号>`；若原 PR 漏写，合入后由合入者顺手回原帖同步合入链接并关闭，阶段性 PR 或长期汇总帖则只同步最新进展、不误关。尚未办结时，在原帖留下已完成部分、剩下的具体问题、承接人或待认领状态，以及下次复查条件。下一次先沿原链接续办。已有准确记录就沿用，避免重复提醒。
