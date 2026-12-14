# 用 Lean 反例修正本地模型提出的定理

[English](en/semantic-llm-repair.md) · [脚本](../scripts/semantic_llm_repair.py) · [测试](../scripts/tests/test_semantic_llm_repair.py) · [语义变异测试](semantic-mutation-testing.md)

[讨论 #1739](https://github.com/lean-cn-law/lean-cn-law/discussions/1739) 提出一个问题。规则的边界变化时，现有证明能发现吗？这个实验从相反的方向提问。给定期望的输出范围，哪些输入恰好符合？工具为已有模型生成可供复核的全称定理，不修改原有定义或证明。

例如，年休假模型中，假定其他资格条件已满足，工龄月数在哪个区间使 `bandDays` 返回 10？模型第一次把输出 10 当成输入。Lean 逐次证出 120 应包含、119 应排除、239 应包含。第四次提案通过。

```lean
theorem inverse_leave (x : Nat) :
    (10 ≤ bandDays x ∧ bandDays x ≤ 10) ↔ (120 ≤ x ∧ x ≤ 239) := by
  unfold bandDays
  (repeat' split) <;> omega
```

## 离线复验

在可信检出的仓库根目录运行。只需项目现有的 Python 和 Lean 工具链。先构建导入模块，再从数值提案重建证明。回放会比较模块哈希、提示词摘要、反例、定理、公理审计和统计值，不执行记录里的代码。

```sh
lake build CnLaw.Semantics.Social.LaborContract.AnnualLeaveTransfer \
  CnLaw.Semantics.CivilCommercial.Tort.PersonalInjuryYears \
  CnLaw.Semantics.CivilCommercial.ConsumerProtection.Fraud \
  CnLaw.Semantics.Social.Employment.Subsidy \
  CnLaw.Semantics.Social.LaborContract.Basic \
  CnLaw.Semantics.CivilCommercial.Company.ReservesWaterfall \
  CnLaw.Semantics.Procedural.LaborArbitration.Finality \
  CnLaw.Semantics.Criminal.Sentencing.FixedTermCombination
python scripts/semantic_llm_repair.py --list
python scripts/semantic_llm_repair.py --replay scripts/tests/fixtures/semantic_llm_dev.json
python scripts/semantic_llm_repair.py --replay scripts/tests/fixtures/semantic_llm_recovery.json
```

四轮评测刻意保留未解决的题目。下面的回放应生成与记录相同的报告并退出 1。

```sh
python scripts/semantic_llm_repair.py --replay scripts/tests/fixtures/semantic_llm_eval.json
```

## 本地模型调用

显式指定仅监听本机的 Chat Completions 兼容服务端口和模型别名。服务须支持 JSON 对象输出。脚本只访问 `127.0.0.1`，不读取密钥。请确认服务在本地推理。首轮发送数值样本和任务，失败后可发送去掉注释的目标定义、之前的结构化提案和反例反馈。

```sh
python scripts/semantic_llm_repair.py --live --port 18762 --model local-qwen --suite dev --rounds 4 > dev.json
python scripts/semantic_llm_repair.py --replay dev.json
```

- 两类命题分别是输出区间的原像和取整函数的反向界。后者要求对任意自然数 `x, y` 证明 `y ≤ f x ↔ c * y ≤ a * x + b`。模型只能填整数参数或用 `null` 表示无上界。证明策略和模块由脚本指定。
- 每题 1 至 6 轮，默认 4 轮。重复提案和格式错误也消耗预算。每次请求最多生成 128 个 token，响应限 32 KiB，套接字超时 45 秒。每次 Lean 调用限时 60 秒。
- 若 `omega` 未能证明命题，工具在区间任务的 0 至 40000 或取整任务的 0 至 256 中搜索输入。只有用 `decide` 证明具体反例后，才把它作为反驳反馈。所有被接受的反例和定理均在导入环境和当前源码上分别验证并审计。搜索无果记为 `unresolved`，不推断命题真伪。
- 退出 0 表示全部证成。退出 1 表示有题用尽预算或基础设施异常，分别检查 `exhausted` 和 `inconclusive`。退出 2 表示参数、预检或回放一致性检查失败。报告不保存原始对话，格式错误只记类别。回放能核对证明和轨迹一致性，不能认证输出由哪个模型生成。

## 一次本地实验

基线 `e5283db6`，Lean 4.36.0，llama.cpp b13171 CPU，Qwen2.5-Coder-1.5B-Instruct Q4_K_M（别名 `local-qwen`，权重 SHA-256 `cc324af070c2ecbfd324a30884d2f951a7ff756aba85cb811a6ec436933bb046`）。温度 0。每行是一次独立运行，首轮均无通过。

| 任务组 | 轮数上限 | 总请求 | 最终通过 | 收到已证反例后通过 |
|---|---:|---:|---:|---:|
| 开发，3 题 | 4 | 8 | 3 | 3 |
| 固定策略评测，另 5 题 | 4 | 19 | 2 | 2 |
| 查看失败后在相同 5 题复跑 | 6 | 23 | 5 | 4 |

四轮评测中 `term`、`reserve` 和 `arbitration` 未通过。后续为第五、六轮增加了精简上下文、格式示例和边界提示。复跑中的 `arbitration` 仅修正了输出格式。两次运行的提案有差异。不能把复跑分数当作盲测成绩，也不能把提升全部归因于反例反馈。

结论仅覆盖选定的自然数函数和两类命题。生成的定理可能与既有证明重合。模型和证明共同遗漏的法律条件仍需独立法源复核。
