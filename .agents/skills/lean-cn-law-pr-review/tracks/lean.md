# Track K — Lean 4 内核与形式化证明专项清单

> **仅当 PR 改动 `.lean`、`lakefile.toml`、`lean-toolchain` 或 `CnLawNormVerify/` 时读取本文件。**

## 数学核验（涉及证明主张时逐项展开）

按 PR 声称的性质定位实际函数和支撑它的定理，附固定提交行链接。多条定理合力支持一项结论时说明推导关系。评审正文须让读者看出以下三点。

1. **命题是什么？** 写出量词、变量类型与单位、固定参数、前提和结论。分清必要、充分、充要，列出满足前提的输入，检查矛盾前提、结论回填和不可达分支。声称不可达时核对排除依据。
2. **证明覆盖到哪里？** 逐维区分全称、有限穷举、固定组合及单点算例。对照业务入口的实际输入域、输出分量与调用路径，说明额外假设和未覆盖分支。有限域给出可复算的组合清单或计数，另列不可达项及理由。
3. **哪些错误能被排除？** 先核只改业务函数会破坏哪条定理，再检查定理陈述本身是否足够强。找一个满足已证性质却违反目标的替代函数和区分输入，或给出从已证性质推出目标的推导。区分命题仍成立、原证明脚本仍能编译和实际实现有误。

### 两个容易混淆的证明范围

- **弱性质不能确定公式**。对自然数输入，零点为零和两个变量分别非递减都可全称成立。恒零函数也满足这些性质，却在输入 2、3 时返回 0，乘积为 6。即使当前定义按乘法计算，这三条性质也不足以推出乘法恒等式。若只主张单调性，按该范围判定。
- **对金额全称，事实仍可能固定**。假设两个三态条件取或，任一成立即返回已知金额。对任意金额，仅证明（是，否）、（否，是）、（否，否）、（未知，否）、（否，未知），直接覆盖 9 种类型组合中的 5 种。只把（是，未知）错改为待定仍满足这五组结论。其余组合能否发生、是否另有通用定理覆盖，须分别核对。

## 逐项核查

1. **纯 Lean 4.36.0 内核纯净度**：
   - 严格对齐根目录 `lean-toolchain`（纯 Lean 4 `v4.36.0`，零 Mathlib），零 `sorry`、零 `admit`、零 `native_decide`、零自定义 `axiom`、零模块顶层 `set_option maxRecDepth`、零编译告警；
   - 全部公开定理的公理依赖严格限于 `{propext, Classical.choice, Quot.sound}`（由 `CnLaw/AxiomAudit.lean` 与 CI `verify-core` 核验）。
2. **精确算术与非空真完备性**：
   - 金额统一用整数“分”（`Nat` / `Int`），比例与份额用正分母有理数，杜绝浮点；
   - 法定自然月/年期间优先使用 `CnLaw.Kernel.TimePeriod`（不静默硬编码 `90`/`180`/`365`/`730`/`1095`/`1825` 天，凡带 `-- time-period-approx-ok:` 标注须核查理由是否成立）；
   - 返回 `Option` 的规则函数须 fail-closed 拦截非法输入，且 `none` 分支与零值、门槛及 ±1 临界点须具非空真的全称量化定理（避免仅靠单点算例充数）。
3. **语义架构门禁与人工判断项**：
   - 变更进入本地 `HEAD` 后须通过 `python scripts/check_semantics_conformance.py --base "<base-sha>"`（注意：该门禁仅检查 `base..HEAD` 已提交改动，不检查未提交工作区，且不接受 `--no-base`）；
   - `CnLaw/Semantics/` 普通模块不得导入 `CnLawNational.*`、`CnLawNormVerify.*` 或 `CnLaw.Generated.*.NormVerify`；新增或修改代码不得使用旧双字段 `ArticleId.mk`（`⟨n, s⟩`）、已弃用的 `ArticleKey` / `ArticleId.numbered` 或 `DatedReference`；
   - 人工核查 `@[legal_auxiliary "理由"]` 未被滥用于逃避实质法律规则绑定，`@[legal_action]` / `@[legal_non_action]` 角色分类及 `Shared.ActionVocabulary` 适配器忠实原文，未登记效力条款与混合条文未强套整法施行；
   - `scripts/**/*.lean` 属于仅允许删除式迁移的历史存量，严禁新增或改写；
   - 若 PR 在仓库有界过渡清单内，核对准确适用范围与有效期：`scripts/verification/semantics_conformance_transition.json`（25 条历史 PR，至 `2026-12-20`，仅降级旧架构诊断）与 `scripts/verification/normverify_transition.json`（107 条在途 PR，按 `semantics_paths` 限域，至 `2026-12-28`）；清单外、路径外或过期 PR 必须严格全过。
4. **NormVerify 对照与 `verify-advisory` 日志审阅**：
   - 必看 PR CI 上 `verify-advisory` 任务的摘要与日志（包含 `build_norm_verify.py` 与 `CnLawNormVerify` 对照结果），明确处理差异和缺证，绝不能因其配置了 `continue-on-error` 使总检呈绿而静默忽略；
   - 若修改了 `@[norm_projection]`、NormVerify 登记、已纳入生成基线的词义映射或其他生成输入，确认已重新生成并通过 `lake build CnLaw.Generated.NormVerify CnLawNormVerify` 与只读校验。
5. **可选强化校验**：关键边界断言可运行 `python scripts/semantic_mutation_check.py --file <Module.lean> --check-downstream` 检查抗变异强度；涉及主干或全仓同步 PR 时核验 `python scripts/sync_registry.py --check-semantics-imports`。
