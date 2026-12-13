## 建设工程施工合同解除后的移交与退场前证据保全

- Lean 模块：`CnLaw/Semantics/CivilCommercial/Contracts/ConstructionHandover.lean`
- 命名空间：`CnLaw.Semantics.ConstructionHandover`
- 核验性质：正面语义核验与适用边界对照，不登记立法缺陷。

### 法源与版本

| 法源 | 条款 | 版别及施行日期 | Norm 登记状态 |
|---|---|---|---|
| [建设工程施工合同司法解释（二）](https://www.court.gov.cn/zixun/xiangqing/504221.html)，法释〔2026〕12号 | 第15条第1、2款，第23条 | 2026-03-17通过，2026-06-29公布，2026-06-30施行 | `.pending "construction_contract_interp2"`；已收录语料，尚未取得全国法律 Norm 登记 |
| [中华人民共和国民法典](https://www.court.gov.cn/zixun/xiangqing/233181.html) | 第566条第1款、第567条 | 2020-05-28通过，2021-01-01施行 | `.registered "cn_03_001"`，版别键2020-05-28 |
| [中华人民共和国民事诉讼法（2023年修正）](https://ipc.court.gov.cn/zh-cn/news/view-6231.html) | 第84条第1至3款 | 2023-09-01修正，2024-01-01施行 | `.registered "cn_09_003"`；沿用既有 `StatutoryTimePeriodBridge` 的2024-01-01版别键，尚未确认独立审定的 Norm 快照 |

解释二语料：`corpus/construction_contract_interp2.md`。

全国登记依据：`reports/national_300_skeleton_index.json`。
民事诉讼法第84条三款见
`CnLawNational/S/Procedural/S003/Part001.lean` 的 `s_84`。

全国法律身份登记、独立 Norm 快照登记和语义一致性验证属于不同层次；
不得以已登记法律身份代替抽取一致性结论。

### JG15-S1：合同解除后的移交请求

**中性核验问题：** 发包人请求承包人移交施工现场或者施工资料时，
合同已解除、确认未解除、解除事实尚未查明是否产生不同判断？
其他请求移交的对象如何纳入判断？

**模型：** `handoverBinding`、`evaluateHandover`、
`HandoverFacts`、`objectStatus`。

适用第二十三条后，分别核对合同解除、发包人身份、
承包人身份、实际提出请求及请求对象。

| 对照场景 | 第15条第1款判断 |
|---|---|
| 已解除，其他条件成立，请求移交施工现场 | 支持规则成立 |
| 仅改为请求移交施工资料 | 支持规则成立 |
| 确认未解除 | 本款支持规则不成立 |
| 解除情况尚未查明 | 待定 |
| 其他依法应移交对象已确认 | 支持规则成立 |
| 已排除明列及其他依法应移交资格 | 本款支持规则不成立 |
| 对象资格尚未查明 | 待定 |
| 未提出移交请求 | 本款支持规则不成立 |
| 是否提出请求尚未查明 | 待定 |

主要定理：

- `handover_termination_boundary`
- `handover_concrete_termination_variants`
- `handover_residual_boundary`
- `listed_object_always_recognized`
- `residual_object_retains_evidence`

明列对象通过 `objectScope`、`objectMapping` 绑定；
实际判断直接使用该对象集合。施工现场与施工资料分别可以成为请求对象，
不要求同时请求。其他对象保留外部依法认定的开放入口。

**其他合理解释与边界：** 合同解除和移交可以在同一诉讼中先行处理，
不要求解除必须经先前独立生效判决确认。
但不能单凭施工停滞或合同履行陷入僵局推定合同已解除。
本模型接收裁判或其他合法解除依据形成的事实认定，
不另行计算解除权、通知到达或者解除生效时间。

未结算工程价款并非第15条第1款新增的排除条件；
其他合同抗辩、具体移交范围和清理措施仍须依法审查。
本款支持规则未成立不等于请求在其他依据下一定败诉。

### JG15-S2：退场前证据保全申请

**中性核验问题：** 当事人在承包人退场前申请证据保全，
是否意味着法院必须准许？
申请与退场发生在同一天时，如何判断先后？

**模型：** `preservationBinding`、`evaluatePreservation`、
`beforeExit`、`riskBinding`。

模型分别输出：

1. 是否触发第15条第2款规定的民事诉讼法第84条审查路径；
2. 已触发该路径时，证据风险条件的三值判断。

不设置当然准许保全的输出。

| 对照场景 | 第84条审查路径 | 证据风险 |
|---|---|---|
| 申请早于退场，存在灭失风险 | 已触发 | 成立 |
| 仅存在以后难以取得的风险 | 已触发 | 成立 |
| 两种风险均被排除 | 已触发 | 不成立 |
| 风险尚未查明且无肯定风险事实 | 已触发 | 待定 |
| 申请晚于退场 | 本款未触发 | 不输出 |
| 同日且申请严格在先 | 已触发 | 独立判断 |
| 同日且申请同时或在后 | 本款未触发 | 不输出 |
| 同日但实际先后不明 | 待定 | 不输出 |
| 已确认申请时尚未退场 | 已触发 | 独立判断 |
| 是否退场未查明 | 待定 | 不输出 |

其他申请条件均满足时，上表的对照成立。

主要定理：

- `preservation_review_independent_of_risk`
- `preservation_timing_boundary`
- `same_day_retains_order`
- `before_exit_earlier`
- `before_exit_later`
- `before_exit_without_future_date`
- `unknown_exit_not_assumed_pending`
- `preservation_concrete_risk_variants`
- `preservation_concrete_same_day_variants`
- `risk_loss_sufficient`
- `risk_difficulty_sufficient`

`exitDay = none` 表示退场情况未查明；
`some none` 表示已查明申请时尚未退场；
`some (some d)` 表示已知退场日期。

同日日期不能替代同日实际先后证据。
已确认申请时尚未退场的，不要求虚构未来退场日期。

第84条第1款的两种风险采用析取。
第2款诉前保全的紧急情况、利害关系人身份和管辖，
以及第3款参照适用的其他保全程序，仍由法院依法审查。

**其他合理解释与边界：** 退场前固定证据具有保护双方利益的功能，
但该功能不能转换为所有申请当然准许的规则。
退场后申请不触发本款特别路径，不等于民事诉讼法第84条一般路径被排除。
第二款不附加第一款的合同已经解除条件。

### 第二十三条：时间及案件范围

`scopeBinding` 采用共享 `CnLaw.TimePeriod.Ymd.valid` 和
`Ymd.toDay` 判断受理日期，避免直接比较未经验证的日期。

| 新受理一审建设工程施工合同纠纷 | 本解释适用判断 |
|---|---|
| 2026-06-29受理 | 不适用 |
| 2026-06-30受理 | 适用 |
| 2026-07-01受理 | 适用 |
| 受理日期未知 | `unknown unverifiedFact` |
| 2026-06-31等异常日期 | `unknown invalidDate` |
| 已确认不是新受理一审 | 不适用 |
| 是否属于新受理一审尚未查明 | 待定 |

主要定理：`scope_date_cliff`、`scope_valid_day`、
`scope_missing_day`、`scope_invalid_day`、
`both_rules_respect_effective_day`、
`both_rules_preserve_missing_acceptance_day`、
`both_rules_reject_invalid_acceptance_day`。

本解释不适用时，旧规则下的实体及程序判断不在本模块内决定。

### 类型、动作与跨款独立性

| 声明 | 分类与含义 |
|---|---|
| `HandoverObject` | 非动作的明列对象类型 |
| `objectScope` / `objectMapping` | 现场与资料的法源绑定及完整明列映射 |
| `ClaimAction` | 移交请求与证据保全申请两种请求动作 |
| `actionScope` / `actionMapping` | 两款请求动作的明列映射 |
| `actionAdapter` | 绑定同一法源的共享动作适配 |
| `CaseFacts`、`HandoverFacts`、`PreservationFacts`、`EvidenceRiskFacts` | 实质事实表示 |
| `scopeBinding`、`handoverBinding`、`preservationBinding`、`riskBinding` | 实际可执行法律判断 |

`FactStatus` 复用共享三值事实逻辑；
`TimeOutcome` 复用共享时间判断结果。
`negated` 不等同于 `undetermined`，也不等同于案件最终败诉。

跨款独立性定理：

- `termination_not_required_for_preservation`
- `no_evidence_risk_not_bar_to_handover`
- `handover_action_not_preservation`
- `preservation_action_not_handover`
- `shared_action_nonempty`

移交请求和保全申请分别判断，
不以其中一个规则的未满足遮蔽另一个独立规则。

### 公开案例校准

[最高人民法院2026年6月29日发布的建设工程施工合同纠纷典型案例六](https://www.court.gov.cn/zixun/xiangqing/504211.html)：
某房地产公司与某建设公司建设工程施工合同纠纷案。

案件中双方对工程价款、质量等存在争议，但均同意解除施工合同。
法院组织确定施工界面并固定证据，先行处理解除合同和退场移交，
其他争议继续审理。

该案例支持对解除、现场移交、证据固定及其他争议的分离建模，
不支持从尚未结算工程价款推导移交请求不能成立。

公开摘要没有提供足以判断同日严格先后或全部第84条保全条件的事实，
不将其作为这些边界的实证案例。
配套案例是实务校准材料，不是代替条文的法律依据，
也不据发布日期推定原案件适用解释二。

### 未建模范围

具体解除原因及生效时点、个案证据保全裁定、保全措施与担保、
工程价款、质量保证金、工程价款优先受偿权、具体损失及费用计算。

本模块不发现新的立法缺陷。
证明只涉及所声明模型及其边界，不代替法律解释的独立人工复核。
