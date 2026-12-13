---

## 《民法典》第858条：技术开发风险分担与扩损责任

模块：[DevelopmentRisk.lean](../../../CnLaw/Semantics/CivilCommercial/Contracts/DevelopmentRisk.lean)。

### 一、法源及版本

- [《中华人民共和国民法典》](https://ipc.court.gov.cn/zh-cn/news/view-371.html)，2020年5月28日通过，2021年1月1日起施行，第858条两款及第510条。
- [最高人民法院公布的民法典全文](https://www.court.gov.cn/zixun/xiangqing/233181.html)，用于交叉核对。
- [最高人民法院关于审理技术合同纠纷案件适用法律若干问题的解释](https://ipc.court.gov.cn/zh-cn/news/view-6227.html)，2004年11月30日通过，2020年12月23日修正，修正版自2021年1月1日起施行。其中第17—19条涉及技术开发合同的适用范围及分类，未直接规定第858条第2款单项未履责的责任口径。
- [最高人民法院关于适用《中华人民共和国民法典》合同编通则若干问题的解释](https://www.court.gov.cn/zixun/xiangqing/419382.html)，法释〔2023〕13号，自2023年12月5日起施行。第1、2条提供合同解释和交易习惯认定依据，不直接规定技术开发风险的固定分担比例。

法源核对日期：2026年12月13日。

### 二、建模范围

第858条第1款处理履行过程中无法克服的技术困难造成的全部或部分研发失败。风险确定顺序为：

1. 能够确定风险分担的原约定。
2. 依第510条达成的补充协议。
3. 合同相关条款或者交易习惯。
4. 上述路径仍不能确定时，由当事人合理分担。

第2款的及时通知和适当减损义务以发现法定风险情形为触发条件，不以研发已经失败为必要条件。

本模块分别处理实际失败、风险发现、义务履行与扩损因果关系。第854、856条的违约责任及第591条的一般减损规则不在本模块内独立展开。

金额采用非负整数分。`baseLoss`、`otherIncrease`、`causalIncrease` 分别表示基础损失、非因果扩损和经认定的因果扩损。

`reasonableAllocation` 是两方基础损失分配的有限模型，要求金额守恒及外部合理性评价，不建立法定均分规则，也不将金额守恒视为合理性的充分条件。

布尔字段均为已经认定的事实。缺证、技术鉴定、及时性、措施适当性及因果归责应在模型外处理，不得将未知事实自动填为否定。

### 三、逐定理映射

以下定理均位于命名空间 `CnLaw.Semantics.DevelopmentRisk`。

| 条文及核验目的 | 定理与精确结论 |
|---|---|
| 第858条第1款，适用条件 | `risk_applies_iff`：风险规则适用，当且仅当处于履行过程中、存在无法克服的技术困难、困难造成失败且已经实际失败。 |
| 第1款，适用边界 | `outside_risk_scope`：风险适用条件为假时，不进入本款分担路径。 |
| 第1款，原约定优先 | `agreement_priority`：适用本款且原约定可确定时，选择原约定。 |
| 第1款、第510条，补充协议 | `supplement_priority`：适用本款、原约定不能确定而补充协议能够确定时，选择补充协议。 |
| 第1款、第510条，条款或习惯 | `terms_or_usage_priority`：前两项不能确定而相关条款或交易习惯能够确定时，选择该依据。 |
| 第1款，合理分担 | `reasonable_sharing_iff`：进入合理分担，当且仅当本款适用且前三种确定路径均不能确定。 |
| 第1款，两种失败 | `partial_total_failure_in_scope`：履行、无法克服的困难和失败因果条件满足时，全部失败与部分失败均进入适用域。 |
| 第1款，金额约束 | `reasonable_allocation_conserves`：满足外部合理性评价的分担方案，其两方份额之和等于基础损失，各份额均不超过基础损失。 |
| 第1款，非均分边界 | `unequal_allocation_witness`：外部评价接受30分与70分的条件下，模型允许100分基础损失的不等额分配；不证明该比例在具体案件中具有法定合理性。 |
| 第2款，义务产生 | `duties_required_iff`：通知减损义务产生，当且仅当处于履行过程中并已发现法定风险情形。 |
| 第2款，提前通知 | `duties_before_actual_failure`：义务已经产生而研发尚未失败时，第1款风险分担尚不适用，第2款义务仍然成立。 |
| 第2款，义务独立性 | `duties_independent_of_outcome`：任意改变研发结果，不改变通知减损义务是否产生。 |
| 第2款，义务前提 | `no_duty_no_liability`：未产生本款义务，不依据本款认定扩损责任。 |
| 第2款，因果关系 | `no_causal_increase_no_liability`：因果扩损为零时，不依据本款认定扩损责任。 |
| 第2款，完整履责 | `full_compliance_no_liability`：通知和减损两项义务均已履行时，不依据本款认定扩损责任。 |
| 第2款，确定责任 | `liability_pay_iff`：模型确认赔偿金额n，当且仅当义务已产生、因果扩损非零、两项均未履行且n等于因果扩损。此为保守确认分支，并不排除单项未履责责任。 |
| 第2款，解释复核 | `single_omission_review_iff`：进入复核状态，当且仅当义务已产生、因果扩损非零且仅一项义务未履行。 |
| 第2款，责任范围 | `liability_limited_to_causal_increase`：已经确认的赔偿金额等于因果扩损且不超过总损失。 |
| 第2款，损失分离 | `liability_independent_of_other_losses`：在其余事实不变时，任意改变基础损失和非因果扩损，不改变本款责任金额或状态。 |
| 第2款，结果独立性 | `liability_independent_of_outcome`：任意改变实际研发结果，不改变本款扩损责任结果。 |
| 第2款，解释适用域 | `candidates_share_domain`：两个候选解释均覆盖共同的通知减损义务适用域。 |
| 第2款，单项遗漏 | `mixed_omission_candidates_diverge`：存在因果扩损且仅一项未履责时，双项遗漏候选否定责任，任一遗漏候选肯定责任。 |
| 第2款，解释分歧 | `single_omission_disagreement`：共同适用域中存在及时通知但未适当减损且有因果扩损的具体分歧见证。 |
| 解释内核约束 | `candidates_not_current`：两个未经核验的候选解释均不进入现行可接受规则集。 |
| 第1、2款，边界 | `pre_failure_witness`：尚未失败但已经发现法定风险情形时，风险分担尚不适用而通知减损义务成立。 |
| 第1款，因果反例 | `unrelated_failure_witness`：虽存在无法克服的困难且研发全部失败，但两者无因果关系时，不进入第1款风险分担。 |
| 第2款，无因果反例 | `omission_without_causation_witness`：两项义务均未履行、基础损失100分、其他扩损50分、因果扩损零分，不成立本款扩损责任。 |
| 第1、2款，金额见证 | `enlarged_loss_only_witness`：总损失170分，其中基础损失100分、其他扩损50分、因果扩损20分；基础风险进入合理分担路径，本款赔偿仅为20分。 |
| 第2款，双向边界 | `both_mixed_directions_witness`：及时通知但未减损、已减损但未及时通知，两种单项遗漏在存在因果扩损时均进入复核状态。 |

### 四、待法学复核事项

第858条第2款有关未及时通知并采取适当措施的责任表述，是否要求两项义务同时违反，或者任一项违反且具有扩损因果关系即可成立本款责任，需要进一步法学复核。

通过 `CnLaw.Kernel.Interpretation` 并列建立：

- `bothOmissionsCandidate`：双项未履责假设。
- `eitherOmissionCandidate`：任一项未履责假设。

两者均使用 `.literal`、`.unverified` 及 `.counterfactualOrDraft`，明确属于未经核验的解释对照假设，不冒充有权解释。

本专题将上述分歧作为 `interpretiveGap` 待复核线索，不认定为已经证实的立法缺陷。

合理分担比例属于个案法律评价，不将其裁量空间认定为规范漏洞。

复核关联：[DevelopmentRisk 工作卡片](https://github.com/orgs/lean-cn-law/projects/1/views/1?pane=issue&itemId=339656606)。
