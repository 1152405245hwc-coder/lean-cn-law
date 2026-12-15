# 资质借用情形下发包人的折价补偿责任

- Lean 模块：`CnLaw.Semantics.CivilCommercial.Contracts.QualificationEmployer`
- 命名空间：`CnLaw.Semantics.QualificationEmployer`
- 场景：JG4-S1、JG4-S2

## 一、法源及版本

| 法源 | 条款 | 版别 | 施行日期 |
|---|---|---|---|
| [建工解释（二），法释〔2026〕12号](https://www.court.gov.cn/zixun/xiangqing/504221.html) | 第4条、第23条 | 2026-03-17 | 2026-06-30 |
| [中华人民共和国民法典](https://www.court.gov.cn/zixun/xiangqing/233181.html) | 第465条第2款、第793条第1款 | 2020-05-28 | 2021-01-01 |
| [建工解释（一），法释〔2020〕25号](https://www.court.gov.cn/zixun/xiangqing/282111.html) | 第1条第1款，特别是第2项 | 2020-12-25 | 2021-01-01 |

解释二于2026年3月17日通过、6月29日公布。
解释一于2020年12月25日通过、12月29日公布。

民法典采用已登记标识 `cn_03_001`。
两部司法解释分别采用待登记键
`construction_contract_interp2`、
`construction_contract_interp1`。
待登记键不代表全国法律库已经确认其登记及版别。

## 二、JG4-S1：订约时不知道且不应当知道

### 中性问题

借用资质的单位或者个人以出借企业名义订立施工合同后，
如果发包人订约时不知道且不应当知道资质借用情形，
借用方基于施工合同直接约束自己与发包人的理由提出折价补偿请求，
第4条第1款如何处理？

### 模型与解释

`art4p1Binding.expected` 实际执行 `rejectDirectClaim`。

判断分别核验：

1. 第23条适用范围；
2. 借用资质并以出借企业名义订立施工合同的事实；
3. 向发包人请求折价补偿；
4. 请求理由为施工合同直接约束借用方与发包人；
5. 订约时实际不知道且不应当知道。

两种知情基础由 `knowledgeList`、
`knowledgeMapping` 和 `knowledgeFact` 表示，
实际进入 `knowledgeEvidence`。

`some true` 表示触发本款不予支持规则；
`some false` 表示该规则未触发；
`none` 表示尚不足以确定。

不能由未证明发包人知道，直接推定发包人不知道；
也不能由实际不知道，直接推定其不应当知道。

### 定理与反例

| 定理 | 核验内容 |
|---|---|
| `knowledge_evidence_exact` | 明列知情基础与实际三值析取一致 |
| `both_knowledge_bases_refuted` | 两种知情基础均被反证 |
| `knowledge_missing_not_refuted` | 实际知情缺证不等于反证 |
| `constructive_missing_not_refuted` | 应知缺证不等于反证 |
| `ignorant_employer_direct_claim_rejected` | 全部前提满足时触发第一款 |
| `different_claim_ground_not_rejected_by_p1` | 不扩大至其他请求理由 |
| `unknown_knowledge_not_deemed_ignorance` | 未知不得自动转化为善意 |
| `actual_ignorance_alone_counterexample` | 实际不知但应知的反例 |
| `missing_as_refuted_counterexample` | 缺证错误替换为反证的反例 |
| `unrestricted_rejection_counterexample` | 扩大不予支持范围的反例 |

### 其他合理解释与边界

对证据不足案件，法院可能依据举证责任规则作出最终判断。
本模型处于事实认定与具体裁判之间的规则审查层，
不将证据未知自动等同于最终实体败诉。

第1款仅处理特定请求理由。
其他请求权基础是否成立，须依据相应规范独立审查。
模型不判断解释二第6条、第7条所涉路径。

## 三、JG4-S2：订约时知道或者应当知道

### 中性问题

借用方已经证明发包人订约时知道或者应当知道资质借用，
并就其施工的工程请求发包人支付折价补偿时，
法院应如何处理出借企业参加诉讼以及发包人的责任审查？

### 模型与解释

`art4p2Binding.expected` 实际执行 `reviewEmployer`。

任一知情基础经证明即可满足知情条件。
第二款不额外要求第一款所限定的直接约束请求理由。

规则触发后，`ResponsibilityReview` 同时表示：

- 应使出借资质的建筑施工企业作为第三人参加诉讼；
- 应根据付款和施工相关情况裁判发包人的责任。

第三人参加诉讼的明列途径：

| 原文词项 | 类型化值 | 共享动作 |
|---|---|---|
| 通知出借资质的建筑施工企业作为第三人参加诉讼 | `courtNotification` | `convey` |
| 同意其申请作为第三人参加诉讼 | `grantApplication` | `approve` |

由 `participationList`、`participationMapping`、
`participationActionAdapter` 关联法源和共享动作。

通知与同意申请为替代途径，不要求累计实施。
申请存在、申请不存在与申请事实未知分别表示。
通知途径的可用性不等于法院已经完成通知。

责任审查因素：

| 原文词项 | 类型化值 | 实际证据投影 |
|---|---|---|
| 发包人支付价款 | `employerPayment` | 向出借方、借用方支付价款的事实 |
| 借用资质的单位或者个人施工相关情况 | `constructionCircumstances` | 借用方、出借方实际施工的事实 |

`factorList`、`factorMapping` 与 `factorEvidence`
共同参与 `reviewInstructions` 的实际计算。

这些事实投影不构成封闭证据清单。
付款发生不等于付款完毕，存在施工不等于全部施工或质量合格。
具体数额、施工范围、质量、结算以及其他相关事实仍须查明。

### 定理与反例

| 定理 | 核验内容 |
|---|---|
| `actual_knowledge_suffices` | 实际知道即可满足知情条件 |
| `constructive_knowledge_suffices` | 应当知道即可满足知情条件 |
| `proven_knowledge_triggers_review` | 知情及相关请求条件满足后进入审查 |
| `unknown_knowledge_preserves_pending_review` | 缺证保留未知 |
| `refuted_knowledge_does_not_trigger_review` | 知情基础均被反证时不触发 |
| `own_work_claim_required` | 不扩大至非自身施工工程请求 |
| `triggered_review_requires_participation_and_assessment` | 程序与责任审查要求同时保留 |
| `participation_routes_preserve_application_evidence` | 两种途径及申请证据准确保留 |
| `assessment_preserves_both_fact_domains` | 两个事实领域均实际进入审查 |
| `direct_ground_does_not_gate_p2` | 第一款请求理由不构成第二款额外前提 |
| `application_does_not_change_substantive_factors` | 申请事实与实体审查因素相互独立 |
| `payment_does_not_change_participation_routes` | 付款变化不改变程序途径 |
| `construction_does_not_change_participation_routes` | 施工变化不改变程序途径 |
| `application_insensitive_counterexample` | 忽略申请证据的反例 |
| `payment_insensitive_counterexample` | 忽略付款事实的反例 |
| `construction_insensitive_counterexample` | 忽略施工事实的反例 |

### 其他合理解释与边界

两种第三人参加途径的具体选择、已经参加诉讼时如何处理，
以及程序义务是否实际履行，属于进一步的诉讼事实审查。

实际施工事实尚未查明时，已经触发的综合审查仍需进行。
这不意味着尚未证明施工亦可以获得折价补偿。

模型不把知情理解为合同当然有效，也不推定发包人全额责任。
民法典第793条相关质量条件及其他实体条件未被废除。
不计算折价补偿金额，不创设连带责任或固定责任上限。

## 四、第23条时际边界

`temporalBinding.expected` 实际执行 `applicable`，
使用共享 `CnLaw.TimePeriod.Ymd.valid` 和 `Ymd.lt`。

| 输入 | 第23条判断 |
|---|---|
| 2026-06-29新受理一审 | 不适用 |
| 2026-06-30新受理一审 | 适用 |
| 2026-07-01新受理一审 | 适用 |
| 施行后非新受理一审 | 不适用 |
| 受理日期未知，已排除建设工程新受理一审 | 不适用 |
| 受理日期未知，案件类别未被否定 | 未确定 |
| 2026-06-31等无效日期 | 未确定：无效日期 |
| 一审属性未知 | 未确定 |

日期使用案件受理日期，不使用合同订立日期。
超出解释二的适用范围，不代表实体请求不能成立。

相关定理：

- `before_effective_date`
- `on_or_after_effective_date`
- `non_first_instance_outside_scope`
- `unknown_instance_status`
- `missing_acceptance_date`
- `invalid_acceptance_date`
- `outside_scope_neither_rule_triggered`
- `unknown_scope_neither_rule_determined`
- `effective_date_boundary_counterexample`
- `nonvacuous_distinct_scenarios`

## 五、公开案例校准

[最高人民法院发布建设工程施工合同纠纷典型案例，
2026年6月29日，案例一](https://www.court.gov.cn/zixun/xiangqing/504211.html)：
某房地产公司与某建设公司、葛某建设工程施工合同纠纷案。

公开案例涉及发包人与借用方直接洽商、
收取履约保证金、借用方组织施工、
出借企业转付工程价款并参加诉讼等事实。

法院认定发包人订约时知道资质借用，
并综合付款与实际施工情况判令发包人承担折价补偿责任。

该案例与JG4-S2的事实审查结构相符。
案例公开文本没有明确披露第三人参加诉讼的具体启动途径，
不将其擅自标记为法院通知或者申请获准。

公开材料亦不足以重建具体补偿金额的完整计算过程，
故不作为金额计算测试。

JG4-S1未在该批六个配套典型案例中找到直接对应的反向案例。
其反例为依据第4条第1款构造的形式化见证，不是真实裁判。

另参见[最高法民一庭负责人答记者问](https://www.court.gov.cn/zixun/xiangqing/504201.html)。

## 六、结论边界

本专题核验特定请求理由下的不予支持规则、
知情情况下的第三人参加要求及责任综合审查结构。

形式化证明不代替证据认定、法律适用或个案裁判，
不据此登记新的法律缺陷，
亦不对第3条、第5条、第6条、第7条作出重复判断。
