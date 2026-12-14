# 建设工程价款债权受让人的优先受偿审查

## 法源及版本

- 模块：
  `CnLaw.Semantics.CivilCommercial.Contracts.PriorityAssignee`
- 命名空间：`CnLaw.Semantics.PriorityAssignee`
- 看板：340260684
- 基线：`1e9ac5401196910fbbfefbfcd7d756d805a5a406`

| 法源 | 版别 | 施行日期 | 用途 |
| --- | --- | --- | --- |
| 民法典第807条 | 2020-05-28 | 2021-01-01 | 优先受偿基础 |
| 建工解释一第35、38、39条 | 2020-12-25 | 2021-01-01 | 承包人主体及工程质量相关规则 |
| 建工解释二第19条 | 2026-03-17 | 2026-06-30 | 受让人综合裁判 |
| 建工解释二第23条 | 2026-03-17 | 2026-06-30 | 时际适用 |

官方来源：

- [建工解释二，法释〔2026〕12号](https://www.court.gov.cn/zixun/xiangqing/504221.html)
- [建工解释一，法释〔2020〕25号](https://www.court.gov.cn/zixun/xiangqing/282111.html)
- [中华人民共和国民法典](https://www.court.gov.cn/zixun/xiangqing/233181.html)
- [建工解释二答记者问](https://www.court.gov.cn/zixun/xiangqing/504201.html)
- [配套典型案例](https://www.court.gov.cn/zixun/xiangqing/504211.html)

民法典采用已登记标识 `cn_03_001`。

两个司法解释分别使用待登记键
`construction_contract_interp1` 和
`construction_contract_interp2`。
语料文件存在不等于已完成全国库登记。

建工解释二于2026年3月17日通过，
6月29日公布，6月30日施行。
版别日、公布日和施行日不得混同。

## 第19条：综合裁判而非封闭要件

第19条要求人民法院综合相关因素裁判受让人的
建设工程价款优先受偿主张。

模型分别保留：

| 原文因素 | 类型化对象 | 实际证据字段 |
| --- | --- | --- |
| 建设工程是否竣工验收合格 | `Factor.completionAcceptance` | `completionAcceptance` |
| 工程价款是否结算 | `Factor.priceSettlement` | `priceSettlement` |
| 债权转让合同是否有效 | `Factor.assignmentValidity` | `assignmentValidity` |
| 受让人是否已经支付了合理转让款 | `Factor.reasonableTransferPayment` | `reasonableTransferPayment` |

`factorModel` 表示明列因素的范围，
`factorMapping` 提供逐项原文映射。

`factorEvidence` 将每项因素连接到实际输入，
`review` 使用该名单生成审查结果，
不存在只用于形式覆盖的独立空转枚举。

“等因素”为开放列举。
`otherFactors` 保留外部提供的其他相关因素及证据状态。
空列表不表示不存在其他因素。

不设置统一权重、评分、投票、合取或者数值门槛。
不把四项明列因素解释为优先受偿成立的
共同必要条件或者共同充分条件。

## 受偿对象及动作分类

| 原文词项 | 类型化表示 | 类别 |
| --- | --- | --- |
| 折价 | `Proceeds.discount` | 非动作：所主张的价款对象 |
| 拍卖 | `Proceeds.auction` | 非动作：所主张的价款对象 |
| 主张优先受偿 | `Action.request` | 受让人的请求行为 |
| 作出裁判 | `Action.decide` | 人民法院的裁判行为 |

`proceedsMapping` 和 `actionMapping`
分别与实际类型化名单对应。

动作使用共享 `ActionVocabulary.Action`，
不重复定义专题动作枚举。
两个动作分别对应不同主体。
不从受让人的请求行为推导其享有裁判权、
工程处分权或者独立的拍卖请求权。

`proceedsEvidence` 与 `claimApplicability`
分别处理受偿对象的证据及请求类型。

折价、拍卖并非模型中强制互斥的请求对象。

## 第23条：适用边界

| 已核实情况 | 本解释适用状态 |
| --- | --- |
| 2026-06-29受理的一审案件 | negated |
| 2026-06-30新受理的一审案件 | established |
| 2026-07-01新受理的一审案件 | established |
| 受理日期未知，其余时际条件成立 | undetermined |
| 明确不是新受理一审案件 | negated |
| 明确不是建设工程施工合同纠纷 | negated |

表中肯定状态以相应案件类别事实已确认为前提。

`temporalApplicability` 接收已核实的法院受理日期，
先校验公历年月日，再比较日期。无效日期与缺失日期均不能确定日期条件。

不以起诉、合同订立、债权转让或裁判日期替代受理日期。
不执行月份换算或期间长度计算。
受理日期的真实性由外部证据确认，公历合法性由模型校验。

第23条适用判断为否定，
不表示当事人的实体请求应被驳回。

## S1：审查信息保留

实际模型：`reviewModel.expected`。

分别呈现四项明列因素、两类受偿对象及开放因素。

`assertedAssignee` 仅识别以受让人身份提出的主张，
不预先认定债权转让合同有效。

证据状态：

- `established`：对应命题已获肯定认定；
- `negated`：对应命题已获否定认定；
- `undetermined`：缺少材料、尚未认定或存在争议。

模型输出 `comprehensiveReviewRequired`
表示第19条综合裁判规则的适用状态，
不是优先受偿权是否成立的结论。

即使合同效力或付款情况为否定或未知，
也不能单凭该状态取消第19条综合裁判审查。

## S2：因素独立变化

固定案件受理信息、请求主体及受偿对象，
分别改变合同效力或合理转让款支付状态。

| 合同效力 | 合理转让款支付 | 模型行为 |
| --- | --- | --- |
| established | established | 保留两项肯定信息 |
| negated | established | 改变合同效力信息 |
| undetermined | established | 保留合同效力未知 |
| established | negated | 改变付款信息 |
| established | undetermined | 保留付款未知 |

改变任意一项因素的证据状态，
对应实际审查结果发生变化。

未知不等于否定。
模型不自行认定合同效力或合理转让款标准。
表中各项均不直接推出最终支持或驳回结果。

## 定理导航

以下定理均位于 `CnLaw.Semantics.PriorityAssignee`。

| 定理 | 核验内容 |
| --- | --- |
| `listed_factors_preserved` | 四项明列因素完整保留 |
| `claimed_proceeds_preserved` | 两类价款对象保留 |
| `other_factors_preserved` | 开放因素完整保留 |
| `review_scope_exact` | 时际与请求判断接入实际模型 |
| `invalid_acceptance_date` | 无效日期不能确定日期条件 |
| `acceptance_before_effective` | 施行日前受理排除 |
| `acceptance_on_or_after_effective` | 施行当日及以后日期边界 |
| `acceptance_unknown_preserved` | 日期缺证保留未知 |
| `not_new_first_instance` | 非新受理一审边界 |
| `review_scope_independent_of_factors` | 不把因素作为启动审查的门槛 |
| `assignment_validity_changes_review` | 合同效力变化反映到结果 |
| `reasonable_payment_changes_review` | 付款状态变化反映到结果 |
| `unknown_validity_not_negated` | 合同效力未知与否定分离 |
| `unknown_payment_not_negated` | 付款未知与否定分离 |
| `applicable_review_actions` | 实际模型关联共享动作 |

匿名 `example` 提供非空合成对照，
涵盖不同因素组合、两类价款对象、日期边界、
合同效力及付款状态逐项改变。

## 跨条核验及范围限制

民法典第807条提供优先受偿基础。
建工解释一第35条涉及与发包人订立施工合同的承包人。
第38、39条分别涉及工程质量合格以及未竣工但质量合格的情形。

第19条专门规定受让人的综合裁判。
不能直接调用原承包人模型的主体排除结论，
机械否定受让人的请求。

现有 `ConstructionPricePriority` 模块保持不变。
本模块不重做工程价款范围、具体工程确认、
顺位分配、行使期限和放弃限制判断。

不把竣工验收合格等同于所有场景下的工程质量合格。
不自行确定债权转让合同效力。
不自行确定合理转让款金额、比例或付款期限。

第19条保留综合裁判空间，
本模块不将该空间登记为立法漏洞或规范矛盾。

## 案例与核验状态

已核对最高人民法院2026年6月29日发布的
六件建设工程施工合同纠纷配套典型案例，
未发现直接说明第19条受让人优先受偿规则的案例。

模型对照均为合成场景，不冒充真实案例。

目标模块已用 Lean 4.36.0 编译通过。编译结果不能单独证明与法源一致或已获独立法学认可。
