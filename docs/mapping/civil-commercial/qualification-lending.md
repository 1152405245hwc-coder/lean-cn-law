# 建设工程资质出借、借名承揽与折价补偿

- Lean 模块：`CnLaw.Semantics.CivilCommercial.Contracts.QualificationLending`
- 主要法源：法释〔2026〕12号第三条、第二十三条。
- 公布日期：2026-06-29。
- 施行日期：2026-06-30。
- 全国 Norm 登记状态：民法典（`cn_03_001`）与建筑法（`cn_05_029`）已登记；建工解释（一）与建工解释（二）待登记。

## 法源与版本

| 法源 | 版别 | 官方原文 |
|---|---|---|
| 建工解释（二）第3、23条 | 2026-03-17 | [最高人民法院](https://www.court.gov.cn/zixun/xiangqing/504221.html) |
| 民法典第153、157、793条 | 2020-05-28 | [中国政府官方转载](https://www.cac.gov.cn/2020-06/01/c_15925617772683192.htm) |
| 建筑法第26条 | 2019-04-23修正 | [北京市人民政府](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/202307/t20230719_3165353.html) |
| 建工解释（一）第1条 | 2020-12-25 | [最高人民法院](https://www.court.gov.cn/zixun/xiangqing/282111.html) |

## JG3-S1：合同效力与费用请求

**核验问题：** 建筑施工企业实施资质出借或者允许他人借名承揽时，
合同效力、资质借用费和使用费请求应如何分别判断？

### 模型与解释

- `lendingStatus`：两个行为路径取析取，不要求同时成立。
- `contractBinding`：认定相应资质借用或借名合同无效。
- `feeBinding`：分别判断建筑施工企业提出的两类约定费用请求。
- `LendingAct`、`FeeKind`：保留原文明列类别。
- `lendingActMapping`、`feeKindMapping`：提供原文术语与类型化值的对应。
- `lendingActionConcepts`：适配共享行为概念，不产生合法授权。

### 定理与反例

- `either_lending_act_suffices`
- `both_lending_acts_refuted`
- `unverified_lending_not_refuted`
- `art3p1_contract_invalid`
- `art3p1_agreed_fee_denied`
- `art3p1_unclaimed_fee`
- `art3p1_fee_agreement_unverified`
- `art3p1_fee_agreement_refuted`
- `art3p1_contract_independent_of_quality_and_fees`

分别提供仅出借资质、仅允许借名、两者均被否定、
事实未证以及两类费用请求相互独立的合成对照。

### 解释边界

不将借用合同无效直接扩张为所有关联交易无效。
费用的真实性质需要认定；合法服务的独立对价、
已支付费用的返还及损失赔偿不由本款模型决定。

## JG3-S2：借用方折价补偿

**核验问题：** 工程质量合格时，借用方依据付款约定向建筑施工企业
提出折价补偿请求，付款约定不明或者质量尚未查明会如何影响判断？

### 模型与解释

- `compensationBinding`：实际可执行的折价补偿判断。
- `BorrowerKind`、`borrowerKindMapping`：单位与个人分别覆盖。
- `CompensationAssessment.route`：原则上的请求支持。
- `CompensationAssessment.specificReference`：具体参照内容的可确定性。
- `statutoryResultMapping`：对应合同无效、费用不予支持、
  折价补偿依法支持三项原文效果。

付款约定存在但内容不明时，保留原则上的补偿路径，
具体参照内容交由进一步解释和证据认定。

付款约定不存在时，保留其他可能的补偿依据审查；
付款约定是否存在尚未查明时，返回缺证状态。

### 定理与反例

- `art3p2_compensation_supported`
- `art3p2_unclear_payment_terms`
- `art3p2_missing_payment_terms`
- `art3p2_no_payment_agreement`
- `art3p2_quality_unverified`
- `art3p2_quality_refuted`
- `art3p2_route_independent_of_fee_claims`

单位与个人均有正面见证。单因素对照覆盖付款约定内容不明、
付款约定不存在、付款约定未证、工程质量未证和质量不合格。

另有合成见证表明：资质借用合同无效与折价补偿请求获得
原则支持可以同时成立。

### 其他合理解释

对于付款约定内容尚不明确的情形，可以区分：

1. 原则确认补偿请求路径，具体参照内容另行确定；
2. 在付款约定内容查明前，暂不作出具体请求支持判断。

模型以同一结果中的两个投影分别保留上述判断层次，
不将第二种口径解释为实体请求权当然不存在，
也不声称两种口径已经获得司法实践统一确认。

质量合格与否由外部证据认定。本模块不决定修复后验收、
质量鉴定标准或质量不合格情况下的其他责任。

## 第二十三条：时间适用边界

**核验问题：** 新解释的施行日期及新受理一审条件
是否实际约束第三条的全部判断？

- `applicabilityBinding`
- `art23_before_effective`
- `art23_on_or_after_effective`
- `art23_missing_date`
- `art23_invalid_date`
- `art23_non_first_instance`
- `art23_unknown_case_scope`
- `art3_outside_scope`

使用共享 `TimePeriod.Ymd` 验证日期。

| 输入 | 模型状态 |
|---|---|
| 2026-06-29新受理一审 | 本解释不适用 |
| 2026-06-30新受理一审 | 本解释适用 |
| 2026-07-01新受理一审 | 本解释适用 |
| 受理日期未知，已排除建设工程新受理一审 | 不适用 |
| 受理日期未知，案件类别未被否定 | 缺证 |
| 2026-06-31 | 异常日期 |
| 年份为0 | 异常日期 |
| 已证不属于相应新受理一审 | 本解释不适用 |
| 案件类型或审级未证 | 缺证 |

不适用本解释不能推导旧案实体败诉，
也不排除依据其他现行或历史规范进行判断。

## 公开案例校准

最高人民法院于2026-06-29发布的
[建设工程施工合同纠纷典型案例](https://www.court.gov.cn/zixun/xiangqing/504211.html)
案例一涉及资质借用合同无效以及向发包人请求折价补偿。

该案例可以辅助校准合同效力判断，但其直接请求发包人的
裁判路径属于第四条，不能作为第三条第二款借用方向
建筑施工企业请求补偿的完整实证样本。

最高人民法院同期
[答记者问](https://www.court.gov.cn/zixun/xiangqing/504201.html)
进一步说明无效合同下折价补偿与有效合同履行利益的区别。

未取得可逐项校准第三条两款全部条件的独立公开裁判样本。
模型反例为合成事实，不冒充真实案例。

## 未建模范围

不处理第四、第五、第六、第七条的独立请求路径，
不计算补偿数额，不判断行政处罚、没收违法所得、
工程价款优先受偿权或具体举证责任分配。

形式化结果仅针对明确输入下的规则逻辑，
不代替法学审查、证据认定或个案裁判。

在时际适用范围内，资质出借事实未查明不能覆盖已否定的请求、费用约定或质量条件。见 `art3_refuted_with_unknown_lending`。
