# 建设工程修复费用请求

Lean 模块：
[ConstructionRepairCosts.lean](../../../CnLaw/Semantics/CivilCommercial/Contracts/ConstructionRepairCosts.lean)

命名空间：`CnLaw.Semantics.ConstructionRepairCosts`

## 一、法源及版本

| 规范 | 条款 | 版别 | 施行日期 | Norm 登记状态 |
|---|---|---|---|---|
| [建设工程施工合同司法解释（二）](https://www.court.gov.cn/zixun/xiangqing/504221.html)，法释〔2026〕12号 | 第16条第1、2款，第23条 | 2026-03-17 | 2026-06-30 | `.pending "construction_contract_interp2"` |
| [中华人民共和国民法典](https://www.court.gov.cn/zixun/xiangqing/233181.html) | 第801条、第793条第2款第1项 | 2020-05-28 | 2021-01-01 | `.registered "cn_03_001"` |
| [建设工程施工合同司法解释（一）](https://www.court.gov.cn/zixun/xiangqing/282111.html)，法释〔2020〕25号 | 第12条、第16条 | 2020-12-25 | 2021-01-01 | `.pending "construction_contract_interp1"` |

解释二于2026年6月29日公布。
语料版别采用审判委员会通过日期2026年3月17日，
不与公布日期或者施行日期混同。

解释一、解释二均已有仓库语料；
语料收录不等于全国 Norm 登记完成。

## 二、JG16-S1：未通知即请求先行支付

### 中性核验问题

因承包人原因导致工程质量不符合约定时，
发包人是否已经通知承包人修复，
对先行支付修复费用的请求有何影响？

通知已经作出是否意味着法院必然支持先行支付请求？
通知事实尚未查明与已经证明未通知是否相同？

### 原文与模型

依据解释二第16条第1款，未通知修复而直接请求判令
承包人先行支付修复费用，属于该款明确不予支持的情形。

民法典第801条提供施工人无偿修理、返工、改建
以及合理期限的规范基础。

`repairModel` 根据适用范围、请求类型、承包人原因、
质量不符合约定及通知证据执行判断。

| 通知状态 | 第16条第1款判断 |
|---|---|
| 已证明未通知 | 明确不予支持先行支付请求 |
| 已证明通知 | 特定否定条件未成立，不当然支持 |
| 通知事实未查明 | 保留事实不确定 |

承包人原因被证伪与尚未查明分别处理。
没有相应请求、工程质量符合约定等情况，
不能通过本款推出其他请求权不存在。

### 证明

- `advance_notice_partition`：任意第二款相关事实下的通知三分边界。
- `advance_notice_never_positive`：第一款不能反向产生肯定给付结论。
- `advance_readings_agree`：两种解释对照在第一款保持一致。
- `contractor_cause_required`、`contractor_cause_unknown`：
  区分承包人原因的反证与缺证。
- `s1_notice_mutation`、`s1_causation_mutation`：
  单字段改变导致相应判断变化。
- `s1_quality_and_claim_mutation`：质量条件及请求条件对照。

## 三、JG16-S2：拒修、逾期未修复达标与实际修复

### 中性核验问题

承包人拒绝修复，或者在合理期限内未修复至符合约定时，
发包人实际修复前后，是否适用相同的费用承担规则？

已经取得修复费用鉴定意见，但尚未修复，
是否足以适用第二款？

合理费用证据不足与费用不合理已经得到证明，
是否具有相同的模型结果？

### 原文与模型

依据解释二第16条第2款，
拒绝修复与合理期限内未修复达标为择一条件。

在共同事实成立且属于本解释适用范围的前提下：

| 拒修 | 合理期限内未修复达标 | 发包人已修复 | 合理费用证据 | 文义路径 |
|---|---|---|---|---|
| 是 | 否 | 是 | 已建立 | 支持 |
| 否 | 是 | 是 | 已建立 | 支持 |
| 未知 | 是 | 是 | 已建立 | 支持 |
| 否 | 否 | 是 | 已建立 | 特别支持规则未成立 |
| 否 | 未知 | 是 | 已建立 | 事实不确定 |
| 是 | 否 | 否 | 已建立 | 特别支持规则未成立 |
| 是 | 否 | 未知 | 已建立 | 事实不确定 |
| 是 | 否 | 是 | 已证伪 | 特别支持规则未成立 |
| 是 | 否 | 是 | 未查明 | 事实不确定 |

表内仅表示第16条第2款的判断，
不等于对整个案件作出胜诉或败诉认定。

`reasonableCosts` 针对能够认定的合理费用部分，
不要求全部申报费用均合理，也不附加全部价款实际付清条件。

实际修复与修复计划、报价、鉴定意见分别认定。
合理期限及修复是否达标由外部证据和裁判确定。

### 证明

- `refusal_suffices_as_ground`、`timeout_suffices_as_ground`：
  两种独立触发条件。
- `both_grounds_refuted`、`unknown_alternative_not_refuted`：
  明确反证与未知条件。
- `post_refusal_support`、`post_timeout_support`：
  一项成立即可满足择一条件。
- `post_before_repair_not_supported`：
  对任意其余证据，尚未修复不成立第二款支持判断。
- `post_repair_unknown_preserved`：
  实际修复事实未知时保留不确定。
- `post_cost_evidence_partition`：合理费用证据三分。
- `post_support_iff`：第二款文义路径肯定判断的充要条件。
- `s2_refusal_alternative_mutation`、
  `s2_timeout_alternative_mutation`、
  `s2_actual_repair_mutation`、
  `s2_reasonable_cost_mutation`：具体变异锚。

## 四、其他合理解释及其边界

最高人民法院同期
[答记者问](https://www.court.gov.cn/zixun/xiangqing/504201.html)
强调发包人通知承包人修复及承包人修复达标的要求。

因此保留两个可执行对照路径：

1. 文义及体系路径：第二款明列的拒修或者合理期限内未修复
   达标等事实已经成立时，不再额外设置独立通知证明门槛。
2. 严格通知路径：第二款亦要求修复前的通知事实成立。

`repairModel.expected` 的第一项表示前者，
第二项表示后者。

| 其他第二款条件 | 通知 | 文义路径 | 严格通知路径 |
|---|---|---|---|
| 均成立 | 已通知 | 支持 | 支持 |
| 均成立 | 已证明未通知 | 支持 | 特别支持规则未成立 |
| 均成立 | 通知未知 | 支持 | 事实不确定 |

上述对照以拒修等事实已经独立得到证明为前提。
不得仅因发包人声称承包人拒修，就推定相关事实成立。

严格路径未成立不等于第一款明确不予支持；
第一款针对的是先行支付请求，而非所有修复后费用请求。

对于承包人主动明确拒修、无法通知、紧急排险等情形，
通知要求是否存在替代或者例外，仍需个案法律审查。
本模型不创设一般例外，也不将通知解释分歧认定为立法瑕疵。

对应定理：

- `strict_support_implies_literal`
- `post_readings_agree_when_notified`
- `post_notice_reading_disagreement`
- `post_unknown_notice_reading_disagreement`
- `s2_notification_reading_mutation`

## 五、第23条适用范围

仅以法院实际受理日期和新受理一审案件属性判断。

| 受理日期及案件属性 | 第23条结果 |
|---|---|
| 2026-06-29，新受理一审 | 不适用 |
| 2026-06-30，新受理一审 | 适用 |
| 2026-07-01，新受理一审 | 适用 |
| 日期未知，新受理一审 | 事实不确定 |
| 2026-06-31 | 日期异常 |
| 2026-02-29 | 日期异常 |
| 已证明不属于新受理一审 | 不适用 |
| 施行日后受理，一审属性未知 | 事实不确定 |

采用共享 `CnLaw.TimePeriod.Ymd.valid` 和 `Ymd.lt`。
不接受非法日期，不以起诉日期替代实际受理日期。

`temporalModel` 的结果实际接入两类费用请求判断。
不适用解释二不代表当事人依据民法典或其他规范的请求失败。

对应定理：

- `temporal_invalid_date`
- `temporal_before_effective`
- `temporal_on_or_after_effective`
- `temporal_stage_partition`
- `temporal_missing_date`
- `temporal_date_boundary`
- `temporal_invalid_concrete`
- `temporal_exclusion_not_merits`
- `temporal_uncertainty_propagates`
- `s1_temporal_mutation`
- `s2_temporal_mutation`
- `s2_non_first_instance_mutation`

## 六、模型绑定与类型化映射

| 声明 | 用途 |
|---|---|
| `temporalModel` | 第23条实际适用判断 |
| `repairModel` | 第16条两款及解释对照的实际判断 |
| `claimModel` | 两类费用请求动作 |
| `claimMapping` | 两类请求的原文词项映射 |
| `claimActionAdapter` | 共享 `Action.request` 适配 |
| `groundModel` | 第二款两个明列事实条件 |
| `groundMapping` | 拒修与合理期限内未修复达标的词项映射 |

请求动作均属于共享请求概念，但具体法律对象不同，
不得因共享动作一致而合并请求判断。

两个修复条件属于事实触发条件，不代表法定动作权限。
`groundEvidence` 将其接入 `replacementRepairGround`，
进而接入 `postRepairEvidence` 和 `repairModel`。

事实证据使用共享 `FactStatus`，
不另造法定枚举项表示证据缺失。

`claim_mapping_exact`、`ground_mapping_exact`、
`claims_remain_distinct`、`claim_adapter_exact`、
`ground_evidence_exact`、`alternative_grounds_exact`
锁定相关词项、类型、适配及实际证据投影。

## 七、跨规范边界与公开案例校准

解释一第12条规定的减少支付工程价款请求，
不同于解释二第16条的先行支付或者实际修复后费用请求。

解释一第16条涉及反诉合并审理，
不是对任何修复费用实体请求当然予以支持。

民法典第793条第2款适用于合同无效且验收不合格的相关情形，
不得将其全部条件无区别移植至解释二第16条。

最高人民法院2026年6月29日发布的
[建设工程施工合同纠纷典型案例](https://www.court.gov.cn/zixun/xiangqing/504211.html)
案例六涉及修复费用鉴定，但公布的裁判结果针对合同解除、
退场及现场移交，其他争议继续审理。

该案例不能作为第16条修复费用请求已获支持的直接裁判依据。
本次核验未取得足以独立校准第16条两种通知解释的公开裁判全文。

本模块不处理保证金、优先受偿、具体费用计算、
过错比例分配、合同效力、诉讼时效及其他独立请求权。
