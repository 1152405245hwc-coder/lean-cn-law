# 建工资质借用：交易相对人与表见代理

## 模型及审查问题

- 专题：JG5。
- 模块：[QualificationAgency.lean](../../../CnLaw/Semantics/CivilCommercial/Contracts/QualificationAgency.lean)。
- 命名空间：`CnLaw.Semantics.QualificationAgency`。

资质借用方以建筑施工企业名义对外交易时，
相对人请求该企业承担民事责任，需要满足哪些条件？
代理权瑕疵、合理信赖及证据未知应当如何区分？

## 一、法源及版本

| 法源 | 版别日期 | 施行日期 | 法源声明 |
|---|---|---|---|
| 法释〔2026〕12号第5条 | 2026-03-17 | 2026-06-30 | `art5Source` |
| 同解释第23条第1款 | 2026-03-17 | 2026-06-30 | `art23p1Source` |
| 同解释第23条第2款 | 2026-03-17 | 2026-06-30 | `art23p2Source` |
| 同解释第23条第3款 | 2026-03-17 | 2026-06-30 | `art23p3Source` |
| 民法典第172条 | 2020-05-28 | 2021-01-01 | `art172Source` |
| 法释〔2022〕6号第28条第1款 | 2021-12-30 | 2022-03-01 | `generalArt28p1Source` |
| 同解释第28条第2款 | 2021-12-30 | 2022-03-01 | `generalArt28p2Source` |

官方原文：

- [建设工程施工合同司法解释（二）](https://www.court.gov.cn/zixun/xiangqing/504221.html)
- [中华人民共和国民法典](https://www.court.gov.cn/zixun/xiangqing/233181.html)
- [民法典总则编司法解释](https://www.court.gov.cn/zixun/xiangqing/347221.html)

解释二于2026年3月17日通过、6月29日公布、
6月30日施行。总则编司法解释于2021年12月30日通过，
2022年2月24日公布、3月1日施行。

版别日期采用语料元数据所载通过日期，
不混同公布日期与施行日期。

民法典使用已登记标识 `cn_03_001`。

两份司法解释分别使用待登记键：

- `construction_contract_interp2`
- `civil_code_general_interp`

登记依据：

- [全国法律库索引](https://github.com/lean-cn-law/lean-cn-law/blob/d3f8cb27fe1615457c188b341a5dfe42ee421fc2/reports/national_300_skeleton_index.json)
- [解释二语料](https://github.com/lean-cn-law/lean-cn-law/blob/d3f8cb27fe1615457c188b341a5dfe42ee421fc2/corpus/construction_contract_interp2.md)
- [总则编司法解释语料](https://github.com/lean-cn-law/lean-cn-law/blob/d3f8cb27fe1615457c188b341a5dfe42ee421fc2/corpus/civil_code_general_interp.md)

待登记不表示规范未生效，
也不表示已经完成独立抽取 Norm 的对应核验。

## 二、JG5-S1：借名交易及责任请求

### 中性问题

借用资质的单位或者个人以出借资质企业名义
购买建筑材料、建筑构配件、设备或者租赁设备时，
交易类别与请求对象如何进入第5条判断？
其他交易是否当然排除？

### 明列主体与动作

| 原文词项 | 类型化表示 |
|---|---|
| 借用资质的单位 | `BorrowerKind.organization` |
| 个人 | `BorrowerKind.individual` |
| 购买建筑材料 | `TransactionAction.purchaseMaterials` |
| 建筑构配件 | `TransactionAction.purchaseComponents` |
| 设备 | `TransactionAction.purchaseEquipment` |
| 租赁设备 | `TransactionAction.leaseEquipment` |
| 请求该建筑施工企业承担民事责任 | `ClaimAction.requestEnterpriseResponsibility` |

购买建筑构配件、设备的动作含义来自同一句中的
共同谓语“购买”，不将对象名词解释为独立动作。

`borrowerList`、`transactionList`、`claimList`
及对应 `EnumerationMapping` 锚定法定明列值。

`BorrowerKind` 是非动作类型。

`TransactionAction` 和 `ClaimAction` 是动作类型。

`transactionAdapter` 将订立相应交易的行为成分
映射到共享 `Action.conclude`；
`claimAdapter` 将提出责任请求映射到 `Action.request`。

共享动作不替代具体交易对象、请求对象及法律效果。

### 开放列举

第5条使用“等”，不宜将四项明列交易直接封闭化。

`transactionEvidence` 区分：

| 输入 | 判断 |
|---|---|
| 已认定属于明列交易 | 成立 |
| 其他交易，依法认定属于本条范围 | 成立 |
| 其他交易，依法认定不属于本条范围 | 不成立 |
| 其他交易，法律范围尚未确定 | 未知 |
| 交易类别尚未查明 | 未知 |

其他交易不是新增法定枚举项。
不能仅因交易与工程有关就自动认定适用第5条。

最终判断还要求：

- 存在资质借用事实；
- 以同一出借资质企业名义实施交易；
- 请求人为该交易相对人；
- 请求指向该出借资质企业；
- 符合表见代理规定。

### 模型与定理

- `every_listed_borrower_recognized`
- `every_listed_transaction_recognized`
- `other_transaction_external_assessment`
- `art5_claim_scope_iff`
- `art5_all_listed_combinations`
- `art5_open_transaction_result`
- `no_counterparty_no_art5_support`
- `wrong_enterprise_name_no_art5_support`

`art5_all_listed_combinations` 覆盖两个借用主体、
四种明列交易及三种代理权瑕疵状态的全部组合，
其他必要事实固定为已认定成立。

这不是对现实中所有交易当然有效的判断。

## 三、JG5-S2：表见代理构成

### 中性问题

行为人没有代理权、超越代理权或者代理权终止后
仍然实施代理行为时，资质借用事实是否足以
证明相对人具有合理信赖？

### 民法典第172条

| 原文词项 | 类型化表示 |
|---|---|
| 没有代理权 | `AuthorityDefect.absent` |
| 超越代理权 | `AuthorityDefect.exceeded` |
| 代理权终止后 | `AuthorityDefect.terminated` |

`AuthorityDefect` 表示法律状态，属于非动作类型。

`authorityList`、`authorityMapping` 对应实际法定名单，
`authorityEvidence` 在个案判断中使用该名单。

未查明代理权状态不等于已认定无权代理。
实际具有代理权时，不走本模块的表见代理路径，
但不因此否定有权代理的法律效力。

### 总则编司法解释第28条

| 明列条件 | 类型化表示 |
|---|---|
| 存在代理权的外观 | `RelianceCondition.appearance` |
| 相对人不知道行为人行为时没有代理权，且无过失 | `RelianceCondition.goodFaithWithoutFault` |

`RelianceCondition` 是非动作类型。

`relianceEvidence` 实际使用 `relianceList.expected`，
将两个条件作合取判断。

第二项进一步核验：

- `unawareAtAct`：行为发生时不知道无代理权；
- `withoutFault`：相对人无过失。

不能从代理权外观直接推定善意无过失，
也不能从借用资质、借名、印章或者交易对象单独推定。

### 举证责任

依第28条第2款：

- 相对人对代理权外观承担举证责任；
- 被代理人对相对人不符合善意无过失条件承担举证责任。

模型输入为依法评价后的事实认定状态，
不是某一方是否提交了证据的记录。

模型不重新分配举证责任，
也不要求相对人证明本应由被代理人承担反证责任的事项。

举证期限届满、举证不能后果以及最终事实认定，
由外部法律评价完成。

### 反例与定理

- `every_authority_defect_recognized`
- `art5_each_authority_defect`
- `reliance_components`
- `reliance_support_iff`
- `art172_support_iff`
- `appearance_refuted`
- `knowledge_of_no_authority_refutes`
- `counterparty_fault_refutes`
- `unknown_fault_with_other_conditions`
- `unknown_appearance_cannot_establish`
- `supported_requires_reasonable_reliance`

在其他条件不变时，分别改变代理权外观、
相对人是否知情、是否有过失及证据未知状态。

已认定反面事实产生本路径条件不成立的结果。
仅仅未知不直接产生反面事实。

## 四、第23条时际适用

使用共享 `CnLaw.TimePeriod.Ymd.valid` 验证日期，
使用实际受理日而非合同签订、交易发生、起诉或者裁判日。

以下假定其他事实成立：

| 新受理一审案件受理日 | 第23条范围 | 第5条支持条件 |
|---|---|---|
| 2026-06-29 | 不适用 | 不评价 |
| 2026-06-30 | 适用 | 成立 |
| 2026-07-01 | 适用 | 成立 |
| 日期未知 | 未知 | 不评价 |
| 2026-06-31 | 未知 | 不评价 |
| 2026-02-29 | 未知 | 不评价 |
| 2026-13-01 | 未知 | 不评价 |

已经认定不属于新受理一审建设工程施工合同纠纷时，
第23条范围不成立。

- `art23_valid_acceptance`
- `art23_invalid_acceptance`
- `art23_missing_acceptance`
- `art23_scope_iff`
- `outside_scope_no_merits`
- `unknown_scope_no_merits`
- `art172_independent_of_acceptance`

解释二时际范围与民法典第172条的构成评价分离。

## 五、完整法律模型与判断边界

| 绑定 | 实际判断 |
|---|---|
| `temporalModel` | `temporalScope` |
| `apparentAgencyModel` | `apparentAgencyEvidence` |
| `qualificationAgencyModel` | `assess` |

`qualificationAgencyModel.expected` 返回：

| 返回值 | 含义 |
|---|---|
| `(some true, some true)` | 第5条支持条件成立 |
| `(some true, some false)` | 第5条必要条件已认定不成立 |
| `(some true, none)` | 第5条必要事实尚未查明 |
| `(some false, none)` | 超出第23条适用范围 |
| `(none, none)` | 第23条适用范围尚未查明 |

核心全称证明：

- `art5_support_iff`
- `supported_requires_borrowing`
- `supported_requires_counterparty`
- `supported_requires_reasonable_reliance`
- `qualified_scope_preserves_agency_result`
- `bound_model_is_actual_assessment`

本模型不判断第6条转包、违法分包，
第7条代位权、价款金额、责任份额或者最终清偿结果。

不将本条不适用或者表见代理未成立，
推导为实体请求当然败诉。

## 六、其他合理解释及实务边界

1. 对第5条“等”的范围，存在基于工程交易类型
   作较窄理解与基于交易安全作较广理解的可能。
   本模型保留外部法律评价，不预先纳入借款、
   债务确认或者任意工程相关行为。

2. 对代理权外观，应结合外观形成原因、
   与被代理人的关联及具体交易审查。
   本模型不将某种单一凭证固定为充分条件。

3. 对独立买卖、租赁合同纠纷能否直接适用解释二，
   应结合第5条规范目的、第23条案件范围及具体案由判断。
   本模型不将所有工程关联交易诉讼自动归入
   新受理一审建设工程施工合同纠纷。

4. 有权代理、追认及其他责任基础可能独立成立。
   不在本模型中作排除性裁判。

上述边界不是已经证成的法律缺陷，
也不宣称不同解释必然形成真实规范冲突。

## 七、公开案例校准

最高人民法院第二巡回法庭发布的
[东北三省法院服务东北老工业基地振兴典型案例（2017）](https://www.court.gov.cn/xunhui2/xiangqing/83142.html)
案例四：赵延成与朝阳建设集团有限公司、白鹏民间借贷纠纷案。

该历史案例区分不同交易发生时点，
结合当事人身份关系、代理权限与相对人的认识
判断表见代理。

可用于校准：

- 应针对具体交易发生时认定合理信赖；
- 项目负责人身份不足以自动证明代理权限；
- 后续确认行为不能当然补足先前交易的代理条件。

该案发生于民法典施行前，且涉及民间借贷，
不能直接作为解释二第5条适用范围的确认依据，
也不能替代现行总则编司法解释的举证责任规则。

最高人民法院于解释二公布时发布的
[六个建设工程施工合同纠纷典型案例](https://www.court.gov.cn/zixun/xiangqing/504211.html)
未发现直接针对第5条表见代理构成的配套案例。

尚未核实以现行第5条作为直接裁判依据、
并公开完整事实的对应生效裁判。

Lean 中的 `witness` 与全部反例为合成输入，
不冒充真实案例或者实证裁判比例。
