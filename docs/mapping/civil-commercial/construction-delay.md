---

## 建设工程工期顺延、停缓建及损失赔偿

### 法律来源与版本

- 《中华人民共和国民法典》第798、803、804条，
  2020年5月28日通过，2021年1月1日起施行。
- 同法第591条：减损义务、扩损排除及合理减损费用。
- 同法第584、592条：损失赔偿范围及双方过错的相关背景。
- 官方文本：
  https://www.court.gov.cn/zixun/xiangqing/233181.html
- 最高人民法院《关于审理建设工程施工合同纠纷案件
  适用法律问题的解释（一）》第10条，
  法释〔2020〕25号，2021年1月1日起施行。
  https://www.court.gov.cn/zixun/xiangqing/282111.html
- 最高人民法院《关于审理建设工程施工合同纠纷案件
  适用法律问题的解释（二）》第17、21、23条，
  法释〔2026〕12号，2026年6月30日起施行。
  https://www.court.gov.cn/fabu/xiangqing/504221.html

核验日期：2026年12月13日。

Lean 模块：
`CnLaw.Semantics.CivilCommercial.Contracts.ConstructionDelay`

命名空间：`CnLaw.Semantics.ConstructionDelay`

### 一、法条与模型

| 条款 | 要件及法律效果 | 模型 |
|---|---|---|
| 798 | 隐蔽前承包人通知发包人检查 | `NoticeDuty`、`NoticePerformed` |
| 798 | 发包人未及时检查 | `Trigger798` |
| 798 | 工程日期顺延 | `Extension798` |
| 798 | 停工、窝工等损失赔偿 | `Direct798`、`Settlement` |
| 803 | 发包人负有约定供给义务 | `Facts.supplyObligation` |
| 803 | 原材料、设备、场地、资金、技术资料 | `SupplyKind` |
| 803 | 未按约定时间或要求供给 | `Trigger803` |
| 803 | 工期顺延及损失赔偿 | `Extension803`、`Direct803` |
| 804 | 因发包人原因中途停建或缓建 | `Trigger804` |
| 804 | 发包人弥补或者减少损失 | `OwnerMitigationDuty` |
| 804 | 未履行上述义务的已认定事实 | `OwnerMitigationFailure` |
| 804 | 停工、窝工、倒运、设备调迁、材料及构件积压等损失及经外部认定的实际费用 | `Scope804`、`Direct804` |
| 591 | 违约后守约方减损义务 | `ContractorMitigationDuty` |
| 591 | 未适当减损导致的扩损排除 | `Expansion`、`Money.net` |
| 591 | 合理减损费用 | `MitigationFee` |
| 建工解释（一）10 | 签证确认及及时申请替代路径 | `ConfirmationClear` |
| 建工解释（一）10 | 约定逾期失权及法定例外 | `TimeBarClear` |

### 二、事实及金额的解释

`Option Bool` 的 `none` 表示事实尚未认定。
`some false` 表示已经认定该事实为否。

未建立某项正向请求权证明，不等于法院已经作出
否定该请求权的终局裁判。

第803条的时间不合约与要求不合约为择一条件。
不要求二者同时发生。

第798条与第803条分别输入已经认定的因果工期，
不直接使用检查迟延天数或供给迟延天数代替
实际工期影响。工期与损失因果关系分别认定。

金额统一使用整数分，工期使用整数日。
`applicationBy` 仅比较已确定的同尺度日期，
不负责法定期间计算、节假日调整或送达认定。

金额结构：

- `gross`：已认定属于该损失项目的金额或实际费用。
- `excluded`：依据第591条认定不得赔偿的扩损。
- `paid`：已经就同一损失获得的赔偿。
- `expansion`：第591条适用及扩损因果关系的外部认定。

剩余金额为：

`max(0, gross - excluded - paid)`

无效金额输入及缺失扩损认定不返回零，
而是不能形成确定金额。

其他赔偿范围、可预见性、双方过错及合理性等
判断在形成 `gross` 时外部处理；本模型不推定
其数额或者比例。

对于未列举的损失或实际费用，`otherRecognized804`
记录该项目属于第804条范围的外部认定。标为减损费用
的项目具有该认定，且已认定发包人原因导致中途停缓建、
费用由此产生时，可依第804条处理。第591条路径仍须
分别成立适用的违约条件、费用合理性及因果关系。
个案中的赔偿范围、费用合理性及第591条是否排除扩损，
由裁判者认定。

### 三、全部定理映射

下表定理名均位于
`CnLaw.Semantics.ConstructionDelay` 命名空间。

| 定理 | 核验内容 |
|---|---|
| `art798_rule` | 通知、检查迟延、顺延及损失赔偿的正向组合 |
| `art803_rule` | 五类供给义务违约后的顺延及赔偿组合 |
| `art804_rule` | 中途停缓建、发包人原因、减损义务及赔偿 |
| `hidden_notice_duty` | 隐蔽工程通知义务 |
| `no_notice_blocks_798` | 已认定未通知时不建立本模型798条路径 |
| `unknown_notice_not_established` | 通知缺证不视为已通知 |
| `timely_inspection_blocks_798` | 及时检查反例 |
| `compliant_supply_blocks_803` | 时间及要求均合约的反例 |
| `no_supply_obligation_blocks_803` | 无约定供给义务的反例 |
| `unknown_supply_not_established` | 供给种类缺失 |
| `not_midway_blocks_804` | 非中途停缓建不满足804条路径 |
| `no_owner_cause_blocks_804` | 非发包人原因反例 |
| `unknown_owner_cause_not_established` | 发包人原因缺证 |
| `no_causal_loss798` | 798条无损失因果关系 |
| `no_causal_loss803` | 803条无损失因果关系 |
| `no_causal_loss804` | 804条无损失因果关系 |
| `unknown_loss_cause804` | 804条损失因果关系缺证 |
| `unrecognized_other_not_804` | 不自动扩张其他损失类别 |
| `timely_without_signature` | 及时申请且符合约定事由的替代确认路径 |
| `late_bar_exception` | 逾期后同意或者合理抗辩 |
| `late_bar_blocks` | 有逾期失权约定且无例外 |
| `application_deadline_boundary` | 期限前一日、当日、后一日 |
| `missing_application_date` | 申请日期缺失 |
| `nonpositive_extension798` | 798条零或负工期不产生正顺延 |
| `nonpositive_extension803` | 803条零或负工期不产生正顺延 |
| `unknown_delay798` | 798条因果工期缺失 |
| `unknown_delay803` | 803条因果工期缺失 |
| `no_direct_804_extension` | 804条不独立产生顺延请求 |
| `extension_independent_of_loss798` | 有顺延而无该笔损失因果关系 |
| `loss_independent_of_extension803` | 有损失路径但无正工期顺延 |
| `owner_duty_independent_of_performance` | 已履行减损不消灭义务的存在 |
| `owner_failure_established` | 已认定未履行发包人减损义务 |
| `contractor_duty798` | 798条相关守约方减损义务 |
| `contractor_duty803` | 803条相关守约方减损义务 |
| `contractor_duty804_with_breach` | 804条并有违约认定时适用591条 |
| `mitigation_expense_recoverable798` | 合理且具有因果关系的减损费用 |
| `mitigation_expense_scope804` | 减损费用须有肯定的外部范围认定才纳入第804条 |
| `unproved_reasonable_fee` | 减损费用合理性缺证 |
| `mitigation_excludes_expansion` | 仅排除因未适当减损造成的扩损 |
| `no_expansion_no_deduction` | 无扩损时扣减额为零 |
| `unknown_expansion_invalid` | 扩损认定缺失 |
| `negative_gross_invalid` | 负损失金额异常 |
| `excessive_exclusion_invalid` | 扣减超过损失金额异常 |
| `net_bounds` | 剩余赔偿非负且不超过扣减后金额 |
| `paid_boundary` | 已赔金额达到或超过可赔金额 |
| `one_cent_remaining` | 尚差一分时精确保留一分 |
| `missing_money_not_settled` | 金额缺失不能形成确定赔偿 |
| `settlement_unique` | 同一损失确定金额的唯一性 |
| `overlap_not_additive` | 竞合请求权不使同笔损失翻倍 |
| `duplicate_ids_invalid` | 相同损失标识不得重复登记 |
| `duplicate_ledger_blocked` | 重复损失不能形成有效合计 |
| `distinct_losses_add` | 两笔独立损失允许相加 |
| `representative_witness` | 三条代表定理共同适用域的具体见证 |
| `notice_single_change_witness` | 仅改变通知事实的反例 |
| `supply_single_change_witness` | 仅改变供给时间事实的反例 |
| `owner_single_change_witness` | 仅改变发包人原因事实的反例 |
| `recognized_actual_expense804_witness` | 第591条路径未成立时，经认定的实际费用100分扣除已赔30分，依第804条剩余70分 |
| `monetary_boundary_witness` | 一分、等值、超一分及异常金额 |

### 四、竞合与不重复赔偿

同一实际经济损失由一个规范化 `Loss.id` 表示。
第798、803、804条的直接赔偿依据可以竞合。
同一笔经认定的减损费用也可同时满足第804、591条。
每笔损失只形成一个 `Settlement` 金额，并扣减同笔已赔款。

`LedgerTotal` 要求损失标识无重复，并要求所有
纳入合计的项目均已形成确定金额。

不同损失标识允许独立金额累加。
标识归并、部分重叠金额拆分、已赔金额归属仍需
证据认定，不由字符串或者费用类别自动决定。

工期顺延同样不得机械相加；本模块分别验证
798与803条的顺延依据，不计算并发延误的合并工期。

### 五、解释边界及待复核事项

1. 第798条未通知时是否因发包人实际知悉、另行
   约定或者其他事实仍存在请求权，保留外部复核。
2. 建工解释（一）第10条的合理抗辩及事后同意
   不作数值化。签证约定与逾期失权约定同时存在时，
   本模型分别验证明确的正向支持路径，不以未通过
   两项核验直接推定实体权利消灭。
3. 第804条没有直接规定独立的工程日期顺延效果，
   其他法条、合同或者司法解释产生的顺延不受否定。
4. 发包人减损义务与承包人减损义务独立；
   发包人未减损不自动证明新增损失金额。
5. 第804条归责于发包人不自动等同于第591条
   所需的一切违约要件。
6. 第798、803、804条中的“等”不视为封闭列举，
   其他类别由外部法律认定；不自动扩张至任意支出。
7. 法释〔2026〕12号第17条排除相关停工、窝工
   损失的工程价款优先受偿权，第21条涉及付款日期
   变更后的期限起算，第23条限定时间适用范围。
   本模块不计算工程价款或优先受偿权。
8. 合同效力、共同原因、关键线路、工程鉴定、
   减损合理性、期间计算及证据证明标准均未自动裁判。

上述事项是模型范围和外部认定边界，
不据此直接登记已证实的立法缺陷。
