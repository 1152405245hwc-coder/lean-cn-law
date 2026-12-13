# 建设工程施工合同：固定价格与工程价款调整

## 任务与模型

- 任务：JG9。
- PR：[2004](https://github.com/lean-cn-law/lean-cn-law/pull/2004)。
- 分支：`feat/construction-settlement-rules`。
- 基线：`f9dcd6bc908a8b45fbc9f2315cadbc388396db5b`。
- 模块：[FixedPriceAdjustment.lean](../../../CnLaw/Semantics/CivilCommercial/Contracts/FixedPriceAdjustment.lean)。
- 命名空间：`CnLaw.Semantics.FixedPriceAdjustment`。

本模块核验法释〔2026〕12号第9条关于固定价格结算、
工程价款调整及两项例外的规则，并核验第23条时际适用。

不重新实现第10条已施工部分工程价款比例法，
不计算质量保证金、调价金额、工程价款优先受偿顺位，
不独立裁判造价鉴定申请。

## 一、法源及版本

| 法源 | 版别日期 | 施行日期 | 法源声明 |
| --- | --- | --- | --- |
| 法释〔2026〕12号第9条 | 2026-03-17 | 2026-06-30 | `art9Source` |
| 同解释第23条第1款 | 2026-03-17 | 2026-06-30 | `art23p1Source` |
| 同解释第23条第2款 | 2026-03-17 | 2026-06-30 | `art23p2Source` |
| 同解释第23条第3款 | 2026-03-17 | 2026-06-30 | `art23p3Source` |
| 民法典第533条第1款 | 2020-05-28 | 2021-01-01 | `art533p1Source` |
| 民法典第533条第2款 | 2020-05-28 | 2021-01-01 | `art533p2Source` |
| 民法典第543条 | 2020-05-28 | 2021-01-01 | `art543Source` |
| 法释〔2020〕25号第28条 | 2020-12-25 | 2021-01-01 | `interp1Art28Source` |

官方原文：

- [最高人民法院：建设工程施工合同司法解释（二）](https://www.court.gov.cn/zixun/xiangqing/504221.html)
- [中华人民共和国民法典](https://www.court.gov.cn/zixun/xiangqing/233181.html)
- [最高人民法院：建设工程施工合同司法解释（一）](https://www.court.gov.cn/zixun/xiangqing/282111.html)

解释二于2026年3月17日通过、2026年6月29日公布、
2026年6月30日施行。上述日期具有不同含义，不得混同。

民法典采用已登记标识 `cn_03_001`。

两份建设工程司法解释采用待登记标识：

- `.pending "construction_contract_interp2" ...`
- `.pending "construction_contract_interp1" ...`

依据：

- [基线语料清单](https://github.com/lean-cn-law/lean-cn-law/blob/f9dcd6bc908a8b45fbc9f2315cadbc388396db5b/corpus/manifest.json)
- [基线全国法律库索引](https://github.com/lean-cn-law/lean-cn-law/blob/f9dcd6bc908a8b45fbc9f2315cadbc388396db5b/reports/national_300_skeleton_index.json)

语料清单中的键不等于全国法律库正式登记编号。
公开索引网页检索未发现上述两个登记键。
本模块不宣称已经完成独立 Norm 定位及一致性核验。

## 二、法律解释及范围

### 1. 固定价格与重大价格变化

`art9Reading` 采用文义解释、体系解释及目的解释。

固定价格结算不被限缩为固定总价结算。
具体计价方式是否属于固定价格，由合同内容及外部法律评价确定。

人工费与主要建筑材料价格分别核验：

1. 是否在约定建设工期内发生变化；
2. 是否属于重大变化；
3. 是否为当事人提出调价请求的理由。

任意一类满足上述事实即可进入相应价格变化条件，
不要求人工费和主要建筑材料价格同时发生重大变化。

本模块不规定统一价格变化百分比，也不限制价格上涨或下降。

约定建设工期包括哪些期间、延期是否形成有效工期变更，
均由具体合同及相关法律评价确定。

### 2. 当事人另有约定

`otherAgreement` 表示存在依法可适用且覆盖具体调价
请求的另行约定。

并非只要出现补充协议、价格条款或者单方通知，
就自动满足此例外。

民法典第543条作为合同合意变更的配套依据，
不代替具体约定的效力及适用范围审查。

### 3. 情势变更

`hardshipModel` 分别输出：

- 情势变更实体条件；
- 请求司法变更所涉及的进一步条件。

实体条件包括：

- 合同成立后发生变化；
- 合同基础条件发生重大变化；
- 订立合同时无法预见；
- 不属于商业风险；
- 继续履行对当事人一方明显不公平。

进一步条件包括受不利影响的请求主体及合理期限内
协商不成的事实。

人工费或主要建筑材料价格重大变化，
不能自动推出民法典第533条的实体条件成立。

另可参照
[合同编通则司法解释第32条](https://www.court.gov.cn/zixun/xiangqing/419382.html)
对商业风险、异常价格变化、合同变更或者解除进行法律评价。

本模块不另行实现该条完整裁判规则，
亦不认为固定价格约定可以当然排除民法典第533条。

### 4. 造价鉴定与工程价款调整

解释一第28条涉及固定价结算情况下的造价鉴定请求。

解释二第9条涉及以特定价格变化为理由提出的调价请求。

两者的请求对象和法律效果不同。
本模块不把不支持调价等同于不准予任何造价鉴定，
也不从排除调价拒绝规则推导法院必须准予鉴定。

## 三、法定枚举及共享动作

### 价格变化对象

| 原文词项 | 类型化表示 |
| --- | --- |
| 人工费 | `PriceKind.labor` |
| 主要建筑材料价格 | `PriceKind.mainMaterials` |

`priceKindList`、`priceKindMapping` 绑定明列对象。

`priceKindEvidence` 实际使用该名单，
并分别连接 `CaseFacts.labor` 与
`CaseFacts.mainMaterials` 的独立证据。

`priceEvidence` 采用三值析取。

`PriceKind` 是非动作类型。

### 例外依据

| 原文词项 | 类型化表示 |
| --- | --- |
| 当事人另有约定 | `ExceptionKind.agreement` |
| 符合民法典第五百三十三条关于情势变更规定 | `ExceptionKind.hardship` |

`exceptionList` 和 `exceptionMapping` 绑定两项例外。

`exceptionEvidence` 分别连接适用约定的外部证据与
`hardshipModel.expected` 的实际情势变更判断。

`ExceptionKind` 表示例外依据类别，
不表示独立法律行为类别。

### 请求动作

| 原文词项 | 专题表示 | 共享动作 |
| --- | --- | --- |
| 请求调整工程价款 | `ClaimAction.requestPriceAdjustment` | `request`, `change` |

`claimActionMapping` 绑定原文词项。

`claimActionAdapter` 适配共享动作词汇，
`claimEvidence` 实际使用动作名单及适配结果。

共享动作仅表示请求和变更的抽象语义成分，
不表示法院已经准予变更。

民法典第533条涉及的变更或解除最终裁判方式，
不在本模块建立独立裁判动作枚举。

## 四、证据表示及法律效果

| 证据值 | 含义 |
| --- | --- |
| `some true` | 已经查明成立 |
| `some false` | 已经查明不成立 |
| `none` | 尚未查明 |

实际请求使用 `Option (Sum ClaimAction Unit)`，
区分已查明的相应请求、已知其他请求和请求性质未知。

三值合取保留已知反面事实；
三值析取保留已知正面事实。
未知不自动转换为否定事实。

`baseTrigger` 核验：

- 当事人资格；
- 固定价格结算；
- 实际调价请求；
- 至少一类符合法定条件的价格变化。

`adjustmentModel.expected` 返回：

`TimeOutcome Bool × Option MeritsAssessment`

第一项为第23条适用判断。

| 时际结果 | 含义 |
| --- | --- |
| `determined true` | 进入解释二适用范围 |
| `determined false` | 不属于解释二适用范围 |
| `unknown unverifiedFact` | 时际适用事实不足 |
| `unknown invalidDate` | 日期不合法 |

未进入适用范围时，第二项为 `none`，
而不是实体请求被拒绝。

`MeritsAssessment` 保留：

- `trigger`：拒绝规则基础触发事实；
- `agreement`：另有约定例外；
- `hardship`：情势变更实体条件；
- `hardshipJudicialRoute`：司法请求进一步条件；
- `refusal`：主解释下的第9条拒绝规则；
- `strictRefusal`：较严格解释下的第9条拒绝规则。

| 拒绝规则结果 | 含义 |
| --- | --- |
| `some true` | 本条不予支持规则成立 |
| `some false` | 本条不予支持规则不成立 |
| `none` | 本条拒绝判断尚不能确定 |

`some false` 不等于法院支持工程价款调整。

模型不输出应调整金额、不输出调价请求当然成立，
也不输出解除合同的最终裁判结果。

## 五、场景、边界及定理导航

所有定理位于 `CnLaw.Semantics.FixedPriceAdjustment`。

| 场景 | 法源 | 定理 |
| --- | --- | --- |
| JG9-S1：两类明列价格对象 | 第9条 | `every_listed_price_kind` |
| JG9-S1：实际价格事实桥接 | 第9条 | `price_kind_bridge` |
| JG9-S1：时间、重大程度及请求理由 | 第9条 | `price_facts_true_iff` |
| JG9-S1：任意一类价格变化 | 第9条 | `either_price_kind_suffices` |
| JG9-S1：完整触发条件 | 第9条 | `base_trigger_iff` |
| 工期外变化 | 第9条 | `price_change_outside_period` |
| 非重大变化 | 第9条 | `price_change_not_major` |
| 不是实际请求理由 | 第9条 | `price_change_not_relied_on` |
| 请求动作及共享适配 | 第9条 | `claim_action_adapter`、`adjustment_claim_recognized` |
| 非相应请求或请求未知 | 第9条 | `other_claim_not_recognized`、`missing_claim_unknown` |
| JG9-S2：两项明列例外 | 第9条 | `every_listed_exception`、`exception_bridge` |
| JG9-S2：拒绝规则充要条件 | 第9条 | `refusal_iff` |
| JG9-S2：另有约定 | 第9条、民法典第543条 | `agreement_excludes_refusal` |
| 情势变更实体条件 | 民法典第533条 | `hardship_substantive_iff` |
| 司法请求进一步条件 | 民法典第533条 | `hardship_judicial_route_iff` |
| 商业风险反例 | 民法典第533条 | `commercial_risk_excludes_hardship` |
| 协商条件不成立 | 民法典第533条 | `no_negotiation_failure_no_judicial_route` |
| 情势变更排除拒绝规则 | 第9条、民法典第533条 | `hardship_excludes_refusal` |
| 另有约定缺证 | 第9条 | `unknown_agreement_preserved` |
| 情势变更缺证 | 第9条 | `unknown_hardship_preserved` |
| 基础触发条件不成立 | 第9条 | `absent_trigger_excludes_refusal` |
| 较严格解释 | 第9条、民法典第533条 | `strict_refusal_iff` |
| 实际解释分歧 | 同上 | `interpretation_disagreement` |
| 合法受理日期 | 第23条 | `art23_valid_acceptance` |
| 非法日期及缺失日期 | 第23条 | `art23_invalid_acceptance`、`art23_missing_acceptance` |
| 非新受理一审案件 | 第23条 | `art23_not_new_first_instance` |
| 不适用不产生实体判断 | 第23条 | `outside_scope_no_merits` |
| 时际未知不产生实体判断 | 第23条 | `unknown_scope_no_merits` |
| 进入时际适用范围 | 第23条 | `within_scope` |
| 实际LegalModel绑定 | 第9条 | `bound_model_is_actual_assessment` |

## 六、非空反例

源码提供合成事实见证：

| 场景 | 主解释下拒绝规则 |
| --- | --- |
| 仅人工费重大变化，其余条件满足 | 成立 |
| 仅主要建筑材料价格重大变化 | 成立 |
| 两类均重大变化 | 成立 |
| 两类均无重大变化 | 不成立 |
| 变化发生于约定工期外 | 不成立 |
| 工期归属未知 | 未知 |
| 重大程度未知 | 未知 |
| 并非实际调价理由 | 不成立 |
| 非固定价格 | 不成立 |
| 固定价格约定未知 | 未知 |
| 存在适用的另行约定 | 不成立 |
| 另有约定未知且情势变更不成立 | 未知 |
| 情势变更实体条件成立 | 不成立 |
| 变化可以预见，其余条件满足 | 成立 |
| 不存在明显不公平，其余条件满足 | 成立 |
| 商业风险评价未知，其余条件满足 | 未知 |
| 一项例外成立、另一项未知 | 不成立 |
| 两项例外均未知 | 未知 |

时际边界：

| 一审受理事实 | 第23条结果 | 第9条判断 |
| --- | --- | --- |
| 2026-06-29 | 不适用 | 无 |
| 2026-06-30 | 适用 | 进入判断 |
| 2026-07-01 | 适用 | 进入判断 |
| 日期缺失 | 未知 | 无 |
| 2026-06-31 | 非法日期 | 无 |
| 2026-02-29 | 非法日期 | 无 |
| 案件性质未知 | 未知 | 无 |
| 非新受理一审 | 不适用 | 无 |

上述均为合成事实场景，而非真实法院裁判。

## 七、解释分歧与中性复核问题

主解释认为，第9条情势变更例外与第533条请求司法变更
所涉及的进一步条件应分别记录。

较严格解释认为，第9条援引第533条时应将相关司法请求
条件一并纳入例外核验。

源码保留两种解释的实际输出，
并通过 `interpretation_disagreement` 和非空示例
展示不同解释可能产生不同的拒绝规则判断。

共同事实：

- 固定价格及基础触发条件成立；
- 没有适用的另行约定；
- 情势变更实体条件成立；
- 合理期限内协商不成的条件已查明不成立。

主解释下排除第9条拒绝规则；
较严格解释下第9条拒绝规则成立。

这不是对调价请求应当胜诉或败诉的最终判断。

中性复核问题：

1. 第9条援引第533条是否包括司法请求的全部进一步条件？
2. 合同约定建设工期发生有效顺延时，应依据何种证据识别调整后的工期？
3. 主要建筑材料及重大变化如何结合项目性质、风险分配认定？
4. 存在部分调价约定时，如何识别约定覆盖的具体请求范围？
5. 同一诉讼请求包含价格变化之外的其他依据时，
   如何区分本条拒绝效果及其他请求权基础？

这些问题属于待法学复核事项。
不在本模块认定为立法缺陷，
不自行生成缺陷编号或修改全局缺陷账本。

## 八、官方案例核对

核对最高人民法院2026年6月29日发布的
[建设工程施工合同纠纷典型案例](https://www.court.gov.cn/zixun/xiangqing/504211.html)。

该批六个配套典型案例中，未发现直接对应第9条固定价格
调整及两项例外的案例。

其中案例三涉及固定总价合同已完工部分工程价款
比例法，属于第10条相关场景，不迁移至JG9。

上述结论仅限已核对的官方配套案例及本次公开检索，
不代表所有法院公开裁判均不存在相关案件。
