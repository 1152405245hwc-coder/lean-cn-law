# 无效建设工程施工合同的折价补偿参照范围

## 一、任务与范围

- 任务：JG11。
- PR：[2004](https://github.com/lean-cn-law/lean-cn-law/pull/2004)。
- 分支：`feat/construction-settlement-rules`。
- 基线：`f9dcd6bc908a8b45fbc9f2315cadbc388396db5b`。
- 模块：[CompensationReference.lean](../../../CnLaw/Semantics/CivilCommercial/Contracts/CompensationReference.lean)。
- 命名空间：`CnLaw.Semantics.CompensationReference`。

本模块核验法释〔2026〕12号第11条对民法典
第793条第1款所规定的折价补偿参照范围的解释。

JG11-S1 分别核验五项明列内容。

JG11-S2 核验其他相关约定、开放列举、
合同无效与参照补偿之间的关系。

本模块不重复第10条固定总价比例法、
第12条折价补偿协议、第14条质量保证金规则，
也不计算保证金管理办法规定的预留比例。

## 二、法源及版本

| 法源 | 版别日期 | 施行日期 | 源码声明 |
|---|---|---|---|
| 法释〔2026〕12号第11条 | 2026-03-17 | 2026-06-30 | `art11Source` |
| 同解释第23条第1款 | 2026-03-17 | 2026-06-30 | `art23p1Source` |
| 同解释第23条第2款 | 2026-03-17 | 2026-06-30 | `art23p2Source` |
| 同解释第23条第3款 | 2026-03-17 | 2026-06-30 | `art23p3Source` |
| 民法典第793条第1款 | 2020-05-28 | 2021-01-01 | `art793p1Source` |
| 民法典第155条 | 2020-05-28 | 2021-01-01 | `art155Source` |
| 法释〔2020〕25号第24条第1款 | 2020-12-25 | 2021-01-01 | `interp1Art24p1Source` |
| 同解释第24条第2款 | 2020-12-25 | 2021-01-01 | `interp1Art24p2Source` |

官方来源：

- [最高人民法院：建工解释二正式文本](https://www.court.gov.cn/zixun/xiangqing/504221.html)。
- [最高人民法院：建工解释一正式文本](https://www.court.gov.cn/zixun/xiangqing/282111.html)。
- [国家统计局：中华人民共和国民法典全文](https://www.stats.gov.cn/gk/tjfg/xgfxfg/202503/t20250312_1958939.html)。

解释二于2026年3月17日通过，2026年6月29日公布，
2026年6月30日施行。

版别日期依据固定基线语料清单记录，
不得以公布日期或者施行日期代替版别日期。

民法典使用正式登记键 `cn_03_001`。

司法解释分别使用待登记键：

- `construction_contract_interp2`
- `construction_contract_interp1`

已只读核对固定基线 `corpus/manifest.json`，
并检索 `reports/national_300_skeleton_index.json`。

未发现上述两个司法解释语料键的正式登记记录。
语料收录不等于全国法律库登记，也不表示已经
取得独立 Norm 定位和抽取一致性核验结果。

## 三、解释口径

民法典第793条第1款规定，无效建设工程施工合同
且建设工程经验收合格时，可以参照合同关于
工程价款的约定折价补偿承包人。

解释二第11条明确该参照范围，包括工程价款金额、
计价方式、支付时间、调整方法和结算方法等相关内容。

本模型采用文义解释及体系解释：

1. 五种内容均属于明列参照对象。
2. 五项不是必须同时具备的累积条件。
3. “等相关内容”保留其他相关约定的开放范围。
4. 可以参照不等于具体条款必须全部照搬。
5. 参照约定不等于恢复无效合同的法律效力。
6. 本条特别路径不成立不等于实体请求败诉。

合同效力、工程验收及具体约定的认定均由外部事实提供。
模型不自行决定证明责任及举证不能的诉讼后果。

## 四、明列枚举及真实模型绑定

### 4.1 参照对象

| 原文词项 | ReferenceKind | 个案证据字段 |
|---|---|---|
| 工程价款金额 | `priceAmount` | `priceAmount` |
| 计价方式 | `pricingMethod` | `pricingMethod` |
| 支付时间 | `paymentTime` | `paymentTime` |
| 调整方法 | `adjustmentMethod` | `adjustmentMethod` |
| 结算方法 | `settlementMethod` | `settlementMethod` |

`ReferenceKind` 标记为 `legal_model`、
`legal_non_action`。

`referenceKindModel` 保存法条明列集合。

`referenceKindMapping` 逐项对应原文词项，
证明词项互异、类型化值互异及完整覆盖。

`namedEvidence` 将五种类别连接至实际案件证据。

`referencePlan` 直接使用明列模型的 expected 值，
逐项生成参照候选及对应证据。

五种内容不是五类独立授权行为。

其他相关内容使用 `OtherTermEvidence` 开放输入，
不伪造第六个法定明列词项。

### 4.2 专题动作

| 原文动作 | 专题动作 | 共享动作抽象 |
|---|---|---|
| 参照合同关于工程价款的约定 | `referPriceTerms` | `assess` |

`ReferenceAction` 标记为 `legal_model`、
`legal_action`。

`referenceActionMapping` 对应实际法源词项。

`actionAdapter` 提供唯一的共享动作适配。

共享 ActionVocabulary 尚无专门的 refer 构造器，
故将该动作抽象为对补偿依据进行评估。

该抽象不表示已经判给折价补偿款。

实际 `referencePlan.actions` 使用专题动作模型
和共享动作适配器，不仅保存孤立的映射元数据。

### 4.3 实际 LegalModel

| 模型声明 | 实际含义 |
|---|---|
| `referenceKindModel` | 五类明列参照对象 |
| `referenceActionModel` | 第11条参照行为 |
| `actionAdapter` | 共享动作适配 |
| `temporalModel` | 第23条适用范围 |
| `compensationReferenceModel` | 综合参照审查 |

`compensationReferenceModel.expected` 直接绑定
实际 `assess` 函数。

`assess` 调用时际模型及 `compensationBasis`，
在参照基础获肯定认定时调用 `referencePlan`。

`CaseFacts`、`OtherTermEvidence`、
`ReferencePlan`、`ReferenceAssessment`、
`namedEvidence`、`otherEvidence` 等属于实质模型，
不标记为法律辅助定义。

仅通用三值证据合取和合成测试输入采用
`legal_auxiliary` 分类。

没有通过多个同型绑定重复登记同一综合判断。

## 五、证据表示与法律效果

`Option Bool` 的含义：

| 值 | 含义 |
|---|---|
| `some true` | 已经获得肯定认定 |
| `some false` | 已经获得否定认定 |
| `none` | 证据不足、争议未解决或尚未认定 |

必要事实已被明确否定时，不产生本条参照计划。
否则，必要事实缺证时保留未知。

五种参照内容的证据分别保留，
不将其中某一项缺失作为整个参照基础不成立的理由。

对于其他相关约定：

- 已证明存在且具有相关性：列为有证据支持的候选。
- 已证明不存在或不具有相关性：否定该候选。
- 存在或者相关性尚不明确：保留未知。

其他约定的标识仅用于保留对应关系，
不依据标识名称自动判断法律性质。

空列表仅表示未提交其他候选约定，
不证明不存在其他相关约定。

模型返回：

`TimeOutcome Bool × Option ReferenceAssessment`

| 适用状态 | 审查结果 | 含义 |
|---|---|---|
| `determined true` | `basis = some true, plan = some ...` | 进入候选参照审查 |
| `determined true` | `basis = some false, plan = none` | 第793条第1款基础未满足 |
| `determined true` | `basis = none, plan = none` | 基础事实尚未查明 |
| `determined false` | `none` | 不适用解释二 |
| `unknown reason` | `none` | 时际适用尚不能确定 |

`ReferencePlan` 不是最终裁判结论，
不包含合同有效、具体金额或全部诉请支持的输出。

## 六、场景与定理导航

| 场景 | 核验边界 | 定理 |
|---|---|---|
| JG11-S1 | 无效且验收合格 | `art793_basis_iff` |
| JG11-S1 | 五类参照内容分别核验 | `art11_named_items` |
| JG11-S1 | 否定合同无效事实 | `art793_refuted_invalidity` |
| JG11-S1 | 否定验收合格事实 | `art793_refuted_acceptance` |
| JG11-S1 | 合同效力状态缺证 | `art793_unknown_invalidity` |
| JG11-S1 | 验收状态缺证 | `art793_unknown_acceptance` |
| JG11-S2 | 五项并非累积条件 | `art11_eligible_any_terms` |
| JG11-S2 | 参照不证明合同有效 | `art11_plan_requires_invalidity` |
| JG11-S2 | 开放范围 | `art11_open_other_terms` |
| JG11-S2 | 其他约定获得确认 | `other_term_confirmed` |
| JG11-S2 | 已确认其他约定无关 | `other_term_not_related` |
| JG11-S2 | 已确认约定不存在 | `other_term_not_agreed` |
| JG11-S2 | 其他约定相关性未知 | `other_term_unknown_relevance` |
| JG11-S2 | 其他约定存在未知 | `other_term_unknown_agreement` |
| 两场景 | 实际动作适配 | `art11_action_bridge` |
| 两场景 | 参照基础未获确认 | `art11_unconfirmed_basis_no_plan` |
| 第23条 | 有效受理日期比较 | `art23_valid_acceptance` |
| 第23条 | 受理日期缺失 | `art23_missing_acceptance` |
| 第23条 | 受理日期非法 | `art23_invalid_acceptance` |
| 第23条 | 非新受理一审案件 | `art23_not_new_first_instance` |
| 第23条 | 范围之外无实体结论 | `outside_scope_no_assessment` |
| 第23条 | 范围未知无实体结论 | `unknown_scope_no_assessment` |

## 七、非空反例

### JG11-S1

固定合同无效、工程经验收合格以及时际适用条件。

每次仅改变一项明列约定的证据状态。

| 唯一获确认的明列约定 | 预期 |
|---|---|
| 工程价款金额 | 金额候选获确认 |
| 计价方式 | 计价候选获确认 |
| 支付时间 | 支付时间候选获确认 |
| 调整方法 | 调整方法候选获确认 |
| 结算方法 | 结算方法候选获确认 |

其他四项被否定不阻断参照审查。

另设混合证据场景，分别保留肯定、否定及未知，
防止未知被转换为不存在。

### JG11-S2

固定五项明列内容均不存在。

其他相关约定已获得肯定认定时，
仍产生包含该候选的参照计划。

| 其他候选约定的变化 | 预期 |
|---|---|
| 存在且相关 | 候选获得证据支持 |
| 存在但无关 | 否定候选 |
| 存在但相关性未知 | 保留未知 |
| 相关但存在状态未知 | 保留未知 |
| 已确认不存在 | 否定候选 |
| 未提交其他候选 | 保留空候选列表 |

最后一种情形不产生默认补偿数额。

### 实体基础与适用范围

| 对照变化 | 预期 |
|---|---|
| 合同无效事实被否定 | 本条参照基础未满足 |
| 验收合格事实被否定 | 本条参照基础未满足 |
| 合同效力缺证 | 未知 |
| 验收合格缺证 | 未知 |
| 新受理一审：2026-06-29 | 不适用解释二 |
| 新受理一审：2026-06-30 | 适用解释二 |
| 受理日期缺失 | `unverifiedFact` |
| 受理日期2026-06-31 | `invalidDate` |
| 受理日期2026-02-29 | `invalidDate` |
| 新受理一审性质未知 | 未知 |
| 明确不属于新受理一审 | 不适用 |

上述场景属于合成规格反例，不是实际裁判案例。

## 八、日期与跨条衔接

受理日期采用共享 `CnLaw.TimePeriod.Ymd`，
以 `Ymd.valid` 核验合法性后使用 `Ymd.toDay`
比较施行日期。

使用法院实际受理日期，而非合同订立日期、
工程验收日期、当事人起诉日期或者裁判日期。

第23条第3款仅解决不一致规则的衔接，
不表示此前司法解释全部废止。

民法典第155条规定无效法律行为自始没有法律约束力。
第793条第1款的参照机制属于折价补偿路径，
不是一般合同效力恢复规则。

民法典第793条第2款关于修复后验收、
修复费用及其他法律效果不在本模块判定范围内。
不能以本条基础未满足替代第2款判断。

解释一第24条规定数份无效施工合同中的参照对象
选择问题。

本模块不重复选择实际履行合同或者最后签订合同，
也不将不同合同的有利约定任意拼接。

应参照何份合同尚未确定时，具体约定的存在及内容
不得擅自获得肯定认定。

## 九、其他合理解释与中性复核问题

本模型采用候选内容审查口径，
不将参照解释为机械执行全部合同条款。

在该口径下仍保留以下待复核问题：

1. 支付时间约定与折价补偿义务的到期认定如何衔接？
2. 调整方法中具有独立违法性或者制裁性质的内容，
   是否以及在何种范围内可以参照？
3. 结算程序、逾期未答复等约定是否以及如何参照？
4. 多份无效合同中部分履行事实存在争议时，
   如何确定正确参照对象？
5. 其他相关约定的相关性应当采用何种判断标准？
6. 修复后验收合格的案件如何与第793条第2款衔接？

可区分两种具体应用口径：

- 对已证明存在且相关的价款约定原则上予以参照。
- 对相关约定进一步结合无效原因、条款性质及
  其他强制性规范逐项审查后决定参照方式。

本模块只证明两种口径之前的候选审查阶段，
不证明两种具体应用口径具有相同裁判结果，
也不预先排除其中任一合理解释。

这些问题属于解释、证据及个案裁量待复核范围。
本次不直接登记为已经证成的立法缺陷。

## 十、官方案例核对

已核对最高人民法院2026年6月29日发布的
[六个配套典型案例](https://www.court.gov.cn/zixun/xiangqing/504211.html)。

未发现直接针对第11条五类参照内容及开放列举
范围的配套典型案例。

案例一涉及资质借用与折价补偿责任，
不是第11条参照内容范围的直接案例。

案例三涉及固定总价合同解除后的比例法，
不能作为第11条无效合同参照范围的直接案例。

案例四涉及审计与司法鉴定，
案例五涉及质量保证金，
均不替代本条的直接裁判依据。

上述检索不等于证明全国法院不存在相关裁判。

本模块没有将合成场景冒充真实案例。
