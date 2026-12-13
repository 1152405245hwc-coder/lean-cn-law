# 建设工程价款优先受偿权：折价协议行权

## 任务与模型

- 看板：[340259904](https://github.com/orgs/lean-cn-law/projects/1/views/1?pane=issue&itemId=340259904)
- 分支：`feat/construction-priority-interpretation`
- 基线：`1e9ac5401196910fbbfefbfcd7d756d805a5a406`
- 模块：[PriorityDiscount.lean](../../../CnLaw/Semantics/CivilCommercial/Contracts/PriorityDiscount.lean)
- 命名空间：`CnLaw.Semantics.PriorityDiscount`

本项核验承包人依据其与发包人订立的折价协议，
主张已经行使建设工程价款优先受偿权时，
法释〔2026〕12号第18条规定的支持条件。

不重复第17条的工程与价款数额确认，
不重新计算优先权顺位、清偿分配或一般行权期限，
不判断其他行权方式当然成立或不成立。

## 一、法源与版本

| 法源 | 版别日期 | 施行日期 | 法源声明 |
|---|---|---|---|
| 法释〔2026〕12号第18条 | 2026-03-17 | 2026-06-30 | `art18Source` |
| 同解释第23条第1款 | 2026-03-17 | 2026-06-30 | `art23p1Source` |
| 同解释第23条第2款 | 2026-03-17 | 2026-06-30 | `art23p2Source` |
| 同解释第23条第3款 | 2026-03-17 | 2026-06-30 | `art23p3Source` |
| 民法典第807条 | 2020-05-28 | 2021-01-01 | `art807Source` |
| 法释〔2020〕25号第35条 | 2020-12-25 | 2021-01-01 | `interp1Art35Source` |
| 同解释第38条 | 2020-12-25 | 2021-01-01 | `interp1Art38Source` |
| 同解释第39条 | 2020-12-25 | 2021-01-01 | `interp1Art39Source` |

官方来源：

- [最高人民法院：施工合同司法解释（二）](https://www.court.gov.cn/zixun/xiangqing/504221.html)
- [中华人民共和国民法典](https://ipc.court.gov.cn/zh-cn/news/view-371.html)
- [最高人民法院：施工合同司法解释（一）](https://www.court.gov.cn/zixun/xiangqing/282111.html)

解释二于2026年3月17日通过，2026年6月29日公布，
2026年6月30日施行。版别采用仓库语料登记的通过日期，
不得将版别、公布日期和施行日期混用。

民法典采用已登记标识 `cn_03_001`。
两份司法解释分别使用待登记来源：

- `construction_contract_interp2`
- `construction_contract_interp1`

上述语料键不等于全国法律库正式登记编号，
亦不表示已经取得独立 Norm 定位或一致性核验结果。

## 二、场景、法源、边界及定理

| 场景 | 法源 | 模型及适用边界 | 定理导航 |
|---|---|---|---|
| S1：四项条件均成立 | 第18条 | `assess`、`conditionsEvidence`；主体、协议及适用范围均成立 | `art18_all_conditions_support` |
| S1：质量条件缺失或不成立 | 第18条第（一）项；解释一第38、39条 | `conditionEvidence`；不额外要求竣工 | `every_condition_required` |
| S1：工程不能折价 | 第18条第（二）项；民法典807条 | 独立核验可折价事实，不使用折价或拍卖合并事实 | `every_condition_required` |
| S1：未催告、已支付或者期限未过 | 第18条第（三）项 | `overdueAfterDemandEvidence` | `no_contractor_demand_fails_condition`、`payment_within_deadline_fails_condition` |
| S1：折价金额与实际价值不基本相当 | 第18条第（四）项 | `valueEvidence`；不设数值容差 | `missing_or_refuted_condition_cannot_support` |
| S2：催告及履行截止点 | 第18条第（三）项 | `demandTiming`；截止点本身仍可履行 | `demand_timing_true_iff`、`demand_deadline_itself_not_elapsed` |
| S2：折价时价值与其他时点价值 | 第18条第（四）项 | `valueEvidence`；采用价值基准时点而非报告制作日期 | `value_at_discount_uses_external_finding`、`value_at_other_time_unknown` |
| S2：证据未知或时间不一致 | 第18条 | 缺证返回未知；已查明不成立与未知分离 | `missing_demand_deadline_unknown`、`demand_inconsistent_chronology_unknown`、`missing_valuation_time_unknown` |
| S2：新旧解释适用边界 | 第23条 | `temporalScope`；以新受理一审日期为准，包含2026-06-30 | `art23_valid_acceptance`、`art23_invalid_acceptance`、`art23_not_new_first_instance` |
| 其他行权方式 | 民法典807条 | 拍卖请求退出本专题，不否定优先权 | `auction_outside_discount_assessment` |

以上定理均位于 `CnLaw.Semantics.PriorityDiscount` 命名空间。

## 三、法源、解释与实际模型关联

`discountModel.expected` 直接使用 `assess`。
`bound_model_is_actual_assessment` 锁定该关联。

`art18Reading` 记录文义解释、体系解释、配套法源、
建模假设及外部事实认定边界。

`temporalModel.expected` 直接使用 `temporalScope`。
其实际结果进入 `scopeEvidence`，并控制最终判断。

本模块的实质判断、表示类型及中间函数均纳入
`legal_model` 关联。

仅通用三值证据合取及其逻辑规格证明标记为
`legal_auxiliary`，不将实体条件或法律效果标记为辅助。

### 法定非动作枚举

`DiscountCondition` 标记为 `legal_non_action`。

| 原文条件 | 类型化表示 |
|---|---|
| 工程质量合格 | `qualifiedQuality` |
| 建设工程可以折价 | `discountableProject` |
| 逾期、催告及合理期限届满未付 | `overdueAfterDemand` |
| 折价时实际价值基本相当 | `substantialValueEquivalence` |

`conditionMapping` 逐项使用第18条原文词组，
并证明映射非空、词组及类型化值不重复、
映射值恰好覆盖 `conditionList.expected`。

`conditionsEvidence` 实际遍历该条件名单，
通过 `conditionEvidence` 核验个案事实。

### 法定动作枚举

`ExerciseRoute` 标记为 `legal_action`。

| 第807条明示路径 | 专题表示 | 共享动作成分 |
|---|---|---|
| 与发包人协议将该工程折价 | `agreementDiscount` | `conclude` |
| 请求人民法院将该工程依法拍卖 | `courtAuctionRequest` | `request` |

`routeMapping` 绑定真实原文。
`routeActionAdapter` 是本专题唯一共享动作适配器，
与映射使用同一版本法源。

共享动作仅表示抽象行为成分，
不替代协议折价或请求拍卖的具体法律判断。

催告属于前置行为，不作为第三种变价行权方式。

该枚举只列第807条明确表述的两种路径，
不宣称其他依法可能成立的行权方式被排除。

## 四、证据与法律效果

模型返回：

`(适用范围, 第18条支持条件)`

| 返回值 | 含义 |
|---|---|
| `(some true, some true)` | 第18条所规定的支持条件成立 |
| `(some true, some false)` | 至少一项相关条件已查明不成立 |
| `(some true, none)` | 证据不足 |
| `(some false, none)` | 不属于本专题适用范围 |
| `(none, none)` | 适用范围未查明 |

已知反面事实不会因为另一条件缺证而消失。

未知证据不等于反面事实。
本模型不判断证明责任分配，
不直接将未知转换为人民法院不予支持的裁判结果。

第18条条件不成立不当然否定全部优先受偿权，
也不当然否定其他行权方式。

## 五、时间及价值认定边界

受理日期使用共享公历 `Ymd` 类型及合法性核验。
非法日期或者缺失日期不推定为适用现行解释。

催告、合理期限最后可履行时点和折价时点采用
同一精度的有序整数坐标。

合理期限最后可履行时点由外部事实认定和适用规则确定。
本模型不设定统一合理期限，不自行增加固定天数。

只有折价时点严格晚于最后可履行时点，
该时间条件才成立。
同日先后或截止时刻有争议时，
应提供足以区分事件的时间精度，否则保留未知。

时间顺序不一致或必要时间缺失时，
不能据此推定已经完成催告程序。

折价金额与实际价值是否基本相当属于外部认定。
不采用固定差额、百分比或者估值算法。

价值证据的时点指工程价值的基准时点，
不是鉴定报告签发日期。
之后出具但评价折价时价值的鉴定并未被排除。

其他时点的价值证据不能直接替代折价时价值。
若通过合法认定已经将其他证据转换为折价时价值，
应以折价时作为价值基准时点重新输入。

## 六、非空反例

源码中的匿名 `example` 为合成事实场景：

- 四项条件均成立的正例。
- 质量、工程可折价、逾期未付、催告、
  届满未付及价值基本相当分别缺证或者不成立。
- 承包人主体和折价协议事实分别缺证或者不成立。
- 折价发生在催告之前、催告时、履行截止点及其之后。
- 价值基准在折价时、折价前、折价后以及时点未知。
- 催告期限时间缺失及时间顺序不一致。
- 2026-06-29、2026-06-30、2026-07-01受理对照。
- 非新受理一审、受理性质未知、日期非法和日期缺失。
- 拍卖请求退出本专题。
- 已查明质量不合格与价值证据未知并存。

合成时间坐标10、20、21等不代表法定天数。
这些反例证明模型区分能力，不是对法律缺陷的定性。

## 七、跨条与既有模型关系

民法典807条提供协议折价和请求拍卖的法律基础。
解释一第35、38、39条提供主体及质量条件背景。

本模型未增加必须竣工的条件。

既有 `ConstructionPricePriority` 负责其他优先权问题，
其折价或拍卖合并适宜性、行权期限近似以及顺位分配
均不直接作为第18条判断的替代接口。

解释一第41条一般行权期限及第42条放弃限制规则
仍需在相应专题独立核验。

解释二第23条第3款规定的新旧解释衔接，
不意味着旧解释全部废止，
本模块不作超出第18条的全面冲突判断。

## 八、案例及复核状态

已检索[最高法2026年6月29日配套典型案例](https://www.court.gov.cn/zixun/xiangqing/504211.html)。

未找到直接针对第18条四项折价协议行权条件的案例。
折价补偿款案例不能直接替代折价协议优先权行权案例。

合理期限及基本相当的个案认定属于开放法律概念。
本模块不将该开放性直接定性为立法缺陷。

作者侧已核对官方条文、固定基线公开接口及双语语义。
当前交付环境没有完整仓库和Lean工具链。

独立Python语义对照已运行729组三值组合与36项场景检查。
这不是Lean编译、内核证明或者架构门禁通过的证据。

目标模块构建、公开定理公理审计、
结构门禁、独立Norm一致性核验及非作者复审均待执行。

本项尚未取得法学采纳或独立审查收敛结论。
