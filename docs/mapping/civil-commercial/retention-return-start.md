# 建设工程质量保证金：预留基数与返还期限起算日

## 一、任务与范围

- 任务：JG14。
- PR：[2004](https://github.com/lean-cn-law/lean-cn-law/pull/2004)。
- 目标分支：`feat/construction-settlement-rules`。
- 固定基线：`f9dcd6bc908a8b45fbc9f2315cadbc388396db5b`。
- 模块：[RetentionReturnStart.lean](../../../CnLaw/Semantics/CivilCommercial/Contracts/RetentionReturnStart.lean)。
- 命名空间：`CnLaw.Semantics.RetentionReturnStart`。
- 架构参考：[PR #1997](https://github.com/lean-cn-law/lean-cn-law/pull/1997)。

本模块核验法释〔2026〕12号第14条两款关于工程质量保证金
预留基数和返还期限起算日的特别规定。

分别处理：

- JG14-S1：施工合同解除。
- JG14-S2：施工合同无效且工程未完工。

不重复 `ConstructionTerminationPrice` 的第10条比例法，
不重复 `ContractorPaymentRetention` 的保证金管理办法计算。

不计算预留比例、保证金上限、实际预留金额、返还期限长度、
期限届满日期或者最终返还金额。

## 二、法源、版本及登记状态

| 法源 | 版别日期 | 施行日期 | 源码声明 |
|---|---|---|---|
| 法释〔2026〕12号第14条第1款 | 2026-03-17 | 2026-06-30 | `art14p1Source` |
| 同解释第14条第2款 | 2026-03-17 | 2026-06-30 | `art14p2Source` |
| 同解释第23条第1款 | 2026-03-17 | 2026-06-30 | `art23p1Source` |
| 同解释第23条第2款 | 2026-03-17 | 2026-06-30 | `art23p2Source` |
| 同解释第23条第3款 | 2026-03-17 | 2026-06-30 | `art23p3Source` |
| 民法典第793条第1款 | 2020-05-28 | 2021-01-01 | `art793p1Source` |
| 民法典第806条第3款 | 2020-05-28 | 2021-01-01 | `art806p3Source` |
| 法释〔2020〕25号第17条第1款引导语 | 2020-12-25 | 2021-01-01 | `interp1Art17p1Source` |
| 同解释第17条第2款 | 2020-12-25 | 2021-01-01 | `interp1Art17p2Source` |

官方来源：

- [最高人民法院：建工解释二正式文本](https://www.court.gov.cn/zixun/xiangqing/504221.html)
- [最高人民法院：建工解释一正式文本](https://www.court.gov.cn/zixun/xiangqing/282111.html)
- [中华人民共和国民法典](https://www.court.gov.cn/zixun/xiangqing/233181.html)
- [工信部政府网站转载民法典全文](https://tjca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_20cf1a2e1b854924b5caa744c8045d1f.html)

解释二于2026年3月17日通过，2026年6月29日公布，
2026年6月30日起施行。

解释一于2020年12月25日通过，2020年12月29日公布，
2021年1月1日起施行。

采用通过日期作为语料版别日期，与公布日期、施行日期分别记录。

登记身份：

- 民法典：`.registered "cn_03_001"`。
- 解释一：`.pending "construction_contract_interp1"`。
- 解释二：`.pending "construction_contract_interp2"`。

已通过公开固定基线只读核对：

- [corpus/manifest.json](https://github.com/lean-cn-law/lean-cn-law/blob/f9dcd6bc908a8b45fbc9f2315cadbc388396db5b/corpus/manifest.json)
- [national_300_skeleton_index.json](https://github.com/lean-cn-law/lean-cn-law/blob/f9dcd6bc908a8b45fbc9f2315cadbc388396db5b/reports/national_300_skeleton_index.json)
- [民法典 NormVerify 版别](https://github.com/lean-cn-law/lean-cn-law/blob/f9dcd6bc908a8b45fbc9f2315cadbc388396db5b/CnLaw/Generated/CivilCommercial/NormVerify.lean)

两份司法解释均有语料键，但未在上述全国法律库索引中找到
正式登记。语料键不等于正式登记编号。

解释一第17条第1款仅引用引导语，未声明已形式化该款三个
返还条件，亦未将其替换为第14条的起算规则。

本模块不声称两份司法解释已经取得独立 Norm 定位，
不声称通过实际抽取一致性核验。

## 三、模型结构

### 3.1 法源、解释和实际判断

`art14Reading` 使用文义、体系和目的解释，
以第14条第1款为主法源，第2款及其他规范为配套法源。

`temporalReading` 解释第23条的适用边界。

| 声明 | 类型或作用 |
|---|---|
| `basisModel` | `LegalModel (List RetentionBasis)` |
| `basisMapping` | 两种法定基数的逐项 `EnumerationMapping` |
| `actionModel` | `LegalModel (List RetentionAction)` |
| `actionMapping` | 两种具体主张的逐项 `EnumerationMapping` |
| `actionAdapter` | 共享动作 `Action.request` 适配 |
| `temporalModel` | 第23条实际时际判断 |
| `retentionModel` | 第14条两款成组实际判断 |

`retentionModel.expected` 是可执行判断。

不为两个同型路径重复建立独立综合规范绑定。
`terminatedPath`、`invalidUnfinishedPath` 均实际参与该模型。

公开法律定理直接依赖 `retentionModel.expected` 或
`temporalModel.expected`，而非仅引用元数据。

### 3.2 枚举及动作映射

| 原文基数 | 模型值 |
|---|---|
| 应得工程价款 | `RetentionBasis.earnedPrice` |
| 应得折价补偿款 | `RetentionBasis.earnedCompensation` |

`RetentionBasis` 属于非动作法律表示类型。

| 主张对象 | 专题动作 | 共享动作 |
|---|---|---|
| 以应得工程价款为预留基数 | `claimPriceBasis` | `request` |
| 以应得折价补偿款为预留基数 | `claimCompensationBasis` | `request` |

`RetentionAction` 属于法律动作表示类型。

`actionEvidence` 将两种动作分别连接到案件中的具体主张字段，
并参与实际基数判断。

退场、解除和无效作为案件事件或法律状态核验。
本条不另行授予解除合同的权利。

未知状态由 `Option` 或共享 `TimeOutcome` 表示，
不虚构为原文明列枚举项。

### 3.3 证据输入及结果

`Option Bool` 的含义：

- `some true`：已经肯定认定。
- `some false`：已经否定认定。
- `none`：尚未查明。

实际模型返回：

`TimeOutcome Bool × Option (PathResult × PathResult)`。

第一项为第23条适用判断。

第二项为两款各自的结果，仅在时际适用确定时提供。

每款均保留：

- `basis`：对应基数主张的判断。
- `start`：对应返还期限起点的判断。

`basis = determined (some (kind, none))` 表示基数类别
获得本条支持，但应得金额尚未查明。

这不同于已查明金额为零，也不同于本款不产生支持结论。

`determined none` 不表示实体败诉。

`unknown` 不表示事实已经被否定。

## 四、JG14-S1：施工合同解除

### 4.1 可执行规则

已经认定施工合同解除，承包人提出相应基数主张时，
支持采用其应得工程价款作为预留基数。

应得工程价款由民法典及其他结算规则、合同约定、
工程质量和相应证据确定。

返还期限起点独立核验：

- 解除日早于退场日：采用退场日。
- 解除日与退场日相同：采用该日。
- 解除日晚于退场日：采用解除日。

日期比较在共享 `Ymd.valid` 验证通过后进行。

在公历日期粒度下，上述规则等价于取两个日期中较晚者。

### 4.2 合成对照

固定实际退场日为2026-07-05，已确定应得工程价款为
800,000元。

| 解除日 | 预留基数 | 返还期限起点 |
|---|---|---|
| 2026-07-04 | 800,000元 | 2026-07-05 |
| 2026-07-05 | 800,000元 | 2026-07-05 |
| 2026-07-06 | 800,000元 | 2026-07-06 |
| 未知 | 800,000元 | 缺证 |
| 2026-07-32 | 800,000元 | 无效日期 |

以上为合成事实，不是官方案例真实金额或具体日期。

基数已经确定不意味着起算日也已经确定。

### 4.3 定理导航

| 场景或边界 | 定理 |
|---|---|
| 第1款完整分支 | `art14p1_branch` |
| 基数与日期联合支持条件 | `art14p1_support` |
| 解除不晚于退场 | `art14p1_exit_after_or_on_termination` |
| 退场后解除 | `art14p1_termination_after_exit` |
| 同日解除与退场 | `art14p1_same_day` |
| 未提出基数主张 | `art14p1_no_basis_claim` |
| 主张证据未知 | `art14p1_unknown_basis_claim` |
| 解除日期缺失 | `art14p1_missing_termination_date` |
| 退场日期缺失 | `art14p1_missing_exit` |
| 解除日期无效 | `art14p1_invalid_termination_date` |
| 未解除 | `art14p1_not_terminated` |
| 是否解除未知 | `art14p1_unknown_termination` |
| 不重算应得价款 | `art14p1_exact_basis` |
| 不误用折价补偿金额 | `art14p1_compensation_irrelevant` |

## 五、JG14-S2：无效且工程未完工

### 5.1 可执行规则

合同无效与工程未完工均需获得相应认定。

承包人提出对应基数主张时，支持以其应得折价补偿款
作为预留基数。

应得折价补偿款并非当然等于合同总价、原工程价款、
已支付金额或者其他未经确认的价款。

返还期限从实际退场日起算。

不将合同无效认定日或者解除日代替退场日，
不移植第1款的较晚日期算法。

### 5.2 合成对照

固定退场日2026-07-05。

另设工程价款800,000元、应得折价补偿款600,000元，
并保留一个2026-07-06的解除日期输入，用于跨款隔离测试。

| 改变事项 | 第2款基数 | 起点 |
|---|---|---|
| 无效且未完工 | 600,000元 | 2026-07-05 |
| 折价补偿金额未知 | 类别确定、金额未知 | 2026-07-05 |
| 折价补偿金额为零 | 0元 | 2026-07-05 |
| 已经完工 | 本款不触发 | 本款不触发 |
| 是否未完工未知 | 缺证 | 缺证 |
| 退场日期为2026-02-29 | 600,000元 | 无效日期 |

金额为零的算例是输入保持测试，
并非认定任何具体案件必然存在零额保证金返还请求。

### 5.3 定理导航

| 场景或边界 | 定理 |
|---|---|
| 第2款完整分支 | `art14p2_branch` |
| 基数与起点联合判断 | `art14p2_support` |
| 已经完工 | `art14p2_completed` |
| 合同并非无效 | `art14p2_not_invalid` |
| 效力认定未知 | `art14p2_unknown_validity` |
| 完工状态未知 | `art14p2_unknown_completion` |
| 未提出基数主张 | `art14p2_no_basis_claim` |
| 主张证据未知 | `art14p2_unknown_basis_claim` |
| 退场日期缺失 | `art14p2_missing_exit` |
| 退场日期无效 | `art14p2_invalid_exit` |
| 解除日期无关 | `art14p2_termination_date_irrelevant` |
| 工程价款输入无关 | `art14p2_earned_price_irrelevant` |
| 不重算折价补偿金额 | `art14p2_exact_basis` |

## 六、第23条时际边界

| 受理情况 | 模型判断 |
|---|---|
| 新受理一审，2026-06-29 | 不属于本解释适用范围 |
| 新受理一审，2026-06-30 | 属于本解释适用范围 |
| 新受理一审，受理日未知 | `unverifiedFact` |
| 新受理一审，2026-06-31 | `invalidDate` |
| 一审新受理状态未知且日期达到施行日 | `unverifiedFact` |
| 已查明并非新受理一审 | 不属于本解释适用范围 |

工程退场日、合同解除日可以早于解释施行日。
这不自动排除施行后新受理的一审案件。

相关定理：

- `art23_valid_acceptance`
- `art23_invalid_acceptance`
- `art23_missing_acceptance`
- `art23_not_first_instance`
- `outside_temporal_scope`
- `unresolved_temporal_scope`
- `within_temporal_scope`

## 七、官方案例与证据边界

已核对最高人民法院于2026年6月29日发布的
[建设工程施工合同纠纷典型案例](https://www.court.gov.cn/zixun/xiangqing/504211.html)。

其中案例五：

某科技公司诉某市交通项目办公室建设工程施工合同纠纷案。

该案涉及工程中途停建、承包人已经退场、
已施工部分质量合格及保证金长期扣留。

案例支持以已完工部分对应价款作为预留基数，
并以退场作为返还期限起算依据。

因此，JG14-S1 有直接相关的官方案例佐证，
并非没有官方案例。

但该案例公开材料未提供足以逐日重建本模块全部输入的
解除日、退场日及精确一审受理日。

案件于2022年起诉，不能据此宣称该案实际适用了
2026年施行的司法解释。

案例公开的历史保证金比例不作为现行一般合法比例，
不移植到本模块，不进行比例计算。

本次检索未核实到直接覆盖以下全部事实的官方案例：

- 退场后解除并采用解除日起算的逐日对照。
- 解除与退场发生于同一公历日的边界。
- 无效且未完工，以应得折价补偿款为基数的完整事实对照。

对应边界使用明确标注的合成算例，
不编造案号、裁判日期或裁判结果。

## 八、其他合理解释及中性复核问题

### 8.1 基数主张与起算日是否共用主张条件

本模型采用分句解释。

主张条件约束基数支持判断；
起算日条款在相应合同状态成立时独立给出规范起点。

因此，即使未提出具体基数主张，仍可核验起算日期，
但这不表示法院可以超出当事人诉讼请求直接判令返还。

另一种可能的程序性理解是，仅在相关保证金争议已进入
法院审理范围时输出该起算判断。

两者涉及模型输出的用途和诉讼请求边界，
不能将本模型提供日期等同于法院主动作出给付判决。

中性复核问题：

是否需要在上层诉讼请求模型中另行表示保证金返还请求，
而不改变本模块的实体起算规则？

### 8.2 应得金额与工程质量

第14条两款未直接规定重新计算工程价款的算法。

本模型保留金额是否查明，不增加一项独立的
“全部工程竣工验收合格”硬性门槛。

工程质量、修复及验收情况仍可依据民法典第793条、
第806条及其他相关规则影响实际应得金额。

中性复核问题：

存在质量争议或多个施工界面时，如何由上层金额核验
传入与本保证金对应的应得价款？

### 8.3 退场事实的认定

本模型不把停工、解除通知、移交请求或者发包人接管
自动等同于承包人实际退场。

分期退场、部分施工界面移交或者退场后返场，
均可能需要结合证据确定对应的退场日期。

中性复核问题：

多阶段施工与部分退场时，应当按整体合同还是按
可独立识别的争议工程确定退场日期？

### 8.4 合同效力与解除状态的竞争

两款独立保存，不以一个分支覆盖另一个分支。

同一合同若同时被输入为已经解除和无效，
须核查是否属于备位主张、竞争性法律认定、
不同合同或者输入错误。

本模块不将两款候选结果合并，不认可双重保证金。

### 8.5 新旧规则及保修责任

解释一第17条涉及返还条件和期限安排。

解释二第14条及第23条处理特别情形及适用衔接。

本模块仅确定特别起算日，不替代全部返还条件，
不据此认定保证金已经到期，也不消灭保修义务。

本次未确认存在应登记为立法技术瑕疵的真实冲突。
上述问题保留供法学复核，不冒充已审定缺陷。

## 九、反例与工程隔离

源码包含非空合成反例：

1. 实际退场为7月5日、解除为7月6日时，
   第1款不能一律采用7月5日。

2. 无效且未完工、实际退场为7月5日时，
   第2款不能因另有7月6日解除日期输入而改用7月6日。

3. 基数类别确定不能推出具体金额已确定。

4. 应得金额已经确定不能推出实际退场日期已确定。

5. 证据未知不能视为事实否定。

6. 第23条不适用不能推出第14条相关实体请求败诉。

7. 无效日期不能通过 YYYYMMDD 数值大小判断直接生效。

两款同型结果通过单一 `retentionModel` 成组承载。

跨款独立性全称定理实际依赖该综合模型。
