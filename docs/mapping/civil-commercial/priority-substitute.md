# 建设工程价款优先受偿权：替代给付

## 任务与模型

- 任务：JG20。
- PR：[1997](https://github.com/lean-cn-law/lean-cn-law/pull/1997)。
- 分支：`feat/construction-priority-proceeds-time`。
- 基线：`1e9ac5401196910fbbfefbfcd7d756d805a5a406`。
- 模块：[PrioritySubstitute.lean](../../../CnLaw/Semantics/CivilCommercial/Contracts/PrioritySubstitute.lean)。
- 命名空间：`CnLaw.Semantics.PrioritySubstitute`。

本模块核验法释〔2026〕12号第20条规定的建设工程价款
优先受偿权替代给付路径，以及第23条规定的时际适用。

不重新实现第17条的工程与价款数额确认、
第18条折价协议行权、第19条债权受让人审查、
第21条行权期限起算规则或者清偿顺位与分配。

## 一、法源及版本

| 法源 | 版别日期 | 施行日期 | 法源声明 |
|---|---|---|---|
| 法释〔2026〕12号第20条 | 2026-03-17 | 2026-06-30 | `art20Source` |
| 同解释第23条第1款 | 2026-03-17 | 2026-06-30 | `art23p1Source` |
| 同解释第23条第2款 | 2026-03-17 | 2026-06-30 | `art23p2Source` |
| 同解释第23条第3款 | 2026-03-17 | 2026-06-30 | `art23p3Source` |
| 民法典第807条 | 2020-05-28 | 2021-01-01 | `art807Source` |
| 法释〔2020〕25号第41条 | 2020-12-25 | 2021-01-01 | `interp1Art41Source` |

官方原文：

- [最高人民法院：建设工程施工合同司法解释（二）](https://www.court.gov.cn/zixun/xiangqing/504221.html)
- [中华人民共和国民法典](https://www.court.gov.cn/zixun/xiangqing/233181.html)
- [最高人民法院：建设工程施工合同司法解释（一）](https://www.court.gov.cn/zixun/xiangqing/282111.html)

解释二于2026年3月17日通过，2026年6月29日公布，
2026年6月30日施行。

版别日期采用仓库语料登记的通过日期，
不混同公布日期与施行日期。

民法典采用已登记标识 `cn_03_001`。

基线全国法律库索引尚未登记两份建设工程施工合同司法解释，
因此使用：

- `.pending "construction_contract_interp2" ...`
- `.pending "construction_contract_interp1" ...`

依据：

- [全国法律库索引](https://github.com/lean-cn-law/lean-cn-law/blob/1e9ac5401196910fbbfefbfcd7d756d805a5a406/reports/national_300_skeleton_index.json)
- [解释二仓库语料](https://github.com/lean-cn-law/lean-cn-law/blob/1e9ac5401196910fbbfefbfcd7d756d805a5a406/corpus/construction_contract_interp2.md)
- [解释一仓库语料](https://github.com/lean-cn-law/lean-cn-law/blob/1e9ac5401196910fbbfefbfcd7d756d805a5a406/corpus/construction_contract_interp1.md)

语料键不等于正式全国法律库登记编号。
待登记不意味着司法解释未施行，
也不表示已通过独立 Norm 定位及一致性核验。

## 二、法律解释及范围

`art20Reading` 采用文义解释、体系解释及目的解释，
以民法典第807条规定的工程价款优先受偿权为基础，
将第20条理解为替代给付上的优先受偿路径。

最高人民法院发布解释二时的
[答记者问](https://www.court.gov.cn/zixun/xiangqing/504201.html)
说明第20条的代位性基础。

本模块不因原工程毁损、灭失或者被征收，
要求该工程仍然能够实际折价或者拍卖。

`underlyingPriority` 是外部法律事实评价，
表示基础建设工程价款优先受偿权是否依法成立并可主张。
它不是第20条另行明列的独立构成条件，
也不要求承包人事先取得确认优先受偿权的生效裁判。

模型不自行决定基础权利成立、存续、行权期限、
其他债权人顺位或具体价款范围。

## 三、法定枚举及共享动作

### 工程事由

| 第20条原文 | 类型化表示 |
|---|---|
| 毁损 | `ProjectEvent.damaged` |
| 灭失 | `ProjectEvent.destroyed` |
| 被征收 | `ProjectEvent.expropriated` |

`eventList` 绑定第20条解释及实际类型化名单。
`eventMapping` 逐项对应原文词项，
`eventEvidence` 实际使用该名单核验个案输入。

`ProjectEvent` 为非动作类型。

### 替代给付类别

| 第20条原文 | 类型化表示 |
|---|---|
| 保险金 | `ProceedsKind.insurance` |
| 赔偿金 | `ProceedsKind.damages` |
| 补偿金 | `ProceedsKind.compensation` |

`proceedsList`、`proceedsMapping` 和 `proceedsEvidence`
分别承载法定名单、原文词项映射及实际证据判断。

`ProceedsKind` 为非动作类型。

两个名单相互独立。
法律没有在此条规定毁损仅对应保险金、
灭失仅对应赔偿金或者征收仅对应补偿金。

`art20_all_nine_pairs` 对任意明列工程事由
与任意明列款项类别证明：

在其余条件成立且真实对应关系已经查明时，
模型不因事由和款项类别的组合额外排除支持结论。

该定理不证明九种组合均必然在现实中发生，
也不证明任意两个明列类别天然具有对应关系。

### 主张动作

| 原文词项 | 专题表示 | 共享动作 |
|---|---|---|
| 主张优先受偿 | `ClaimAction.claimPriority` | `request` |

`ClaimAction` 标记为 `legal_action`。

`claimActionMapping` 绑定真实原文，
`claimActionAdapter` 适配共享动作词汇，
`claimEvidence` 将实际提出主张的事实连接至规则。

`request` 只表达抽象请求行为，
不代表法院已经支持该请求。

## 四、证据表示及法律效果

`Option Bool` 的含义：

| 值 | 含义 |
|---|---|
| `some true` | 已经查明成立 |
| `some false` | 已经查明不成立 |
| `none` | 尚未查明 |

明列类别使用 `Option (Sum α Unit)`：

| 值 | 含义 |
|---|---|
| `some (.inl value)` | 已查明具体明列类别 |
| `some (.inr ())` | 已查明不属于明列类别 |
| `none` | 类别尚未查明 |

`inr` 不是增加新的法定枚举项，
而是保留已知不属于本条明列类别的输入。

`substituteModel.expected` 是实际案件判断，
直接使用 `assess`。

返回值为 `(时际适用范围, 第20条支持条件)`：

| 返回值 | 含义 |
|---|---|
| `(some true, some true)` | 本条支持条件成立 |
| `(some true, some false)` | 至少一项相关条件已查明不成立 |
| `(some true, none)` | 相关事实尚未查明 |
| `(some false, none)` | 超出解释二时际适用范围 |
| `(none, none)` | 时际适用尚未查明 |

已知反面事实不会因为另一条件缺证而消失。

证据未知不等于反面事实，
不直接转换为法院不予支持的最终裁判。

第20条支持条件不成立，
亦不当然否定承包人的全部基础优先受偿权、
其他行权路径或者普通债权。

## 五、场景、边界及定理导航

所有定理均位于
`CnLaw.Semantics.PrioritySubstitute` 命名空间。

| 场景 | 法源 | 边界及模型 | 定理 |
|---|---|---|---|
| JG20-S1：三种工程事由 | 第20条 | 实际使用 `eventList` | `every_listed_event_recognized` |
| JG20-S1：三类替代给付 | 第20条 | 实际使用 `proceedsList` | `every_listed_proceeds_recognized` |
| JG20-S1：九种组合 | 第20条 | 不增加一一配对限制 | `art20_all_nine_pairs` |
| JG20-S1：完整支持条件 | 第20条、民法典807条 | 实际 `LegalModel` 判断 | `art20_support_iff` |
| JG20-S2：对应关系与获得事实 | 第20条 | 任意案件的两项证据实际进入结果 | `correspondence_and_receipt_control_result` |
| JG20-S2：款项不对应工程 | 第20条 | 已知反面事实 | `noncorresponding_proceeds_not_supported` |
| JG20-S2：尚未获得款项 | 第20条 | 区分未获得与未知 | `proceeds_not_obtained_not_supported` |
| JG20-S2：对应证据未知 | 第20条 | 未知不能证明支持条件成立 | `unknown_correspondence_cannot_establish_support` |
| JG20-S2：获得证据未知 | 第20条 | 未知不能证明支持条件成立 | `unknown_receipt_cannot_establish_support` |
| 类别未查明与非明列类别 | 第20条 | 不混淆缺证及反面事实 | `event_missing_unknown`、`event_outside_list_refuted`、`proceeds_missing_unknown`、`proceeds_outside_list_refuted` |
| 有效受理日期 | 第23条 | 共享公历 `Ymd` | `art23_valid_acceptance` |
| 缺失及非法受理日期 | 第23条 | 保留未知 | `art23_missing_acceptance`、`art23_invalid_acceptance` |
| 非新受理一审 | 第23条 | 排除本解释时际适用 | `art23_not_new_first_instance` |
| 时际不适用 | 第23条 | 不输出实体否定结论 | `outside_scope_no_merits` |
| 时际适用未知 | 第23条 | 暂不输出实体判断 | `unknown_scope_no_merits` |
| 实际模型关联 | 第20条 | 不是平行或装饰性绑定 | `bound_model_is_actual_assessment` |

## 六、非空反例

源码提供合成事实例证：

1. 三种工程事由与三种款项的九种组合。
2. 保持其他事实不变，仅改变对应关系：
   成立、不成立、未知。
3. 保持其他事实不变，仅改变获得事实：
   成立、不成立、未知。
4. 已知款项不对应与获得事实未知并存。
5. 对应关系未知与已知尚未获得并存。
6. 对应关系及获得事实均未知。
7. 2026-06-29、2026-06-30、2026-07-01
   新受理一审案件对照。
8. 受理日期缺失、6月31日及非闰年2月29日。
9. 非新受理一审及案件性质未知。
10. 承包人主体、基础优先权、工程事由、款项类别
    及主张动作的否定与未知对照。

这些场景是模型区分能力的内核证明目标，
不是实际法院裁判，也不是已认定的立法缺陷。

## 七、跨条关系

民法典第807条提供基础优先受偿权规则。

解释一第41条仍提供一般行权期限规范。
本模块不计算十八个月届满日，
不使用540日作为十八个月的替代。

第20条与第21条分别处理替代给付及行权期限起算，
不在本模块推定替代给付实际获得之日重新启动行权期限。

既有 `ConstructionPricePriority` 模块处理一般权利、
顺位、分配及期限问题。

本模块不直接使用其中针对折价或者拍卖的
可变价判断作为替代给付的必要条件，
避免工程灭失时形成未经法源支持的额外排除。

第23条第三款的衔接规则不等于
此前全部司法解释当然废止。

## 八、其他合理解释及中性复核问题

本模块采用以已经实际获得替代给付为判断对象的口径。

关于已经确定但尚未实际支付的保险金、
赔偿金或者补偿金请求权，
可能存在基于代位性扩张保护对象的解释。

目前不将该扩张解释作为已经确定的现行规则，
也不将本模块的未获得结果解释为未来给付请求权
在其他法律路径下一律不能受到保护。

仍需法学复核的问题包括：

- 获得是否仅指实际支付到账，
  或者还可能包括已确定、可控制的替代财产？
- 替代给付由何主体获得时，
  承包人可以依法向相关主体主张优先受偿？
- 一笔保险金或者补偿金覆盖多个工程时，
  如何识别与承包工程对应的部分？
- 部分毁损、部分征收及混合赔偿项目中，
  如何区分工程替代价值与其他损失？
- 相关款项尚未支付时，
  是否存在依法可用的保全、执行或者其他请求路径？

这些问题保留外部事实认定及法律评价，
不由本模块设定统一规则。

不直接定性为 `legislativeDefect`，
也不宣称已证明跨解释稳健的法律漏洞。

## 九、官方案例及验证状态

已检索最高人民法院2026年6月29日发布的
[六个配套典型案例](https://www.court.gov.cn/zixun/xiangqing/504211.html)。

未发现直接裁判第20条替代给付优先受偿的案例。
其他工程价款或者折价补偿款案例不能代替该类案例。

本模块反例均为合成场景，不引用虚构案件。

作者已核对固定基线的 LegalModel、属性、
共享动作、TimePeriod 接口以及官方法源。

另以独立 Python 参考模型检查七项三值证据
与三种时际状态的6561种组合、
九种类别组合、四项单变量对照及四项日期边界。

该参考检查不等同于 Lean 内核证明。

当前交付环境没有 Lean/Lake，
未完成目标编译、实际公理依赖审计、
全仓结构核验及 Norm 发现器运行。

待执行：

- `lake build CnLaw.Semantics.CivilCommercial.Contracts.PrioritySubstitute`
- 在仓库外临时 driver 导入本模块，
  对全部公开定理执行 `#print axioms`。
- `python3 scripts/check_semantics_conformance.py --base 1e9ac5401196910fbbfefbfcd7d756d805a5a406`
- `python3 scripts/build_norm_verify.py --report`

结构核验应在包含本专题变更的本地 HEAD 上执行。

本交付不修改生成区、脚本或其他专题，
不代表已经通过独立审查或达到合入条件。
