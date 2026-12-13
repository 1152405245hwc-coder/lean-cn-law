---

## 保管合同中的第三人主张、返还与通知

### 一、法源与版本

核心法源：

- 《中华人民共和国民法典》第896条第1、2款。
  2020年5月28日通过，2021年1月1日起施行。
  最高人民法院公布页面日期为2020年6月1日。
  https://www.court.gov.cn/zixun/xiangqing/233181.html

相关条款：

- 民法典第899、900条：领取保管物及返还义务。
- 民法典第903条：保管人的留置权及约定例外。

程序法及司法解释：

- 《中华人民共和国民事诉讼法》第103—106条，
  2023年9月1日第五次修正，2024年1月1日起施行。
  https://ipc.court.gov.cn/zh-cn/news/view-6231.html
- 《最高人民法院关于适用〈中华人民共和国民事诉讼法〉
  的解释》第154—156、165—168条。
  2022年3月22日通过第二次修正，
  2022年4月10日起施行。
  https://www.court.gov.cn/zixun/xiangqing/353651.html
- 《最高人民法院关于人民法院民事执行中查封、扣押、
  冻结财产的规定》第1条。
  2020年12月23日通过修正，2021年1月1日起施行。
  https://www.court.gov.cn/fabu/xiangqing/282661.html

核验日期：2026年12月13日。

上述程序规范用于辨别申请、措施采取及法律效力，
不替代第896条的合同义务规则。

本次检索未确认直接改写第896条两款构成要件的
专门司法解释。不得将此表述理解为穷尽全部法源。

### 二、建模范围

Lean 模块：

`CnLaw.Semantics.CivilCommercial.Contracts.CustodyClaims`

命名空间：

`CnLaw.Semantics.CustodyClaims`

第896条第1款处理第三人权利主张对返还义务的影响。
第2款处理保管人向寄存人及时通知的义务。

两个规范路径分别评价，不相互替代。

#### 2.1 措施状态

| 状态 | 含义 |
|---|---|
| `absent` | 未采取相关措施 |
| `pending` | 仅申请或尚未依法采取有效措施 |
| `ineffective` | 已认定措施不具有当前适用效力 |
| `effective` | 已依法采取且当前对本保管物有效 |
| `unresolved` | 措施存在、效力或适用范围尚待认定 |

保全与执行分别输入，不要求二者同时成立。

措施状态按同一保管物、同一评价时点确定。
对部分财产采取措施的，应依具体标的范围分别评价，
不能扩张至其他未受措施约束的保管物。

措施是否已经依法生效，不以保管人个人判断为准。
法院措施存在争议的，不得自行按照无效处理。

#### 2.2 返还效果

| 状态 | 含义 |
|---|---|
| `outside` | 尚未认定第三人权利主张，本款路径域外 |
| `preserved` | 第三人主张本身不阻却返还义务 |
| `exception` | 存在第896条第1款所列措施例外 |
| `review` | 无已确认有效措施，但措施状态未决 |

`preserved` 不等于立即返还。

是否已经具备当前返还条件，另由 `ReturnBasis`
承接第899、900、903条及其他适用规则。

`exception` 不意味着返还债务永久消灭，
亦不决定保管物最终应向谁交付。

`outside` 不意味着其他规范允许返还，
也不排除法院措施对当事人的独立约束。

#### 2.3 通知义务

第三人对保管人提起本条语境下的相关诉讼，
或者针对保管物申请扣押，均可触发通知义务。

不要求扣押申请已经获准或执行，
不要求保管人的返还义务已受到阻却。

两项触发事实均未认定时，本款未建立通知义务。
不据此否定诚信原则、其他条款或者合同约定
可能产生的通知义务。

布尔输入属于已认定事实的投影。
尚未调查清楚的事实不能直接作为已经证实的反面事实。

本模块不量化“及时”，不判断通知是否已经履行，
也不预设保管人在不知悉诉讼或申请时已经违约。

#### 2.4 类型化法源与解释绑定

绑定采用 `cn_03_001`、版别日 `2020-05-28`，生效日仍为
`2021-01-01`。法源对象 `source2020Art896p1`、
`source2020Art896p2` 分别逐字保存两款原文；一般返还条件的体系解释
另列 `source2020Art899p1`、`source2020Art899p2`、
`source2020Art900p1`、`source2020Art903p1` 为配套依据。

| 实际法律模型绑定 | 原规则及定理对应 |
|---|---|
| `returnEffectModelBinding` | `returnEffect`；`return_preserved_iff`、`return_exception_iff`、`return_review_iff`、`return_outside_iff`、`art896_rules`、`procedures_independent`、`present_return_rules` |
| `noticeRequiredModelBinding` | `noticeRequired`；`notice_iff`、`art896_rules` |
| `assessModelBinding` | `assess`；`procedures_independent`、`boundary_witnesses`，同时关联返还与通知规则 |
| `presentReturnModelBinding` | `presentReturn`；`present_return_rules`、`baseline_witnesses` |

下列类型化枚举映射以原规则的实际求值为基础，
不把模型中的全部状态冒充法条明列事项。

| 法源绑定及映射 | 正面解释值 |
|---|---|
| `effectiveMeasureBinding` / `effectiveMeasureMapping` | 第896条第1款的依法保全或执行措施；分别固定另一路无措施，筛得 `MeasureState.effective` |
| `returnEffectEnumerationBinding` / `returnEffectMapping` | 第896条第1款的返还义务保留 `ReturnEffect.preserved` 与措施例外 `ReturnEffect.exception` |
| `returnBasisEnumerationBinding` / `returnBasisMapping` | 第900条归还义务的正面依据；在主张成立且无措施时筛得 `ReturnBasis.due`，并不由第900条单独认定个案条件 |
| `presentReturnEnumerationBinding` / `presentReturnMapping` | 固定一般返还条件成立，对照 `PresentReturn.required` 与 `PresentReturn.exception` |

四个状态类型均为非动作的法律表示类型。仅对未由法条正面列明的
构造器说明分类理由：`MeasureState.absent`、`pending`、`ineffective`、
`unresolved`；`ReturnEffect.outside`、`review`；
`ReturnBasis.notEstablished`、`unresolved`；
`PresentReturn.outside`、`notEstablished`、`review`。
这些否定、证据状态或域外结果仍参与原模型、原定理及反例，
未排除任何规则函数或定理，未缩小输入域。

绑定新增直接求值回归，覆盖单纯第三人主张、诉讼、待决扣押申请、
有效保全、独立执行及一般返还条件未成立。结构绑定不代表法学采纳，
编译及架构门禁结果以实际运行记录为准。

### 三、逐项定理映射

下表定理名称均位于命名空间
`CnLaw.Semantics.CustodyClaims`。

| 定理 | 条款 | 核验内容 |
|---|---|---|
| `return_preserved_iff` | 第896条第1款 | 无有效或未决措施时，第三人主张不阻却返还 |
| `return_exception_iff` | 第896条第1款 | 保全或执行任一有效即可触发例外 |
| `return_review_iff` | 第896条第1款 | 未决措施不等于不存在措施 |
| `return_outside_iff` | 第896条第1款 | 未认定第三人主张时，不适用本款主张路径 |
| `notice_iff` | 第896条第2款 | 诉讼与扣押申请为择一条件 |
| `art896_rules` | 第896条两款 | 返还保留、措施例外与通知义务的全称特征 |
| `procedures_independent` | 第896条两款 | 固定主张及措施，程序事件不改变返还效果 |
| `present_return_rules` | 第896、899、900、903条 | 不推定即时返还，不吞并例外及未决状态 |
| `boundary_witnesses` | 第896条两款 | 正常情形、程序临界两侧及异常反例 |
| `baseline_witnesses` | 第896、899、900、903条 | 一般返还条件单变量反例 |

覆盖登记代表定理：

`CnLaw.Semantics.CustodyClaims.art896_rules`

代表定理同时覆盖第896条两款的核心规范路径。

### 四、关键反例

以下除指定变化外，其余相关事实保持不变。

| 场景 | 返还效果 | 通知义务 |
|---|---|---|
| 仅第三人主张权利 | preserved | 否 |
| 增加针对保管人的相关诉讼 | preserved | 是 |
| 增加针对保管物的扣押申请 | preserved | 是 |
| 扣押申请尚未形成有效措施 | preserved | 是 |
| 上一情形变为有效保全 | exception | 是 |
| 保全尚待采取，但执行有效 | exception | 是 |
| 已确认保全措施失效 | preserved | 是 |
| 保全效力未决且无有效执行 | review | 是 |
| 保全效力未决但执行有效 | exception | 是 |
| 有效措施且两类通知事件均未认定 | exception | 否 |
| 未认定实体权利主张，但认定相关诉讼 | outside | 是 |
| 未认定第三人主张但存在有效措施 | outside | 否 |
| 两类通知事件同时成立 | preserved | 是 |

最后一行以不存在有效或未决措施为背景。

表中“否”仅表示第896条第2款未建立通知义务。

一般返还条件的独立反例：

- 条件成立：`required`。
- 条件未成立：`notEstablished`。
- 条件尚待认定：`review`。

三种情形均保持第896条第1款结果为 `preserved`。

### 五、其他合理解释与待复核问题

1. 诉讼提出、法院受理、送达与保管人知悉之间，
   何时开始评价通知是否及时，仍需个案认定。
   不将送达或知悉擅自增设为第2款明文触发条件，
   也不将未知事件推定为已经违反通知义务。

2. 已作出裁定但尚未实际移转保管物的情形，
   应结合裁定送达、法律效力及具体措施内容判断。
   不以是否发生物理移转作为统一生效标准。

3. 单纯第三人权利主张是否依据诚信原则产生
   其他通知义务，属于第896条第2款之外的判断。
   本模块的否定结果不排除该路径。

4. 第三人实体权利已经获得确认、法院允许特定交付，
   或其他法定抗辩成立时，应适用相应规范。
   不以本模块替代所有权、执行异议或者留置权判断。

5. `effective` 的判断以依法采取且当前适用的措施为准。
   本模块不赋予保管人自行宣告司法措施无效的权力。

上述为建模边界及待核实解释问题，
不宣称已经发现两个相互冲突的有权解释，
不宣称已经证成法律漏洞。

如独立法学复核确认存在实质解释分歧，
应按仓库多解释内核要求并列建模并登记复核。

关联任务：
https://github.com/orgs/lean-cn-law/projects/1/views/1?pane=issue&itemId=339720409

### 六、独立审查导航

请独立审查，下表仅供定位。

| 中性审查问题 | 官方法源、条款及版本 | 关键边界及对应定理 |
|---|---|---|
| 第三人主张权利如何影响已有返还义务？ | 民法典第896条第1款，2021-01-01施行 | 无有效措施与存在有效措施；`return_preserved_iff` |
| 保全与执行是否各自足以产生例外？ | 民法典第896条第1款；民诉法2023年修正第103—106条 | 单一路径有效、另一路未决；`return_exception_iff` |
| 申请、采取措施及措施效力应如何区分？ | 民诉法2023年修正第103—106条；民诉法解释2022年修正第154—156、165—168条；执行查封规定2020年修正第1条 | pending、effective、ineffective、unresolved；`return_review_iff`、`boundary_witnesses` |
| 未认定第三人权利主张时如何评价？ | 民法典第896条第1款，2021-01-01施行 | 域外不等于许可；`return_outside_iff` |
| 诉讼与扣押申请分别产生何种义务？ | 民法典第896条第2款，2021-01-01施行 | 两项择一及同时成立；`notice_iff` |
| 两款条件是否存在相互依赖？ | 民法典第896条两款，2021-01-01施行 | 单改程序事件；`procedures_independent`、`art896_rules` |
| 返还义务保留是否意味着当前必须履行？ | 民法典第896、899、900、903条，2021-01-01施行 | 一般返还条件成立、未成立、未决；`present_return_rules`、`baseline_witnesses` |

### 七、验证及证据等级

- 本交付包含10个公开定理。
- 独立Python参考模型实测600组穷举组合、14组专项测试，
  复测通过。
- Python参考模型不是Lean内核验证的替代。
- 未涉及金额计算，未引入虚构的金额阈值或通知期限。
- 未手工修改全局模块表、公理审计表及自动生成产物。
