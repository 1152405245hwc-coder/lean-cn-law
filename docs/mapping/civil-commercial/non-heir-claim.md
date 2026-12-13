---

## 继承人以外之人的酌给数额比较与独立诉权

### 法源与模块

- [《中华人民共和国民法典》](https://ipc.court.gov.cn/zh-cn/news/view-371.html)第1131条。
- [《最高人民法院关于适用〈中华人民共和国民法典〉继承编的解释（一）》](https://www.court.gov.cn/zixun/xiangqing/282091.html)第20、21条，法释〔2020〕23号。
- 上述规范均自2021年1月1日起施行。
- 仓库语料：[民法典继承编](../../../corpus/civil_code_succession.md)、[继承编解释（一）](../../../corpus/civil_code_succession_interp1.md)。
- 语义模块：[NonHeirClaim.lean](../../../CnLaw/Semantics/CivilCommercial/Succession/NonHeirClaim.lean)。
- 命名空间：`CnLaw.Semantics.Succession.NonHeirClaim`。

### 事实前提与法律效果

复用 `TestamentaryBequestDiscretion` 的
`Art1131EstateShareCase` 和 `isEligibleForArt1131Share`，
沿用其已核定的主体身份及扶养资格口径。

| 法条 | 规则 |
|---|---|
| 第1131条 | 继承人以外符合两项法定扶养情形之一的人，可以分给适当遗产。 |
| 解释第20条 | 根据具体情况，适当分给的遗产可以多于或者少于继承人，并非必须等额。 |
| 解释第21条 | 上述人员依法取得被继承人遗产的权利受到侵犯时，本人有权以独立诉讼主体资格向人民法院起诉。 |

`actualAllotmentFen` 独立记录经外部核定的实际分给数额，
以整数分计量。`none` 表示实际数额尚未确定，
`some 0` 表示确定为零。不得以拟分给数额代替实际所得。

`heirReference` 表示同一遗产中选定的继承人比较对象：
无对象、对象或数额待核、已知实际所得。
比较结果区分少于、等于、多于、不适用、无对象及待核。

`infringement` 独立表示依法取得遗产权利受侵害的事实，
区分成立、不成立及待核。少于继承人不自动构成侵害。

`meritsOutcome` 是外部裁判结果，不由独立诉权推导。

### 定理映射

| 定理 | 前提与结论 |
|---|---|
| `known_comparison_iff` | 资格成立且双方实际数额已知时，少于、等于、多于分别等价于对应的整数大小关系。 |
| `comparison_not_applicable_iff` | 第20条比较不适用，当且仅当第1131条资格不成立。 |
| `comparison_no_comparator_iff` | 无比较对象结果成立，当且仅当资格成立且比较对象明确不存在。 |
| `comparison_pending_iff` | 比较待核，当且仅当资格成立且比较对象待核，或对象未被确定为不存在且实际分给数额未定。 |
| `standing_right_iff` | 本人独立起诉权成立，当且仅当资格成立且依法取得遗产权利受侵害。 |
| `standing_not_triggered_iff` | 第21条路径未触发，当且仅当资格不成立或侵害明确不成立。 |
| `standing_pending_iff` | 第21条诉权判断待核，当且仅当资格成立且侵害事实待核。 |
| `proposal_independent` | 任意改变拟分给数额，实际数额比较及独立诉权判断均不改变。 |
| `standing_amounts_merits_independent` | 固定资格及侵害事实，任意改变实际所得、比较对象和裁判结果，独立诉权判断不变。 |
| `comparison_evidence_independent` | 固定资格及数额输入，任意改变侵害事实和裁判结果，数额比较不变。 |
| `comparison_examples` | 构造合格请求人的少于、等于、多于、明确零值、数额未定、无比较对象及对象待核的见证。 |
| `less_not_infringement_examples` | 固定少于继承人的数额关系，侵害否定、肯定及待核分别产生不同诉权判断；无比较对象不排除已触发的独立诉权。 |
| `standing_not_success_examples` | 独立诉权成立可与裁判未定或外部输入的诉请未获支持并存；变为法定继承人时，本专题两条路径均不适用。 |

### 模型边界

第20条允许根据具体情况多于或者少于继承人，
不意味着任意不等额分配均合法，也不排斥等额分配。

本模块仅比较实际分给数额，不判断适当性、具体比例、
遗产总额守恒、多名继承人之间的比较基准选择或份额裁量。

侵害待核不等于侵害不存在，也不代表法院应当拒绝受理。
本模块不处理立案条件、证明责任、诉讼时效或实体胜诉条件。

裁判结果的构造见证仅验证模型输入独立性，
不证明特定裁判正确或错误。

不重复既有酌给资格及份额模型，不覆盖 `EstateDestination`
所处理的解释第41条无人继承又无人受遗赠时的酌给诉请路径。

本模块证明形式化规则的性质，不替代个案事实调查与司法裁量。
