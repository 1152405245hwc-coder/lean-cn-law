---

## 无人继承又无人受遗赠的遗产归属与酌给诉请

### 法源与版本

- 《中华人民共和国民法典》第1131、1160条，2020年5月28日通过，2021年1月1日起施行。[官方全文](https://ipc.court.gov.cn/zh-cn/news/view-371.html)。
- 《最高人民法院关于适用〈中华人民共和国民法典〉继承编的解释（一）》第41条，法释〔2020〕23号，2021年1月1日起施行。[官方全文](https://www.court.gov.cn/zixun/xiangqing/282091.html)。
- 仓库语料：`corpus/civil_code_succession.md`、`corpus/civil_code_succession_interp1.md`。
- 条文标识：`civil_code_succession#art1131`、`civil_code_succession#art1160`、`civil_code_succession_interp1#art41`。
- 基线：`811827fa4a6ca236cb2ffbad7a9a015a8066f5e6`。
- 模块：`CnLaw.Semantics.CivilCommercial.Succession.EstateDestination`。
- 定理命名空间：`CnLaw.Semantics.EstateDestination`。

### 规范结构

第1160条以无人继承且无人受遗赠为共同前提。
死者生前不是集体所有制组织成员的，遗产归国家所有并用于公益事业；
死者生前是该类组织成员的，遗产归其所在集体所有制组织所有。

第1131条允许向继承人以外符合两项扶养情形之一的人分给适当遗产。
第41条进一步规定，在第1160条归属场景下，符合第1131条资格的人
提出取得遗产的诉讼请求时，人民法院应当视情况适当分给遗产。

第1131条的一般酌给规则与第41条特定场景中的法院义务不应混同。
适当分给的具体数额仍属于个案判断。

### 外部事实与模型

| 输入或输出 | 含义 |
| --- | --- |
| `Evidence.yes` | 事实已证实 |
| `Evidence.no` | 事实已证否 |
| `Evidence.pending` | 事实尚待核定 |
| `noHeir` | 就所涉遗产依法核定无人继承，而非仅无第一顺序或法定继承人 |
| `noLegatee` | 就所涉遗产依法核定无人受遗赠 |
| `collectiveMember` | 死者生前是否属于集体所有制组织 |
| `nonHeir` | 请求人是否属于继承人以外的人 |
| `reliedOnDecedent` | 请求人是否依靠被继承人扶养 |
| `substantiallySupportedDecedent` | 请求人是否对被继承人扶养较多 |
| `seeksEstateInCourt` | 是否提出取得遗产的诉讼请求 |
| `stateForPublicWelfare` | 国家所有及公益用途规范要求 |
| `memberCollective` | 死者生前所在集体所有制组织所有 |
| `mustAllotAppropriately` | 法院应当视情况适当分给遗产 |

`Evidence.both` 表达三态合取：任一条件被证否即为否，
全部证实才为是，否则待核。
`Evidence.either` 表达三态析取：任一条件证实即为是，
全部证否才为否，否则待核。

`escheatGate` 核定第1160条共同前提；
`destination` 确定法定归属分支；
`eligibility` 与 `claimantEligibility` 核定第1131条资格；
`art41Duty` 独立核定第41条义务是否触发。

### 逐定理映射

#### 第1160条

| Lean 定理 | 前提与结论 |
| --- | --- |
| `art1160_gate_yes_iff` | 双重条件成立，当且仅当无人继承和无人受遗赠均已证实。 |
| `art1160_gate_no_iff` | 双重条件不成立，当且仅当其中至少一项被证否。 |
| `art1160_gate_pending_iff` | 双重条件待核，当且仅当两项均未被证否且至少一项待核。 |
| `art1160_state_iff` | 国家所有并用于公益事业，当且仅当双重条件成立且生前集体成员身份被证否。 |
| `art1160_collective_iff` | 归所在集体所有，当且仅当双重条件成立且生前集体成员身份已证实。 |
| `art1160_not_applicable_iff` | 第1160条归属规则不适用，当且仅当双重条件不成立。 |
| `art1160_destination_pending_iff` | 具体归属待核，当且仅当双重条件待核，或者双重条件成立但成员身份待核。 |

#### 第1131条

| Lean 定理 | 前提与结论 |
| --- | --- |
| `art1131_eligibility_yes_iff` | 资格成立，当且仅当请求人为继承人以外的人且至少一项扶养情形已证实。 |
| `art1131_eligibility_no_iff` | 资格不成立，当且仅当非继承人条件被证否或者两项扶养情形均被证否。 |
| `art1131_eligibility_pending_iff` | 资格待核，当且仅当非继承人条件及扶养择一条件均未被证否且至少一个待核。 |
| `art1131_dependent_sufficient` | 已证实为继承人以外的依靠被继承人扶养者，不论另一项扶养事实如何，资格成立。 |
| `art1131_supporter_sufficient` | 已证实为继承人以外的对被继承人扶养较多者，不论另一项扶养事实如何，资格成立。 |
| `art1131_known_compatibility` | 按旧模型布尔字段作对应转换后，新旧资格结果一致；不证明旧字段足以认定现实中的完整主体资格。 |

#### 继承编解释（一）第41条

| Lean 定理 | 前提与结论 |
| --- | --- |
| `art41_required_iff` | 应当视情况适当分给遗产，当且仅当双重归属条件、1131条资格及取得遗产诉请均已证实。 |
| `art41_not_triggered_iff` | 第41条特定义务未触发，当且仅当上述三项条件至少一项被证否。 |
| `art41_pending_iff` | 第41条义务待核，当且仅当三项条件均未被证否且至少一项待核。 |
| `art41_membership_independent` | 对任意案件及任意替换的成员身份事实，仅改变成员身份不改变第41条义务结果。 |
| `art1131_eligibility_claim_independent` | 对任意请求人及任意替换的诉请事实，仅改变诉请不改变第1131条资格。 |
| `art41_required_implies_escheat_gate` | 第41条应当适当分给义务成立，必然意味着第1160条双重条件成立。 |

#### 边界算例

| Lean 定理 | 核验内容 |
| --- | --- |
| `art1160_dual_gate_examples` | 无人继承与无人受遗赠不可相互替代；一项待核、另一项成立时待核；另一项被证否时不适用。 |
| `art1160_membership_examples` | 双重条件成立时，切换成员身份的否、是、待核，分别产生国家、集体及具体归属待核结果。 |
| `art1131_eligibility_examples` | 两项扶养情形分别成立或同时成立均可满足扶养条件；继承人排除、主体待核、扶养待核和两项均否分别处理。 |
| `art41_destination_examples` | 固定双重条件、资格和诉请均成立，国家归属、集体归属及成员身份待核均触发共同酌给义务。 |
| `art41_claim_examples` | 固定归属条件及第二项扶养资格，切换诉请的有、无、待核分别产生应当适当分给、未触发及待核；无诉请不消灭资格。 |
| `art41_missing_conditions_examples` | 已提出诉请不能替代资格或无人受遗赠条件；相关资格或归属事实缺证时义务待核。 |

### 建模边界

1. 输入针对已依法界定的遗产，不负责调查继承人、确定遗嘱效力、
   核验遗赠接受期限或处理遗赠扶养协议。
2. 国家公益用途属于规范要求，不表示实际使用已经符合要求。
   集体归属指死者生前所在组织，不是任意集体或住所地村集体。
3. 成员身份待核时不默认国家所有。
   在双重条件、资格及诉请均成立时，由于两种法定归属均适用
   第41条，具体成员身份待核不阻断该共同义务。
4. 第41条义务未触发不等于否定第1131条资格、
   其他救济途径或一般诉权；不建模解释（一）第21条的独立诉权。
5. 不认定固定份额、最低比例、具体判决结果、权利实际移转、
   公益用途实际履行或国家与集体最终取得的财产数量。
6. `Basic.lean` 的 `escheatLabel` 及分配引擎保持不变。
   `TestamentaryBequestDiscretion.lean` 继续负责已知布尔事实下
   的资格及金额守恒；本模块扩展缺证语义及第41条义务，
   不重复计算或修改原有金额分配。
7. 本专题属于现行规范的形式化核验，不据此宣称立法瑕疵。
