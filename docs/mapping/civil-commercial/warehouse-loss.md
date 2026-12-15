---

## 民法典第917条：仓储物毁损、灭失责任及变质、损坏免责

- Lean 模块：`CnLaw.Semantics.CivilCommercial.Contracts.WarehouseLoss`
- 命名空间：`CnLaw.Semantics.WarehouseLoss`
- 法律标识：`cn_03_001`
- 覆盖条款：第917条全文
- 法源核验日期：2026-12-13
- 分支：`feat/warehouse-loss`

### 一、官方法源及版本

1. 《中华人民共和国民法典》，2020年5月28日通过，
   2021年1月1日起施行，第917条及相关条款。

   - [最高人民法院公布文本](https://www.court.gov.cn/zixun/xiangqing/233181.html)
   - [最高人民法院知识产权法庭文本](https://ipc.court.gov.cn/zh-cn/news/view-371.html)

2. 《最高人民法院关于适用〈中华人民共和国民法典〉
   合同编通则若干问题的解释》，法释〔2023〕13号，
   2023年5月23日通过，2023年12月5日起施行。

   - [最高人民法院公布文本](https://www.court.gov.cn/zixun/xiangqing/419382.html)
   - 第63条：违约损失、可预见性、扩大损失及受损方过错。
   - 第69条：施行及案件时间适用规则。

上述司法解释提供损失认定和损失扣减的体系性依据，
并非专门针对第917条混合原因设定统一免责顺序的解释。

本次检索未发现直接规定第917条混合原因统一责任比例
或者两句绝对优先关系的专项司法解释。
不将有限检索结论表述为不存在任何相关裁判或解释。

### 二、条文语义

第917条第一句规定储存期内因保管不善造成仓储物
毁损、灭失的赔偿责任。

第二句规定因下列原因导致仓储物变质、损坏的免责：

1. 仓储物本身的自然性质；
2. 包装不符合约定；
3. 超过有效储存期。

两句各有损害类型和因果构成。
第二句未明文重复第一句的储存期限制。

本模型分别保留：

- `liabilityGround`：第一句责任构成；
- `packagingGround`：包装不符合约定及其致损因果；
- `expiryGround`：有效储存期超期及其致损因果；
- `exemptionGround`：第二句免责构成。

法定免责原因存在但未导致相应损害，
不能单凭原因存在建立免责构成。

### 三、事实与计算模型

`Facts.period` 表示经外部认定的储存期状态：

- `inside`：储存期内；
- `outside`：储存期外；
- `unresolved`：储存期尚待认定；
- `invalid`：输入区间无效。

`periodAt` 接收已完成期限解释的整数时间刻度。
首尾均为已认定的包含端点。
它不是对所有合同约定期限的统一闭区间解释。

`expiredAt` 使用严格超过最后有效刻度的比较。
有效储存期与合同储存期限分别认定，
不得以一者代替另一者。

第914条无约定或约定不明确的情形，
通过外部事实认定或者 `unresolved` 保留，
不自动归类为储存期外。

损害分类：

| 类型 | 第一句损害范围 | 第二句损害范围 |
|---|---|---|
| `none` | 否 | 否 |
| `deterioration` | 是 | 是 |
| `damage` | 是 | 是 |
| `loss` | 是 | 否 |

其中，将实际发生的变质归入广义物理毁损，
是公开声明的文义建模口径。
完全灭失与严重变质的具体分类由外部认定。

`claimedLossCents` 使用整数分。
负数为异常输入；零和正数不改变已成立的法律构成。
零金额不意味着必然不存在物理损害，
也不表示必然存在可获支持的金钱请求。

该字段不用于计算最终赔偿金额或责任比例。

布尔事实代表已输入的肯定或未成立条件。
未成立不等于已证明反面事实。
本模块不承担举证责任分配和证据评价功能。

### 四、逐项法条与定理映射

以下定理均位于 `CnLaw.Semantics.WarehouseLoss`。

| 定理 | 对应规则或工程性质 |
|---|---|
| `period_inside_iff` | 第917条第一句：储存期成员关系 |
| `period_edges` | 已认定期间首尾及相邻刻度 |
| `reversed_period_invalid` | 倒置期间异常 |
| `expiry_edges` | 第二句：严格超过有效储存期 |
| `art917_grounds` | 第917条两句完整构成的全称刻画 |
| `no_care_causation` | 第一句保管不善的致损因果 |
| `outside_no_liability_ground` | 第一句储存期限制 |
| `no_damage_no_grounds` | 两句均须具有相应损害 |
| `total_loss_no_exemption_ground` | 不直接将第二句扩张到灭失 |
| `packaging_without_cause` | 包装不符合约定但无致损因果 |
| `expiry_without_cause` | 超期但无致损因果 |
| `exemption_period_independent` | 第二句不附加第一句期间限制 |
| `ground_classification` | 两类构成四种组合完整保留 |
| `assessment_table` | 合法且期间明确输入的分类充要条件 |
| `invalid_input` | 负金额与无效期间拒绝 |
| `unresolved_period_review` | 期间未决不视为期间外 |
| `nonnegative_amount_invariant` | 非负金额不决定法律构成 |
| `ordinary_witnesses` | 责任及三种免责路径的非空见证 |
| `mixed_witness` | 同一损害的责任与免责原因并存 |
| `grounds_not_mutually_exclusive` | 否定两类构成当然互斥 |
| `causal_single_variable_edges` | 因果或原因事实的单变量反例 |
| `damage_kind_edges` | 变质、损坏、灭失及无损害边界 |
| `period_amount_witnesses` | 期间状态及负一分、零分、一分边界 |

覆盖登记代表定理：`art917_grounds`。

上述定理验证的是公开语义模型，而非对真实案件
中保管不善、因果关系或损失金额的司法认定。

#### 法源绑定与架构迁移

本条为一个自然款，两句同属第1款。`source2020Art917` 使用
`cn_03_001`、版别日 `2020-05-28`、条号 `.ordinary 917`、款 `"1"`，
版别键与固定基线 NormVerify 登记一致，逐字引文与官方正文及合同编语料一致；
施行日另为 `2021-01-01`。

| 实际规则或表示 | 类型化绑定及边界 |
|---|---|
| `periodAt` | `periodModelBinding`：外部已认定的包含端点，不解释法定或约定期限 |
| `expiredAt` | `expiryTimeModelBinding`：严格超期，与合同储存期分离 |
| `PeriodStatus.inside` | `storagePeriodTermBinding` / `storagePeriodTermMapping`：储存期内 |
| `liabilityKind` | `liabilityDamageBinding` / `liabilityDamageMapping`：毁损对应变质与其他物理损坏（既有广义读法），灭失单列 |
| `exemptionKind` | `exemptionDamageBinding` / `exemptionDamageMapping`：变质、损坏，不自动扩展至灭失 |
| `liabilityGround` | `liabilityModelBinding`：第一句独立责任构成 |
| `packagingGround` | `packagingModelBinding`：包装不符合约定且致损 |
| `expiryGround` | `expiryModelBinding`：有效储存期超期且致损 |
| `exemptionGround` | `exemptionModelBinding`：第二句三类原因与损害类型，不排除混合原因 |
| `classifyGrounds` | `groundClassificationBinding`：两句构成的四种组合 |
| `assess` | `assessmentModelBinding`：原有初筛及异常、未决分支 |
| `Assessment` | `assessmentEffectBinding` / `assessmentEffectMapping`：非行动的实质结果表示，仅映射两句明示的赔偿效果在单独构成情形中的代表值 |

上述绑定的 `expected` 使用实际原规则；两份损害枚举从原损害判断过滤得出，
不另建一套脱离规则的词项集合。原有23条定理的命题直接引用已绑定的规则，
不修改定理名称、命题或证明，也不将法律定理标作辅助。
新增匿名回归直接调用绑定的 `expected`，验证保管不善、自然性质、包装、超期及混合原因，
并保留原期间及超期临界两侧测试。

`Facts` 是实际规则的外部事实表示。`Assessment` 是非行动的实质法律判断结果类型，
由 `groundClassificationBinding` 和 `assessmentModelBinding` 绑定。
其效果映射取实际分类规则在单独构成时的输出：原文“保管人应当承担赔偿责任”对应
`liabilityOnly`，“保管人不承担赔偿责任”对应 `exemptionOnly`。
`Only` 是另一句构成未成立的模型分类条件，并非法条另设的排他前提或最终裁判。
`mixedReview`、`neither`、`unresolvedPeriod`、`invalidInput` 仅在构造子层面注明为
非明列的复核、对照或异常状态；混合原因等实质判断仍由上述两份完整规则绑定覆盖。
不将这些状态虚构为法定列举，也不将整个 `Assessment` 标作辅助。
其他辅助分类（非明列输入对照状态及五个合成事实夹具）保持不变。
绑定不增加法定前提、赔偿比例或解释采纳结论。

### 五、混合原因与其他解释

`mixedCase` 从正常责任见证出发，
仅改变自然性质致损事实，
即可同时成立两句的独立构成。

分类返回 `mixedReview`，
不自动适用全部免责或者全额赔偿。

其他应接受法学复核的问题包括：

1. 自然性质或不符合约定的包装仅造成可分离的部分损害时，
   能否分别认定免责部分与保管不善致损部分。
2. 原始变质由自然性质造成，而未通知、未处置等
   保管行为进一步扩大损害时，如何认定扩大损失。
3. 数种原因共同造成不可分离损害时，
   如何认定因果贡献、双方过错与赔偿范围。
4. 严重变质、完全丧失使用价值与法律上灭失之间
   如何分类，第二句是否存在体系解释上的扩张空间。

本模块没有将这些可能的解释确认为有权解释，
也不建立未经核验的现行规则候选。

原始构成重叠属于应保留的复核线索，
不直接认定为立法缺陷。

### 六、与其他条款的边界

- 第906条：危险物品或易变质物品的说明、
  相应资料及保管条件义务。
- 第907条：入库验收与验收后的责任。
- 第912、913条：变质、损坏后的通知及必要处置。
- 第914—916条：期限不明、逾期提取和提存。
- 第918条：本章未规定事项与保管合同规则衔接。
- 第584、591、592条：赔偿范围、减损和双方过错。
- 合同编通则司法解释第63条：具体损失认定及扣减。

上述规则不被第917条模型替代。

特别是第897条无偿保管责任例外，
不直接移植到第917条仓储合同责任模型。

`neither`、`exemptionOnly` 和储存期外状态，
均不得用于自动排除其他条款产生的责任。
