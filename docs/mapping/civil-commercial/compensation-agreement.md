# 建设工程施工合同无效后的折价补偿协议

## 一、任务与模型

- 任务：JG12。
- PR：[2004](https://github.com/lean-cn-law/lean-cn-law/pull/2004)。
- 分支：`feat/construction-settlement-rules`。
- 基线：`f9dcd6bc908a8b45fbc9f2315cadbc388396db5b`。
- 模块：[CompensationAgreement.lean](../../../CnLaw/Semantics/CivilCommercial/Contracts/CompensationAgreement.lean)。
- 命名空间：`CnLaw.Semantics.CompensationAgreement`。
- 架构参考：[PR #1997](https://github.com/lean-cn-law/lean-cn-law/pull/1997)。

本模块核验法释〔2026〕12号第12条规定的双方、
三方折价补偿协议及第23条时际适用。

不重新实现第10条固定总价比例法、第11条合同约定参照范围、
工程质量保证金计算或者其他工程价款结算规则。

## 二、法源及版本

| 法源 | 版别日期 | 施行日期 | 法源声明 |
|---|---|---|---|
| 法释〔2026〕12号第12条第1款 | 2026-03-17 | 2026-06-30 | `art12p1Source` |
| 同解释第12条第2款 | 2026-03-17 | 2026-06-30 | `art12p2Source` |
| 同解释第23条第1款 | 2026-03-17 | 2026-06-30 | `art23p1Source` |
| 同解释第23条第2款 | 2026-03-17 | 2026-06-30 | `art23p2Source` |
| 同解释第23条第3款 | 2026-03-17 | 2026-06-30 | `art23p3Source` |
| 民法典第793条第1款 | 2020-05-28 | 2021-01-01 | `civil793p1Source` |
| 民法典第465条第1款 | 2020-05-28 | 2021-01-01 | `civil465p1Source` |
| 法释〔2020〕25号第1条第2款 | 2020-12-25 | 2021-01-01 | `interp1Art1p2Source` |
| 同解释第24条第1款 | 2020-12-25 | 2021-01-01 | `interp1Art24p1Source` |
| 同解释第24条第2款 | 2020-12-25 | 2021-01-01 | `interp1Art24p2Source` |

官方原文：

- [建设工程施工合同司法解释（二）](https://www.court.gov.cn/zixun/xiangqing/504221.html)
- [中华人民共和国民法典](https://www.court.gov.cn/zixun/xiangqing/233181.html)
- [建设工程施工合同司法解释（一）](https://www.court.gov.cn/zixun/xiangqing/282111.html)

解释二于2026年3月17日通过，2026年6月29日公布，
2026年6月30日施行。

版别采用仓库语料登记的通过日期，不混同公布日期与施行日期。

民法典采用已登记标识 `cn_03_001`。

固定基线全国法律库索引未检出两份建设工程施工合同司法解释，
故分别使用待登记标识：

- `.pending "construction_contract_interp2" ...`
- `.pending "construction_contract_interp1" ...`

仓库证据：

- [固定基线全国法律库索引](https://github.com/lean-cn-law/lean-cn-law/blob/f9dcd6bc908a8b45fbc9f2315cadbc388396db5b/reports/national_300_skeleton_index.json)
- [解释二语料](https://github.com/lean-cn-law/lean-cn-law/blob/f9dcd6bc908a8b45fbc9f2315cadbc388396db5b/corpus/construction_contract_interp2.md)
- [解释一语料](https://github.com/lean-cn-law/lean-cn-law/blob/f9dcd6bc908a8b45fbc9f2315cadbc388396db5b/corpus/construction_contract_interp1.md)

语料键不等于全国法律库正式登记编号。

待登记不意味着司法解释未施行，也不表示已经完成
独立 Norm 定位及一致性核验。

## 三、法律解释及范围

`art12Reading` 采用文义解释及体系解释。

第12条第1款处理建设工程施工合同无效、工程质量合格时，
发包人与承包人已经达成折价补偿协议的情形。

第二款将相应规则扩展至发包人、承包人与接受转包或者
违法分包的单位或者个人达成的折价补偿协议。

本模型将第二款的参照处理理解为沿用第一款的
施工合同无效、工程质量合格及当事人主张条件。

第二款增加的是协议主体组合，不是要求全部当事人
共同提出诉讼主张。

原施工合同无效不当然导致折价补偿协议无效，
折价补偿协议存在亦不当然使原施工合同有效。

协议自身是否依法能够作为确定权利义务的依据，
仍须根据相应法律规范及证据审查。

民法典第793条第1款提供折价补偿基础。
民法典第465条第1款提供依法成立合同受保护的体系依据。

解释一第1条第2款涉及转包、违法分包合同无效，
第24条涉及数份施工合同均无效时的合同参照路径。

本模块不重做这些一般规则。

第12条协议路径未成立，不排除其他折价补偿依据。

## 四、法定枚举及共享动作

### 协议主体组合

| 原文词项 | 类型化表示 |
|---|---|
| 发包人和承包人 | `AgreementPath.bilateral` |
| 发包人、承包人与接受转包或者违法分包的单位或者个人 | `AgreementPath.tripartite` |

`pathModel` 声明主体组合名单，
`pathMapping` 逐项绑定原文，
`partyEvidence` 实际使用该名单并检查对应主体合意。

`AgreementPath` 为非动作类型。

### 第三方身份依据

| 原文词项 | 类型化表示 |
|---|---|
| 接受转包 | `RecipientKind.transferRecipient` |
| 违法分包 | `RecipientKind.unlawfulSubcontractRecipient` |

第二项结合完整条文理解为接受违法分包的主体，
不是实施违法分包的主体。

单位或者个人均包含在上述两类身份依据中。
本条未规定不同组织形式对应不同法律效果，
故不增设组织形式方面的独立限制。

`recipientKindModel`、`recipientKindMapping`、
`recipientFact` 及 `recipientEvidence`
形成实际类型化证据连接。

两类身份依据为析取关系。

### 法律动作

| 原文词项 | 专题表示 | 共享动作 |
|---|---|---|
| 达成协议 | `AgreementAction.concludeAgreement` | `conclude` |
| 主张按照该协议确定双方权利义务 | `AgreementAction.claimAgreement` | `request` |

`AgreementAction` 为法律动作类型。

`actionModel` 与 `actionMapping` 声明原文动作及映射，
`actionAdapter` 提供共享动作适配。

`actionFact` 和 `actionsEvidence` 实际使用动作名单，
分别核验达成协议与提出相应主张。

第二款参照第一款的主张动作，
其对象扩展为相应三方协议中的权利义务。

共享动作不表示法院已经支持请求。

## 五、事实、证据及法律效果

`Option Bool` 的含义：

| 值 | 含义 |
|---|---|
| `some true` | 已肯定认定 |
| `some false` | 已否定认定 |
| `none` | 尚未查明 |

已知反面事实与证据缺失分别处理。

必要条件的合取中，明确不成立优先于未知。
选择条件的析取中，明确成立优先于未知。

`sameCompensationAgreement` 要求当事人的意思表示
指向同一折价补偿协议且已经形成合意。

各主体的合意字段不限定必须本人亲笔签字，
不排除依法成立的其他意思表示方式或者代理行为。

三方协议缺少一方合意时，不自动改判为已经达成双方协议。
如另有独立双方协议，应另行输入相应事实核验。

`agreementLegallyUsable` 表示具体补偿协议是否
依法能够作为确定权利义务的依据。

该字段不是第12条另行明列的一项事实条件，
而是对“依法予以支持”的一般法律评价。

不要求当事人事先取得确认协议有效的生效裁判。

模型分别输出条文明示条件及依法支持条件，
避免一般法律评价覆盖原文条件是否满足的信息。

实际入口为 `compensationModel.expected`。

其返回值为：

    (时际适用, 第12条明示条件, 第12条依法支持条件)

| 返回值 | 含义 |
|---|---|
| `(some true, some true, some true)` | 本条依法支持条件成立 |
| `(some true, some true, none)` | 明示条件成立，协议法律评价尚未查明 |
| `(some true, some true, some false)` | 明示条件成立，但协议依法不能作为相应依据 |
| `(some true, some false, some false)` | 至少一项明示必要条件已查明不成立 |
| `(some true, none, none)` | 明示条件尚未查明，依法支持亦未确定 |
| `(some true, none, some false)` | 明示条件尚未查明，但存在已确认的法律障碍 |
| `(some false, none, none)` | 超出解释二时际适用范围 |
| `(none, none, none)` | 时际适用尚未查明 |

所有否定结果均限于本条协议路径，
不表示其他实体请求当然败诉。

本模型不推断具体金额、履行期限、连带责任、
第三人责任或者对案外人的法律效力。

## 六、场景、边界及定理导航

所有定理均位于
`CnLaw.Semantics.CompensationAgreement` 命名空间。

| 场景 | 法源 | 定理 |
|---|---|---|
| JG12-S1：双方协议完整明示条件 | 第12条第1款 | `art12p1_explicit_iff` |
| JG12-S1：双方主体合意 | 第12条第1款 | `bilateral_party_evidence` |
| JG12-S1：任一方提出主张 | 第12条第1款 | `bilateral_claim_iff` |
| JG12-S2：三方协议完整明示条件 | 第12条第2款 | `art12p2_explicit_iff` |
| JG12-S2：第三方两类身份 | 第12条第2款 | `recipient_qualification_iff` |
| JG12-S2：三方真实合意 | 第12条第2款 | `tripartite_party_evidence` |
| JG12-S2：任一协议当事人主张 | 第12条第2款 | `tripartite_claim_iff` |
| JG12-S2：缺少任意一方合意 | 第12条第2款 | `tripartite_missing_party_refutes` |
| JG12-S2：第三方合意尚未查明 | 第12条第2款 | `tripartite_unknown_recipient_assent` |
| 未提出相应主张 | 第12条 | `no_claim_refutes_special_path` |
| 原施工合同无效 | 第12条、民法典793条 | `construction_invalidity_required` |
| 工程质量合格 | 第12条 | `qualified_quality_required` |
| 明示条件与依法支持的区别 | 第12条、民法典465条 | `explicit_conditions_preserve_legal_review` |
| 依法支持完整条件 | 第12条 | `lawful_support_iff` |
| 协议法律评价未知 | 第12条 | `unknown_agreement_effect_not_support` |
| 有效受理日期 | 第23条 | `art23_valid_acceptance` |
| 非法受理日期 | 第23条 | `art23_invalid_acceptance` |
| 缺失受理日期 | 第23条 | `art23_missing_acceptance` |
| 时际适用完整条件 | 第23条 | `art23_scope_iff` |
| 非新受理一审 | 第23条 | `art23_not_new_first_instance` |
| 时际不适用不输出实体否定 | 第23条 | `outside_scope_no_merits` |
| 时际未知不输出实体判断 | 第23条 | `unknown_scope_no_merits` |
| 实际模型连接 | 第12条 | `bound_model_is_actual_assessment` |

## 七、非空反例

以下均为合成事实，不是司法裁判事实。

### JG12-S1

其余条件成立时：

| 变化条件 | 明示条件 | 依法支持条件 |
|---|---|---|
| 仅发包人提出相应主张 | 成立 | 成立 |
| 仅承包人提出相应主张 | 成立 | 成立 |
| 双方均未提出主张 | 不成立 | 不成立 |
| 一方未主张，另一方主张情况未知 | 未知 | 未知 |
| 原施工合同并非无效 | 不成立 | 不成立 |
| 工程质量不合格 | 不成立 | 不成立 |
| 工程质量未知 | 未知 | 未知 |
| 未达成同一补偿协议 | 不成立 | 不成立 |
| 补偿协议达成情况未知 | 未知 | 未知 |

### JG12-S2

其余条件成立时：

| 变化条件 | 明示条件 | 依法支持条件 |
|---|---|---|
| 第三方接受转包 | 成立 | 成立 |
| 第三方接受违法分包 | 成立 | 成立 |
| 两类身份依据均成立 | 成立 | 成立 |
| 缺发包人合意 | 不成立 | 不成立 |
| 缺承包人合意 | 不成立 | 不成立 |
| 缺第三方合意 | 不成立 | 不成立 |
| 第三方合意未知 | 未知 | 未知 |
| 第三方两类身份均不成立 | 不成立 | 不成立 |
| 第三方身份尚未查明 | 未知 | 未知 |
| 三方均未提出主张 | 不成立 | 不成立 |
| 仅第三方提出主张 | 成立 | 成立 |
| 已知缺少一方且另有缺证 | 不成立 | 不成立 |

### 补偿协议自身法律评价

原施工合同无效、工程质量合格且明示条件全部成立时：

| 协议法律评价 | 明示条件 | 依法支持条件 |
|---|---|---|
| 依法可作为确定权利义务依据 | 成立 | 成立 |
| 依法不可作为相应依据 | 成立 | 不成立 |
| 尚未查明 | 成立 | 未知 |

### 时际边界

| 新受理一审日期 | 时际适用 | 明示条件及依法支持 |
|---|---|---|
| 2026-06-29 | 不适用 | 不输出 |
| 2026-06-30 | 适用 | 继续判断 |
| 2026-07-01 | 适用 | 继续判断 |
| 未知日期 | 未知 | 不输出 |
| 2026-06-31 | 非法日期，保留未知 | 不输出 |
| 2026-02-29 | 非法日期，保留未知 | 不输出 |

日期直接使用共享 `Ymd.valid` 与 `Ymd.toDay`，
不自行定义日历或者用自然数日期绕过合法性核验。

## 八、官方案例及解释材料

- [最高法发布建设工程施工合同纠纷典型案例](https://www.court.gov.cn/zixun/xiangqing/504211.html)
- [最高法民一庭负责人就解释二答记者问](https://www.court.gov.cn/zixun/xiangqing/504201.html)

核对2026年6月29日同期发布的六个典型案例，
未发现直接验证第12条双方或三方折价补偿协议的案例。

其中涉及资质借用、固定总价比例、审计鉴定等事项的案例，
不能替代本条协议成立及相应主张的事实证明。

本模块不将合成场景冒充真实案例，
亦不主张已经完成全量裁判文书检索。

## 九、其他合理解释及中性复核问题

1. 第二款参照第一款时，施工合同无效及工程质量合格
   应具体对应哪一层合同、哪一部分施工工程？
   当前模型将对应关系留给个案事实认定。

2. 三方协议存在部分无效、部分撤销或者可分割履行时，
   第12条应如何确定其具体效力范围？
   当前模型针对具体被主张的协议依据，
   不自动扩张至协议全部条款。

3. 在原施工合同无效但工程质量尚待鉴定时，
   当事人对补偿争议达成的和解协议是否可能通过
   一般民事合同规则获得支持？
   本模型仅判断第12条特别路径，不排除其他依据。

4. 对“依法予以支持”，一种处理方式是只输出
   条文明示条件，另一种方式是纳入一般协议效力评价。
   当前模型保留两个结果层次，不以第二层否定第一层。

5. 第二款是否存在针对个别当事人权利义务的
   更细致诉讼主体限制？
   当前采用任一相关协议当事人提出主张的解释，
   具体请求范围、诉讼主体资格及第三人效力留待审查。

上述问题不是已经证成的立法缺陷，
不据此新增缺陷编号或者主张法律冲突。
