---

## 仓储物危及其他仓储物时的催告与紧急处置

### 一、法源及版本

- 法律：《中华人民共和国民法典》。
- 法律标识：`cn_03_001`。
- 核心条款：第913条。
- 相邻条款：第912、917、918条。
- 通过日期：2020年5月28日。
- 施行日期：2021年1月1日。
- 官方来源：
  https://www.court.gov.cn/zixun/xiangqing/233181.html
- 官方交叉核对：
  https://ipc.court.gov.cn/zh-cn/news/view-371.html
- 核对日期：2026年12月13日。

相关司法解释：

《最高人民法院关于适用〈中华人民共和国民法典〉
合同编通则若干问题的解释》，法释〔2023〕13号，
2023年12月4日公布，2023年12月5日起施行。

官方来源：
https://www.court.gov.cn/zixun/xiangqing/419382.html

该解释作为合同编一般规则的核对背景。
在已检索文本中未发现直接细化第913条紧急处置
条件的专门规定。不据此新增法定条件。

### 二、模块

- 文件：`CnLaw/Semantics/CivilCommercial/Contracts/WarehouseUrgency.lean`
- 导入路径：`CnLaw.Semantics.CivilCommercial.Contracts.WarehouseUrgency`
- 命名空间：`CnLaw.Semantics.WarehouseUrgency`

### 三、规范语义

第913条分别处理：

1. 保管人发现入库仓储物变质或者发生其他损坏，
   并危及其他仓储物的安全和正常保管时的催告义务。
2. 情况紧急时保管人采取必要处置的权限。
3. 实际紧急处置后的及时通知义务。

催告对象及通知对象为存货人或者仓单持有人。
不要求两者同时收到通知。

第912条的通知义务不以危及其他仓储物为前提。
一般通知、要求必要处置的催告和事后通知
分别建模，不互相自动替代。

紧急处置权限不以已经履行催告、
催告期限届满或者已经发生实际损失为条件。

紧急性并不使一切处置均获授权。
具体措施仍须满足必要性。

第917条赔偿责任及免责问题另行评价。
本模块仅以其第一句的正向赔偿构成作为
相邻规则独立性的辅助核验，不完整建模第917条。

### 四、定义映射

| Lean 定义 | 法源 | 语义 |
| --- | --- | --- |
| `eligible` | 第912、913条 | 存货人或仓单持有人 |
| `damageTrigger` | 第912、913条 | 发现入库仓储物变质或其他损坏 |
| `noticeDuty` | 第912条 | 一般通知义务 |
| `demandDuty` | 第913条第一句 | 危及其他仓储物时的催告义务 |
| `ordinaryDemandDuty` | 第913条解释备选 | 非紧急分支中的催告义务 |
| `emergencyPermission` | 第913条第二句 | 紧急且必要的处置权限 |
| `postDuty` | 第913条第二句但书 | 实际紧急处置后的通知义务，保护性解释 |
| `authorizedPostDuty` | 第913条解释备选 | 仅合法授权处置触发该项通知义务 |
| `properDemand` | 第913条第一句 | 向适格对象要求必要处置 |
| `properNotice` | 第912条 | 及时向适格对象通知损坏情况 |
| `properPost` | 第913条第二句但书 | 事后及时向适格对象通知有关情况 |
| `positiveGround917` | 第917条第一句 | 储存期内保管不善致毁损、灭失的正向构成 |

**法源绑定（结构返修）**：`sourceArt912`、`sourceArt913`、`sourceArt917`
分别定位 `cn_03_001` 的第912、913、917条第1款，引用该款完整原文。
版别键为 `2020-05-28`（语料元数据 `enacted_date` 与 `amended_date` 均为该日），
与 `2021-01-01` 施行日区分；
依据固定基线 `corpus/manifest.json`、`corpus/civil_code_contracts.md`，
并与中央网信办公布的民法典全文交叉核对：
https://www.cac.gov.cn/2020-06/01/c_15925617772683192.htm 。

| 原定义 | 实际 `LegalModel` 绑定 | 主要法源及解释方法 |
| --- | --- | --- |
| `eligible` | `eligibleBinding` | 913条，文义；912条为配套条文 |
| `damageTrigger` | `damageTriggerBinding` | 912条，文义；913条为配套条文 |
| `noticeDuty` / `properNotice` | `noticeDutyBinding` / `properNoticeBinding` | 912条，文义 |
| `demandDuty` / `properDemand` | `demandDutyBinding` / `properDemandBinding` | 913条，文义 |
| `ordinaryDemandDuty` | `ordinaryDemandDutyBinding` | 913条，体系，待复核 |
| `emergencyPermission` | `emergencyPermissionBinding` | 913条，文义 |
| `postDuty` | `postDutyBinding` | 913条，目的，待复核 |
| `authorizedPostDuty` | `authorizedPostDutyBinding` | 913条，体系，待复核 |
| `properPost` | `properPostBinding` | 913条，文义 |
| `positiveGround917` | `positiveGround917Binding` | 917条，文义，仅第一句正向构成 |
| `demandCandidate` / `ordinaryDemandCandidate` | `demandCandidateBinding` / `ordinaryDemandCandidateBinding` | 913条，对应规则解释 |
| `postCandidate` / `authorizedPostCandidate` | `postCandidateBinding` / `authorizedPostCandidateBinding` | 913条，对应规则解释 |

`recipientBinding` / `recipientMapping` 将“存货人”“仓单持有人”绑定至实际明列对象；
`postTimingBinding` / `postTimingMapping` 将“事后应当将该情况及时通知”绑定至事后及时类别。
无对象、其他对象、未通知、事前及迟延均保留为非明列的对照输入；
`emergencyWitness` 是具体反例事实而非法律判断。原18项公开定理及私有见证证明不变，
命题使用被实际绑定的规则；四个候选的比较域、规则和 `unverified` 状态均不变。
新增匿名回归直接使用绑定的实际值，验证对象枚举、通知时间枚举、非紧急催告、
紧急处置与事后通知、迟延通知，以及两种解释分歧。

### 五、全部定理映射

以下定理均位于命名空间
`CnLaw.Semantics.WarehouseUrgency`。

| 定理 | 条款 | 核验内容 |
| --- | --- | --- |
| `art913_rules` | 第913条 | 催告、紧急权限及事后通知分别适用 |
| `damage_kind_boundary` | 第912、913条 | 变质与其他损坏为替代条件；两者均无时不触发 |
| `admission_discovery_boundary` | 第913条 | 未入库或未发现时不触发本条催告规则 |
| `no_danger_only_notice` | 第912、913条 | 无其他仓储物危险时仍可能负一般通知义务 |
| `danger_boundary` | 第912、913条 | 单独改变危险条件不改变一般通知义务 |
| `urgency_boundary` | 第913条 | 单独改变紧急性改变权限，并展示催告解释边界 |
| `necessity_boundary` | 第913条 | 必要性限制权限；保留两种事后通知解释差异 |
| `action_boundary` | 第913条 | 有处置权限不等于已实际处置 |
| `permission_without_prior_demand` | 第913条 | 未催告不当然阻却紧急必要处置权限 |
| `demand_recipient_content_boundary` | 第913条 | 两类适格对象及催告内容边界 |
| `ordinary_notice_boundary` | 第912条 | 一般通知的对象和及时性独立核验 |
| `post_timing_boundary` | 第913条 | 事前、事后及时、事后迟延及未通知边界 |
| `post_recipient_content_boundary` | 第913条 | 事后通知的适格对象及内容 |
| `notice_not_post` | 第912、913条 | 合规的一般通知不能自动替代事后通知 |
| `compensation_independent` | 第913、917条 | 相同紧急处置权限可对应不同赔偿构成 |
| `demand_disagreement` | 第913条 | 紧急且措施必要时，两种催告解释分歧 |
| `post_disagreement` | 第913条 | 紧急且实际采取非必要措施时，两种事后通知解释分歧 |
| `candidates_not_current` | 第913条 | 四个解释候选均未进入现行规则集 |

### 六、边界及反例

- 发现变质，但未危及其他仓储物：
  第912条仍适用，第913条权限不因此产生。
- 存在危险，但情况并不紧急：
  催告义务存在，不产生本条紧急处置权限。
- 情况紧急，但具体处置并非必要：
  不产生对该措施的第913条授权。
- 有紧急处置权限，但尚未实施：
  不触发基于实际处置的事后通知义务。
- 已实施紧急必要处置，但此前没有催告：
  不因此否定紧急处置权限。
- 已作一般通知，但没有事后通知：
  不视为当然完成第913条事后通知义务。
- 通知不适格对象，或通知未说明有关情况：
  不满足本模型的事后通知条件。
- 即使紧急处置获得授权，仍可能存在此前
  保管不善造成损害的独立赔偿事由。

### 七、解释分歧及裁量边界

第一项解释分歧：

第913条第一句的催告义务是否在紧急情况下
仍形式上存在，或者在紧急分支中由直接处置
及事后通知程序替代？

`demandDuty` 保留第一句的规范触发条件，
`ordinaryDemandDuty` 展示程序替代解释。

两种解释均不将先行催告或等待答复设为
紧急处置权限的必要条件。

第二项解释分歧：

实际紧急处置超出必要范围时，
第913条但书的通知义务是否仍然存在？

`postDuty` 采取保护性解释，不因措施未经授权
而消除事后通知义务。

`authorizedPostDuty` 保留较窄解释。
后者不意味着其他法源下不存在通知义务。

两项分歧均提交法学复核，不定性为立法缺陷。

法学复核队列（第913条）。在 `CnLaw.Kernel.Interpretation` 中，
四个候选共用 `damageTrigger` 比较域。保管人发现已入库货物
变质并危及其他仓储物，情况紧急且已处置。措施必要时，
`demandCandidate` 仍要求催告，`ordinaryDemandCandidate` 不要求。
改为非必要措施，`postCandidate` 仍要求事后通知，
`authorizedPostCandidate` 不从该但书推出此义务。
两组 `DisagreeOn` 各自在相同事实下比较同一项义务。
四个候选均为 `unverified`，不得据此宣称任何解释已获有权确认。

### 八、建模限制

危险、紧急性、必要性、及时性、通知内容及
因果关系属于外部事实认定或法律评价。

`threatensOtherStorage` 表示对法定整体危险标准
的评价，不把安全和正常保管机械拆成两个
必须分别造成实际损害的事实条件。

`PostTiming` 只区分是否在处置之后以及是否及时，
不虚构固定小时数、自然日数或宽限期限。

相同时间记录能否证明先后顺序，留待证据认定。

未记录合规通知不等于已经逾期或成立违约。
本模块不直接作出违约责任认定。

无金额计算，无赔偿比例，无费用分摊。
不涉及处分所有权、危险物品监管或紧急避险的
完整责任规则，也不排除其他法律授权。
