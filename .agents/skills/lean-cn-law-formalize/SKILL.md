---
name: lean-cn-law-formalize
description: "Autonomous roadmap delivery for lean-cn-law. Choose an unblocked batch, implement and verify Lean models, counterexamples, calibration, tooling or regression tests. Works with no contributor prerequisites."
---

# 按路线图自主推进一个专题

## 一、先找能验收的增量

执行[入口的查重步骤](../lean-cn-law-start/SKILL.md)。已有选题就深入该题。没有指定时，自行比较至少两个可行方向，按**能解决的实际问题、可惠及的同类任务、证据能否复验、与现有工作的重叠**选一项。简述选择、受影响范围和验收例，随即动手。用户时间有限，先做最小的完整验证，再把方法推广到同一专题。

- 从[路线图](../../../docs/ROADMAP.md)未完成项出发。结合看板与原帖回复定位一批尚未解决的例外、同类反例或共用工具的缺口。看板只有复核总入口时也能从实际争议反推工程任务。
- **全国法律专题合批**。运行 `python scripts/semantic_coverage.py --uncovered`，可追加 `--department Economic` 等部门过滤。先核实是否有未登记成果。按完整法律问题组织批次，优先可复核的空缺、例外和跨法衔接，兼顾已有模型的修正。同一法律只计一次，禁止为增加部数拆单。
- **有证明的候选**先读原定理，改变一个争议前提，检验正例、边界和反例。**只有法学问题的候选**先查依据，可计算的部分建模，保留尚须人判断的分歧。查多个来源合并的旧 ID、[复核意见](../../../reports/national_300_semantic_audit/review-ledger.md)、关联 PR 和现有模块，避免重证。
- **收到法学纠偏**先复现旧反例，固定能区分两种前提的最小场景和应保持不变的正例。若错误来自共同的抽取规则或生成器，追到上游修复，重跑同类题，逐批回传受影响编号、前后差异和未决问题给[复核者](../lean-cn-law-legal-review/SKILL.md)。跨法推广要先核对各自的法定作用域。
- **工程任务**直接走实现与核验。先复现失败，找出同类输入，修改共用脚本并补正反例测试。给出修复前后同输入的结果、覆盖范围和剩余异常。**只读会话**也要用手头数据做一次实际核对，直接逐项核对并交付带证据的差异和检验用例。若材料包含看板，数出可见样本和各状态，列明每个编号的处理依据。
- 沿用现有模块、生成器和映射分片。按章或专题合批，独立缺陷与定向修复可单独提交。跨越多个独立子系统时先交付可复用且能独立核验的部分，说明下一批怎样接续。
- 有认领授权和权限时按[开发指南](../../../docs/developer-guide.md)查重、复用并回读 Project #1 卡片。发布前再查一遍变化，避免抢占他人任务。无写权限时本地完成并附可粘贴的交接说明。

## 二、建模与证明四大铁律（零妥协）

### 1. 反隐藏冲突铁律（The No-Hiding Rule）
在对法条进行正面形式化建模时，如果发现**边界真空、算术断崖、罚则轻重倒挂、表决或程序死锁、跨法条号错位、失效引用、或多重合法解释分歧**：
- **严禁静默绕过！** 绝对禁止通过擅自补加原文不存在的前置假设、偷偷收窄输入域、裁剪边界分支或弱化定理结论来“让一个看似干净的正面证明勉强通过”。
- **必须如实显性化并证明冲突**：
  1. 忠实按法定原文建立可执行规则（若存在多种合法法学解释，使用 [`CnLaw/Kernel/Interpretation.lean`](../../../CnLaw/Kernel/Interpretation.lean) 将各候选解释分支与法源依据并列建模）；
  2. 编写**实质、非平凡的反例或分歧定理**（严禁 `True`、`1 = 1` 或在假设中循环预设矛盾的假证明），用纯内核严格证出该边界真空、倒挂或解释分歧；
  3. 同步登记入缺陷复核账本（`SEMANTIC_FAULTS` / 分片映射 / 对应 `legal-review` 队列），并可另附经全称证明消除瑕疵的候选修法补丁定理，交由法学复核者定性（`legislativeDefect` / `interpretiveGap` / `constructiveLeave`）。

### 2. 法律术语相对性（Legal Term Relativity — 致谢社区成员余昊迪洞察）
同一中文法律术语（例如「善意」「占有」「亲属」「近亲属」「重大损失」「经营者」「行政行为」「内水」「船舶」等）在不同部门法、不同法律甚至同一法典的不同编章中往往具有不同外延与构成要件（亦可参考 `python scripts/extract_definitions.py` 检出的跨法同名异义候选）：
- **按法、按条限定作用域**：除非制定法明文规定转致适用另一部法律的定义，**严禁将异义术语强行抽象为单一全局共享类型或全局谓词**；应将定义限定在所属法律与专题命名空间下（如区分物权法上的善意与票据法上的善意），并在映射文档注明定义条文与版本锚点。
- **共享原语的边界**：仅将真正与具体法律无关的通用原语（精确金额、正分母有理数、公历期间、效力时间窗、层级权限、多解释框架）放入 `CnLaw/Kernel/` 或 `CnLaw/Semantics/Shared/`。

### 法源—解释—模型关联（适用于新建或迁移的实质法律模型）

本节是作者实际操作规范；[开发指南](../../../docs/developer-guide.md#法源解释与模型关联)解释总体架构。

#### A. 先区分对象，再选择模型所在层

| 对象 | 作者操作 |
|---|---|
| 具体法条中的主体、权利义务、许可禁止、数额期限、权限、条件及例外 | 建立所属法律专题的模型，以 `@[legal_model]` 标记实质定义及其直接 `LegalModel` 关联 |
| 法条列举的表示类型、分类与有实质法律含义的辅助函数 | 同样纳入解释关联；例如法定主体的枚举、期限类别或例外分支。不得因辅助函数名或返回类型而逃避绑定 |
| 可跨法调用的法律概念模型，如数值比较、开放列举、期限计算 | 先查 Kernel/Shared 现有组件，复用或证明适配等价；具体哪条法律采用该概念及其范围，留在对应专题绑定 |
| 纯算术、通用数据结构、证明工具、仅存原文的参考文件 | 不虚构某一法条或解释来提高覆盖率 |
| 反事实、修法草案、合成事实或竞争性解释 | 显式标明研究性质、适用域与依据；不能冒充现行规则或正面法定结论 |

普通 Semantics 不 import `CnLawNational.N`、`CnLawNormVerify`、生成核验入口或审核夹具，不直接操作抽取字段。依赖只在独立核验层汇合。Kernel 只收与具体法律、版本无关的可复用结构。

#### B. 法源声明：身份、版本、条款、原文均须可核验

1. 核对官方法名、文本版本、条/款/项位置、施行时间及逐字原文。已有正式编号使用 `LawSource.LawIdentity.registered`；未登记来源使用 `.pending customKey officialTitle`，键由作者明示，同时保留法名、具体版本、位置和引句。即使只有一个候选，也不能自动把自定义键当作确认编号。
2. `LawSource.SourceText` 由 `provision` 和 `quotation` 组成；版本日依来源元数据确定，不把公布日、修正日、施行日一概混同。条款路径使用仓库定位口径；同一款包含多项时以真实定位及原文区分，不能凭抽取序号识别条文。 普通条号直接写 `96`（或 `ArticleId.ordinary 96`），增设号写 `(.inserted 17 1)`，民航点号写 `(.dotted 91 "03")`，无编号正文使用 `ArticleId.body`。保留点后全部字符，前条按版内正文顺序。新增或修改 Semantics 禁止旧 `⟨96, 0⟩`、`⟨17, 1⟩` 及已弃用的 `ArticleKey` 接口；现有旧双字段仅为存量编译兼容。
3. 法源默认随解释及模型绑定就近内联；确需同文件复用时可取既有模型的 `reading.source` 或精确辅助法源；直接和版本化模型均不得把引用原文算作复用法律判断。仅在确需独立登记完整结构单元（例如尚未建模的原文或独立沿革端点）时使用 `@[legal_source]`。节录只应当在模型内联并明确位置，不独立注册。其他专题引用在使用处明确法源，不以裸法源跨文件复用。
4. 不同版条号或内容变化时，分别保留各版原文及定位，必要时关联修正案。若模式相同应共用计算而非复制模型；类型全集不等于每版实际适用范围。历史正文或修正案重构不能冒充该版本真实结构化 Norm。
5. 无 Norm 或登记未完成是待核验状态，不阻止依法先建模。不要编造编号、日期、引句或假的快照以取得通过。 新增／修改专题直接引用外文件的裸 `legal_source` 由增量门禁阻断；单次本地使用的命名法源提示内联复核，不能把无 Norm 或纯法源文件当作法律错误。 带印刷项号的引用应定位到已核对的款.项（如 `1.9`），不以整款冒充某项。门禁独立读取已审核版别与骨架的实际结构路径；抽取仅在父款保存记录时，由 NormVerify 按明确编号及引文核对，不从抽取顺序推断。若已有独立固定全文及匹配的结构证据，门禁拒绝独立法源的节录或错误引文；全文缺证只提示。模型内联的真实节录不因此冒充完整条款或一致结论。

##### 版本建模与修正沿革（Edition）

- **先查已有版本设施。** 复用 `CnLaw/Kernel/Edition.lean` 以及该法已有的 `Editions.lean`（若有）；具体法律统一维护版本身份。独立颁行、修正后的版别和仅有修正案的资料分别记账。一个版别构造子存在，不表示有完整正文、已固定摘要或已有真实 Norm；未取得证据时保留缺口，禁止套用现行版或伪造摘要。
- **统一时间与文本身份。** `Edition.Version` 记录法律标识、正文 `corpusId`、已核实 `sha256`、`firstDay` 与可选 `ending`（终止日及理由）。从正式版本来源核对公布/通过日、施行日、废止或替代日，勿将三者混用；没有经核实正文不造 `Version`。按日调用 `Edition.lookup`；只有 `.unique v` 才能确定记录中的生效文本，`.unknownInstrument`、`.outsideRecordedPeriods`、`.conflictingVersions` 保持未决。选出版别不等同个案适用，溯及力和过渡条款单独绑定。
- **专题共享模型，不复制版本类型。** 同一法律模式使用由实际规则绑定派生的 `Edition.Selection` 限定输入；公式、权限或条件模式不变时调用同一个函数，变化部分通过版别参数选择确有法源支持的值或分支。每个版别的 `LawSource.SourceText` / Reading / LegalModel 仍关联实际版别条款；同一条号跨版不代表同一内容，类型全集也不等于某版的法定范围。例如宪法第98条共用 `termYears` 与 `fiveYearDistricts`，各版 `termReading` 分别指向实际原文，1993版的五年范围变化不复制整个函数。
- **沿革不靠条号猜测。** `Version.position` 使用固定正文摘要、条号及结构路径构造 `TextPosition`。通过 `Edition.Event` 记录制定、修正、法典化、废止或失效的依据、决定日及生效日，`Change.before/after` 表示明确证实的移位、合并、拆分、新增及删除。用 `successors?` / `origins?` 区分未登记（`none`）与经明确登记的空前身/后继（`some []`）。不要把没有记录的条文称为废止或新增。
- **跨法整合与法典化。** 同一事件可关联来自不同法律、行政法规的多个旧条文；`oldEditions` 只记已明确终止的版别，仍有效但提供源条文的其他规范放 `sourceEditions`，新文本放 `newEditions`。援引、吸收、替代与废止效力是独立证据，不能由文字相似推导。
- **验证有限必要的版本差异。** 有实质变动时优先验证适用边界（生效前日/当天、终止日）、旧版同号错引、实际新增或移位及缺少证据，而不是为每个版别重复已有通用负例。历史正文/修正案对照和真实历史 Norm 对照分别记账；版本身份或源引句一致不等于已审核模型解释。

#### C. 每项法律模型要经解释层关联

使用 `CnLaw.Kernel.LegalModel.Attributes`，以直接 `@[legal_model] def … : LegalModel α`（或 `LegalModel.mk`）把实际模型值与 `Interpretation.Reading LawSource.SourceText` 关联。不得只在注释写条号、单独登记无关期望值或使用已经移除的旧绑定包装/属性；实质类型和辅助判断应被直接关联所引用。

- `source` 是主法原文；`methods` 是实际采用的文义、体系、历史等方法；`conclusion` 写明从原文得到的具体读法；`scopeNote` 写明适用域及不能推出的判断。普通文义也需说明为何如此表达，不写空标签。
- `supporting` 使用 `.relatedProvision`、`.companionNorm`、`.authoritativeInterpretation` 或 `.historicalText` 区分证据用途，并说明其版本与适用范围；出现一条配套法不等于其可在个案适用。
- `assumptions` 明示建模约定（如有限类型表示、日期计数约定）；`externalFacts` 明示资格、实际日期、授权、抵触等需从外部核定的输入。不要把建模假设或外部事实写成法条明文。
- `Reading` 是溯源说明，不是有权解释或法律审核结论。确有竞争读法时复用 `Interpretation.Candidate` 与 `InterpretiveAuthority` 表达依据、适用范围及采纳状态；没有真实证据不要制造法学争议。共同事实下不同已支持读法可以得出不同结果，未知优先规则不能自动选择。
- 具体机关使用法源专题已绑定的 `OrgId`，机关类别使用 `OrgType`；`@[legal_model, legal_organization]` 的 `Organization.IdentityNames` 声明原文名称及有依据别称。专题枚举映射引用既有登记的机关名称时，直接用 `OrgRef` 或用 `@[legal_model, legal_organization_use]` 的 `OrganizationReferences` 显式投影，不另造机构键。确有同名不同机关时以 `IdentityDistinction` 另绑定具体区别法源供审核。共用后缀的原文名称可显式登记 `composedNames`，不把 孤立动词当机关名称。主法源确实以机关为主体才设置 `sourceSubject := true` 请求独立主体名称对照。内核不列举具体法制的区划类型、具名机关或权限；行政区划与组织类别从宪法、组织法等专题复用，具体机关身份须查地域与时态档案，类别与实际存在及职权分离。解释授权显式传入适用的 `CompetencePolicy`。
- 对事实判断复用 `Organization.FactStatus` 等既有类型，按协议保留未定；不存在证据不等于法律条件已经否定，也不等于该条件成立。需要外部裁量的开放概念不能仅凭数值最低线确定化。

以下为宪法第96条第二款的**绑定写法示例**，使用专题已有的 `constitutionFamily`、`Organ`、`Level` 和实际计算 `requiresStandingCommittee`。不另建法源常量，不复制已有模型；完整实现在对应专题：

```lean
@[legal_model] def settingRequirement : LegalModel (Organ → Option Level → FactStatus) :=
  ⟨{ source := constitutionFamily.source .amended2018 96 "2"
                 "县级以上的地方各级人民代表大会设立常务委员会。"
     methods := [.literal]
     conclusion := "县级以上包含县级。"
     scopeNote := "仅地方人大；不判断现实机构是否已成立。"
     externalFacts := ["已核定主体及其实际层级。"] },
   requiresStandingCommittee⟩
```

核验至少区分县级端点、低于县级、未知层级及错误主体。已关联法源不等于独立对照通过；不要写常量判断、空解释或重复期望代替实际计算。

明列范围若以直接 `LegalModel (List α)` 表达，须在同一专题以 `@[legal_model]` 声明 `LegalModel.EnumerationMapping <该模型声明>`。原文词组可对应一项或多项类型化对象；非空、词组不重复、展开后与实际明列集合完全相同均由 Lean 证明，架构核验另检查词组出现在该版引句中（同法同版且已列入解释依据的子款也可提供词项）。缺映射、错模型/版别、漏项、重复或多项均不能通过；未知表达、开放兜底及同义词不靠虚构词项补齐。不同版本共用词组时可复用表，但各版本关联及覆盖证明独立。函数或复合规则中的明列项仍须明确建模成可核对的明列范围，不能借包装隐藏；自动检查直接 list 模型及非递归、无类型参数及索引的 `@[legal_model] inductive` 和有限构造子类别（含带载荷的和类型，不含纯记录）：每一构造子须在至少一个明确版别的明列映射中出现；带载荷的构造子须明确列出该条适用的实际参数值，不从一个样本推断所有参数合法。组合明列须映射完整值（例如职务与人数配对），门禁从实际组合值识别嵌套构造子，不另建相互独立的投影名单掩盖错误配对；纯范围外/技术状态构造子以 `@[legal_auxiliary "理由"]` 明确分类，不得同时作为原文明列值。各版允许为类型全集的不同子集。对于明列对照，专题可声明纯 `EnumerationProjection`，生成核验从模型关联自动发现并装配真实抽取，专题不直接操作 Norm 字段；不声称从任意程序推断全部法律列举。

有限法律枚举类型须显式选择 `@[legal_action]`（动作）或 `@[legal_non_action]`（主体、客体、条件等非动作），与 `@[legal_model]` 配合；不得以名称或中文关键字推断。动作类型复用 `CnLaw.Semantics.Shared.ActionVocabulary.Action`，或在本专题以完整法源与解释绑定唯一的 `LegalModel (本地动作类型 → List Shared.ActionVocabulary.Action)` 适配器；已映射的法定构造子不得返回空动作，且每个被适配明列的精确法源（含版本、条款和引句）须在适配器主法源或明确支持依据中出现。共享词汇可按需新增跨专题抽象动作，但不固定具体权限或全仓词义：本条的“决定批准”保留决定与批准两个成分，主体、对象、条件、法律效果和版本仍由本条解释约束。真实对照的词项表由专题绑定提供，不由脚本猜词。新增/修改 Semantics 中角色遗漏、共享适配器遗漏或已映射值为空均阻断；未修改旧文件仅建议迁移。角色分类和解释忠实性仍需人工审阅。

**有限必要的回归。** `@[legal_model]` 仅标记有法源—解释绑定的实质规则、法律对象及其语义映射。反例、合成数据、测试专用解码不是法律规则：纯模型回归用匿名 `example`（夹具就地用 `let`），不标法律属性。`legal_auxiliary` 仅用于确有复用或模型计算意义的非法律判断辅助定义。只有需注入真实 Norm 的 `EnumerationProjection` 描述用专用 `@[norm_projection]` 并指向同专题确切完整模型，由生成器发现；测试描述内的引用不能替代实质模型的法源与解释绑定。通用缺映射、漏项、等价换序、组合属性错配、缺证等测试在通用工具复用；只有存在独特的法定条件、版本差异或误读风险才增加专题反例，不机械要求每文件重复所有负控，不虚构原文词形凑回归。

定理是模型性质的证明，不等于法学解释已经获得确认。公开或私有手写定理的命题须直接依赖已经关联法源与解释的实质模型；纯数学辅助定理可用 `@[legal_auxiliary "具体理由"]` 分类。不要只在证明过程引用无关模型来制造追溯，不得用定理夹带新的无绑定法律判断；新增实质判断先声明 LegalModel 再证明。匿名 example 仍用于回归，不需要重复抄录法源。全量公理审计继续执行。

#### C.1 版本、效力规范和条文变迁

- 普通实质模型通过各自法源引用已核对的版别；一部法律可用专题 `Editions.lean` 作为公共入口，跨法典化专题可以汇集多个法律的版别，但不得合并法律身份。已有统一版别家族时使用内核 `family.source .edition article paragraph quotation`；直接构造定位时使用 `Provision.fromFamily`。不重复编写法律 ID 或版别键。未登记家族的明确版别引用才使用 `SourceText.inEdition`。不得将未确认的旧版默认为最新版，也不得把公布日当施行日。
- 统一使用 `Kernel.TemporalValidity`、`Edition` 和 `CorpusPosition.resolveAt`；普通条款继承所属版别的效力，不为每个文件新建施行常量或选择器。具体明示施行、分批施行、废止、部分废止等规范通过 `@[legal_model, legal_validity_event]` 和 `LegalModel.validity reading <生成的登记对象> rfl` 关联。本接口从登记对象取实际效力值，不再接受作者另写一份日期判断。已登记且为单纯效力的法条使用其他模型类型、错版、缺属性、手写相同效力值但绕过登记入口均是增量门禁错误。尚未核对历史版别或新法源需显式登记/待核验；不要为没有效力内容的普通条文机械补标签。 门禁也从固定语料反向发现完整自指施行句且校验版别元数据；不凭作者引文或 Norm 单独判断。日期或作用域冲突、历史留存原施行日、复杂未支持表达应提示待核，不强行套用简单整法施行。
- 同一规范文件只声明一次版别类型及 `@[legal_edition_family]` 的 `Edition.Family`。简短的法律、法规、决定等可在同一 Semantics 文件开头登记；跨多个专题时提取为共享 `Editions.lean` 或其他唯一所有者。专题由实际规则绑定派生 `Edition.Selection`，不另写版别名单。历史背景、辅助法源、仅登记的版本不算已建模；`expectedAtEdition?` 的外层 none 是无唯一绑定，不同于 some none 的模型值。不独立重复定义同法版本类型、键或文本效力窗口。 版本类型经该 Family 自动关联，不再同时标为辅助；内核已提供 `Family.pinnedText`、`Family.textAt`、`Family.identityAt` 和 `Edition.select`；家族仅登记精确版别的正文证据，不再重复编写查询、ScopedEdition 或通用回归。窗口缺证返回 `incompleteEvidence`，不等于未生效。各模型直接引用家族版别，缺失历史登记不得猜最新版。普通期限、合同生效和个案过渡适用不归版别身份；未分类旧选择器仅提示，新增/修改已确定的结构错误阻断。
- 同一法律问题多版共用计算时，使用 `@[legal_versioned_model] def 模型名 := LegalModel.Versioned.fromEditions 家族 公共函数 [.at .版别 条号 款 原文 解释函数 参数, ...]`；参数可为结构、枚举或函数输入，公共函数内部允许多层分支，不为各版重写算法。各案例由 Lean 属性自动形成 `LegalModel` 投影并被 NormVerify 发现，不另外手写每版绑定。经核对同文、同解释及同参数的多个版别使用 `.retained [.旧版, .保留版] 条号 款 原文 解释函数 参数`，仍逐版生成并核引，不将尚无证据的后续版自动视为保留。删除或改写条文只证明明示依据变化；机关撤销、特定职权转移和其他职权承继必须分别有法源与解释，不由后版沉默推定。附加 `(lineage := [已登记的 ReviewedProvisionChange, ...])` 就近关联条文级继承；前后各自为多端点，允许跨法律、已废止版本、移动、拆分、合并和由精确端点连通的多跳沿革。单组主法源若变更条款定位，须有登记的沿革链支撑。沿革必须触及本模型的具体法源并来自已核对登记，缺失记录不等于无继承，也不决定个案适用。只关联同一法律问题的实际规则，不把沿革来源或其他规则当作可调用版本。 新增／修改文件的实质模型若以已登记版别类型或可确定的多版 Edition.Selection 为输入，必须依赖同版别家族的统一版本化登记，且模型值依赖图实际调用统一规则选择接口（仅引用版别范围或固定案例不足）；单版有限输入、只返回版别的日期查询、历史辅助引文不因此成为跨版规则。不从未知动态范围、定义名称或相同条号猜测规则同一性。
- 公共 `Editions` 只维护整法版别、名称和统一效力证据；专题选版从具体模型绑定派生。具体条文增删、拆分、解释及变迁模型放在对应专题，不集中修改 `Editions`。生成的 EditionHistory 复用已有事件登记并提供 `reviewedChangesFrom` / `reviewedChangesTo` 精确位置查询。`Family` 关联各版的名称及明确版本键；名称相同不能推出版本相同，缺键或未核对别名保持待定。
- 具体过渡适用、起算事件、个案事实仍在本专题结合法源解释，不等同于文本效力。`Edition.Change.before/after` 是条文级多对多关系，各项为精确版别及结构位置；一次事件可包含多组变化。不能把条号相同当作继承，也不能将跨法供源当作废止。变迁关系须独立核对；尚未登记与明确添加/删除（空列表）区别保存。 使用 `@[legal_model, legal_provision_change]`、`LegalModel.provisionChange` 和由 `edition_events.json` 生成的确切变化组。选择主要端点索引，其余前后原文自动关联；不重复维护变化列表，不把沿革登记视为内容或效果等价。当前支持全文与款的原文绑定，较深路径待核。
- `DatedReference` 的旧 Kernel 导入已标记 deprecated；新增/修改文件不得直接导入弃用模块或调用弃用声明。未修改旧文件仅迁移诊断。#2001 的旧架构过渡白名单只豁免原有诊断；新增效力/版别及弃用接口检查在增量 PR 中独立严格，库存盘点仍为建议性。CI 检查已编译依赖和独立登记对象，不按名字或“施行”字样猜测；尚未登记的效力锚和混合条文中的逐一法律判断仍需人工审阅，不能宣称可自动阻止所有任意 Lean 程序的逻辑绕过。

#### C.2 公共主题、限定语与任职

优先复用 `Shared.PublicAffairs`、`Shared.QuantityCriteria`、`Shared.Relations`、`Shared.ActionManners` 及 `Kernel.OfficeHolding`。事业主题相同不意味着权限或外延相同；大量、适当等开放数量不能自行指定阈值。记录限定修饰的对象及实际组合含义，互相关系核验双方，不把词项覆盖当作含义完整。具体职位从法源模型引用，实际任职、日期及行为授权分别核定。未决标准或事实交由法律形式化忠实度审阅，区别于法律漏洞筛查。只保留能检出实质错误的必要一般性质或回归，不按每个模型机械复制固定负例；详见开发指南的公共概念和诊断处理章节。

#### D. 文件组织和中文注释

- 文件头写明正式法名、版别、已建模条款、阅读导航、共用计算口径及模型边界；不在文件头集中登记所有法源。
- 按条款或同一法律问题组织类型、模型、首次使用处的法源及解释绑定、性质定理与回归。跨版同模式就近保留版本差异及各自锚点；共享定义在首次使用处附近，后续引用。
- 类型与构造子解释其法律含义和外延；模型参数说明单位、分母、起算事件、事实条件、适用主体及未知状态；解释记录说明为什么这样理解而不是复述原文；定理与反例说明证明了什么、不能推出什么。
- 注释要充分可读但不凑行数，不能改写引文。中文为主，双语映射按既有仓库规范同步。具体模型不能仅靠阅读注释获得其法定条件，重要条件应真实参与类型化判断及证明。

普通法律模型不得导入 `CnLawNormVerify`；工程 Lean 驱动置于其下的显式工具模块（根入口不导入），Python 入口按 generation、verification、reporting 组织。历史 scripts 下 Lean 文件只允许删除式迁移，不新增或改写。

#### E. 独立 Norm–Semantics 对照验收

作者提供真实模型和版本化解释；审核方才在现有核验层把实际 Norm 投影为可比较的类型化事实。先确认唯一适用的实际快照及精确原文，再独立从证据推导期望，与模型的同一输入比较。保持查找结果、结构字段覆盖、引句覆盖、语义结果及法学审查状态分离。仅凭版本、名称、字符、字段总数或把两侧都调用同一个计算，均不是独立一致性证据。

| 类别 | 必须核对的方面及独立负例（适用时） |
|---|---|
| 法源、版本、引用与支持依据 | 法源存在、定位、逐字引句、版本、支持本判断的实际依据分别核验。错版真实同项引句、错引用或缺支持不得通过；无历史 Norm 如实记待核验 |
| 条件、例外与逻辑 | 合取/析取改变、等价换序或重组、漏/加条件、例外与否定及其作用域。改变条件的输入本身而非只比常量；引句保留但缺结构字段记为部分 |
| 明列与开放列举 | 完整元素范围、换序/等价分段、遗漏、额外、重复。明确兜底需要何种依据；不能因“等”字自动认定开放，更不能从兜底自动取得权限 |
| 主体、职权与授权 | 谁提名、谁决定、谁撤销；同机关不同权限，作用范围、时间、地域、授权法源及程序条件。相同名称不意味着具有授权，缺授权不是冲突 |
| 数量、单位与期间 | 开闭边界、单位/分母/计数基准、起算事件、日历月、自然/工作日及顺延；使用既有精确运算及日历组件。同数异单位或异触发不是等价 |
| 法律效果与跨法术语 | 权利、义务、许可、禁止、豁免及效力分开；不负义务不等于禁止。同名异义、同义异名、配套定义的版别/适用范围须有证据 |
| 解释与未决事实 | 原文开放用语、支持不足的确定化、不同已支持读法、授权优先与缺证；分别明确事实未核定、解释未核验及真实竞争依据，合成冲突不得写为真实有权解释冲突 |

对有实质歧义的表达、跨法术语、权责分配和机构沿革，主动记录可行候选解释，复用 `Interpretation.Candidate`，不另设平行采纳状态。区别来源支持的开放候选、待核证假设、已由适用权威依据排除的解释；补充法源时明确版本、职权及作用域，支持或排除适用候选而保留历史记录。明确文义不机械制造分歧；不能从后版不再提及机关推出机关撤销或全部职权承继。候选证据不足或竞争读法未解决时不得默认择一。 审阅支持度另用 `CnLaw.Interpretation.ReviewVote`（模块 `CnLaw.Kernel.InterpretationReview`）关联精确版别法源、具体解释及其内容版别、可选候选标识、审阅轮次、出处及既有 `VotingThreshold.Tally`；一般 Reading 无需构造 Candidate 也可复核；NormVerify 的覆盖缺口或原始输入诊断可用同一 ReviewTarget 作为独立争点，即使尚无对应模型也可复核；支持比例不改变候选状态、法定解释权或法律优先关系。

每个适用方面至少安排真实原始输入、等价表示（适用时）、真实差异或明确标注的合成反例、证据不足，区别哪些字段已经覆盖、哪些仍待审核。比较结果 `some true` 仅表示此比较范围通过，`some false` 仅表示可比较输入下有差异，`none` 表示无法比较或证据不足；不能据此自动定性法律漏洞或宣布解释获采纳。

实际审核用例遵循现有生成流程：在现有专题声明纯映射或核验描述；通用比较在 `CnLawNormVerify/`，生成入口注入真实快照。历史 `scripts/norm_verify_witnesses.lean` 只允许保全回归的删除式迁出，禁止新增或改写该文件来接入新核验。普通作者不维护集中法源配对表；现有生成注册仍负责审核快照及专题导入范围，不能把自动发现误称为已经覆盖整个仓库。审核侧基线不得删改以使退化静默通过。生成叶置于既有 `CnLaw/Generated/<专题>/NormVerify.lean`，由统一入口汇集；不得手改生成文件。尚无独立对照或证据不足的模型应报告待审核；独立审阅者必须明确处理差异和缺证，不能删除回归换取通过。新增/修改文件已有精确版别、审核快照和显式类型化枚举或主体投影时，由 `--required-base` 重跑确定性对照，失败阻塞 CI；其他历史见证、未覆盖方面及解释待定仍作 advisory。架构、确定性对照与法律解释审阅分开。完整分句须保留每个实际元素，开放标记由专题解释为独立值，不可丢弃未知分句或把整条引文计为完整建模。 使用 `python scripts/build_norm_verify.py --report --coverage-base <base>` 逐条核对实际抽取记录的枚举投影、仅主体、仅引文、无已发现证据、未读或空抽取；它不证明原文完整。主法源的其他款项或记录必须显式记账，辅引法源不自动算作主条完整建模。已生成的确定性投影基线按精确法源、类型和对照方面检查，重命名允许保留同一覆盖；删除或退化不得静默通过。

版本化模型的可选公开别名用 `namedProjections := [(.amended2018,"modelName")]` 按实际版别指定，不再填写空名称占位。多个案例确属同一法律、精确同文且类型化模型值定义等价时，对一个术语映射使用 `@[legal_versioned_mapping versionedModel]`；需要机关复用时将该属性加在相应的 `OrganizationReferences` 上。内核自动派生各匹配版别的映射。不同原文或模型值必须保留独立模板，门禁检查所有版本案例映射是否齐全。不要手写逐案 `rebind` 或用 `case0` 等索引选择法律版本。 单一法律关系的投影不重复填 `paragraphRelations := [.相同关系]`，默认由 `relation` 派生；同款多个实际记录则仍完整显式登记关系列表，避免遗漏。 同一版本化模型中位置、原文、参数及解释完全等价的案例必须共用 `.retained [版别...]`；架构核验读取已编译案例，对确定重复报错，对同文同参数但解释不同仅提示复核。相关条文确属同一版别时可使用 `source.atPosition` 派生其位置及引文，不重复填版别；直接固定正文和修正案重建证据仍独立核验。 静态词项枚举映射写 `{ entries := [...] }` 即可：内核尝试证明词项非空、词项与值不重复、映射值与模型全集一致；任何条件失败仍是 Lean 编译错误。复杂证明可显式补充，不使用放宽预算或假设替代。 若已按真实原文完成建模但 Norm 缺少结构化字段，本条不计完整 Norm–Semantics 覆盖，保留模型并报告 Norm 抽取缺陷候选；精确措辞不一致只提示人工确认等价改写，不自动定性为抽取错误。缺证不新增阻塞；已确认覆盖退化和确证建模遗漏仍须处理。

#### E.1. 如何通过 NormVerify 的整条核验

1. **先读全条与实际抽取。** 确定正式版别、精确条款项及完整正文；逐款、逐实际记录列出主体、行为、对象、条件、例外、范围、数量与法律效果。不要从一个标题、引文或已有定理推断整条已完成。
2. **写可核验的法律模型。** 动作优先直接使用 `Shared.ActionVocabulary.Action`；专题复合动作须绑定其解释并映射共享概念。机关引用已有法定组织模型；若词义映射包含已登记机关类别，用 `@[legal_organization_use]` 的 `OrganizationReferences` 把对应类型值关联其定义（例如“社会团体”复用既有类别，而非创造同名类别）；列举及实际对象组合用 `LegalModel.EnumerationMapping` 绑定真实模型值，条件和效果也明确表达。例如“主席、副主席”分别映射，人数不能只用两个词项代替配对；“等”须依原文和解释保留开放范围而非默认授权。
3. **逐实际记录声明对照。** 在专题加 `@[norm_projection]` 并用类型化解码核对实际主体、事项及前提。若一款拆成多个抽取记录，允许在同一精确款内就近绑定实际记录的原文片段，分别核验；同版、同款且唯一定位的节录映射自动合入整款覆盖，不必重复声明同一词义；重复节录位置仍待核；编号列举的统领句只含共同主体和法律行为类别时，可以用 introductionSuffix 核验各实际子项的主体与类别，仍须逐项单独核验事项及条件；印刷项号仅作定位。原文有合法语序变化时比较类型化集合而非顺序。只在已核印刷分隔符遗漏时使用 `recordSeparators`，绝不补实质文字；地域和时间限定使用 `territorialScope`、`proceduralTiming` 复核，数额或期间表达使用 `quantityConstraint` 并映射类型化数值与单位（例如“五年”对应五个自然年）；不能为迎合抽取错字段把数量假装成时间。
4. **读取核验结果，不猜通过。** 先生成并独立构建，再运行下面的增量命令。整条结论由独立固定全文、实际可读 Norm 和编译后的词义映射共同计算；只有实际通过的类型化投影所支持的映射才计入完整。长词优先解析包含的短词，独立重复位置尚未定位时仍待核；标点和连接词不是任意豁免，“或、但、除外、等”的逻辑必须实际保留。看具体未映射位置和未核记录，补模型或说明证据缺失，不通过扩大引文、空映射、屏蔽记录来抬高覆盖率。
5. **处理门禁与审核。** 已有实际类型化对照失配、已登记映射或完整覆盖退化、唯一定位的原文实质文字没有语义映射（包括分句内部的明确遗漏），均阻塞 CI。同条Norm有缺陷不能掩盖模型缺口；原文已完整映射但抽取缺项、无法确定位置或解释未决，产生独立复核发现，不计完整；未改历史存量不一刀切。最终分别汇报条文模型、实际记录对照、整条完整结论及历史正文见证。普通 PR 不为全仓统计重编译；全国覆盖快照由可信的机器运行定期刷新，作者不维护覆盖 JSON。

#### F. 存量迁移及提交验收

新增或修改的整个 Semantics Lean 文件（包括 Shared）必须通过架构门禁；未修改的历史文件允许逐步迁移。明确标记实质定义和表示类型为 `@[legal_model]`，并由含完整 Reading 的直接 LegalModel 关联覆盖；必要的完整独立原文才用 `@[legal_source]`，纯辅助定义或抽象工具用 `@[legal_auxiliary "具体理由"]`，不得以此规避法律解释绑定。仅有原文的文件不强造模型。Shared 中的具体法律判断也必须绑定，不应以目录豁免。CI 根据编译声明和依赖检查，不能代替审阅者判断分类或法律含义是否正确。用 `python scripts/check_semantics_conformance.py --base <base-commit>` 检查已提交的改动；法源版本必须明确，技能自身的修订由 Git 提交追踪。

按法律专题逐步迁移已有模型，先盘点原定义、定理、法源、真实与合成回归的输入和结果；迁移后逐项核对，不删除已有测试、不改变法定范围、不因追求覆盖率补造解释。共同函数只维护一次，不能靠重复绑定增加数量；有结构重组时说明计数变化、检查原关联未漏。注释整理应对比除注释之外的源码或编译声明，保持引文与判断不变。

先对新/改模型用 pinned Lean 编译，并运行以下专用核验；新登记或改关联时按现有生成流程先执行生成，再检查一致性。若要扫描尚未纳入已审核专题的普通 Semantics 声明，使用 `python scripts/build_norm_verify.py --report` 作建议性诊断；其输出不生成文件、不替代下面的独立核验，也不是全部语义覆盖统计：

```sh
python scripts/build_norm_verify.py
python scripts/build_norm_verify.py --check
python scripts/build_norm_verify.py --required-base "<base-ref>"
python scripts/build_norm_verify.py --require-complete-base "<base-ref>"
python scripts/build_norm_verify.py --report --coverage-base "<base-ref>" --conclusions-output /tmp/normverify-article-conclusions.json
lake build CnLaw.Generated.NormVerify CnLawNormVerify
python scripts/norm_verify_advisory.py
python scripts/verify_all.py --base "<base-ref>"
```

独立目标测试应在工作副本有意改变一个有实质区别的模型值或条件（删除枚举、翻转比较符、遗漏前提、错版或删支持证据），确认为失败后恢复并重新核验；不得将临时变异提交。最后区分“法源/解释结构关联”“经过独立真实语义对照”“历史正文见证”“合成控制”“缺法源/版本/结构字段”“待法学审核”，报告跑过的构建和测试、未审核范围与对应声明，不用绿色普通 CI 代替独立目标证据。

### 3. 纯内核与精确算术
- **纯 Lean 4.36.0**（严格对齐 [`lean-toolchain`](../../../lean-toolchain)）：零 Mathlib、零 `sorry`、零 `admit`、零 `native_decide`、零自定义 `axiom`、零模块顶层 `set_option maxRecDepth`、零编译告警。
- 全部公开定理的公理依赖必须严格限于 `{propext, Classical.choice, Quot.sound}`。
- 金额统一采用整数“分”（`Nat` / `Int`），比例与份额采用正分母有理数，杜绝浮点近似；对返回 `Option` 的规则函数实行 fail-closed 防御性校验，并为 `none` 分支与临界值（0、1 分、恰好等于门槛、门槛 ±1）补充全称量化定理（拒绝空真）。

对关键分支，先从法源和人类给出的场景独立写出期望值，再核对模型输出及下游结果。在隔离副本有意改变一个临界条件（如把 `<` 改成 `≤`）试跑，确认至少一项对应检查能发现结果变化。若变化未被发现，补上独立约束或对照例，保留原规则。参见[社区复现实验](https://github.com/lean-cn-law/lean-cn-law/discussions/1739)。

### 4. 配套规范核查与版权防火墙
- 宣称任何漏洞或空白前，自动核查 `corpus/`、本地 `local_refs/public_domain/`（若存在）或官方公开渠道中的配套司法解释、行政法规、部门规章与登记提交材料规范；
- 线下可用 `local_refs/commercial_books_local_only/` 排查假阳性，但**严禁将受著作权保护的商业书文字提交进仓库、注释或 PR 描述**。

## 三、零冲突专题 PR 目录与热点隔离

严格遵守专题 PR 隔离边界，避免多人并行合并冲突：

- **语义模块路径**：`CnLaw/Semantics/<Dept>/<Topic>/<Module>.lean`
  - 可用 `<Dept>` 目录：`Constitution`（宪法本典）、`Constitutional`、`CivilCommercial`、`Administrative`、`Economic`、`Social`、`Ecology`、`Criminal`、`Procedural`、`Shared`（或全网扫描证明置于 `CnLaw/Findings/...`）。
- **双语分片映射**（必须对称成对提供）：
  - 中文：`docs/mapping/<dept>/<topic>.md`
  - 英文：`docs/en/mapping/<dept>/<topic>.md`
  - `<dept>` 对应目录：`constitutional`、`civil-commercial`、`administrative`、`economic`、`social`、`ecology`、`criminal`、`procedural`、`cross-department`。
- **全国法律专题登记**。按[贡献指南](../../../CONTRIBUTING.md)将明确法源、条款与实质公开定理登记在 `data/semantic_coverage/<topic>.json`。由法源独立推得预期结果，检查省略例外或改变临界点比较符时，证明能否揭示差异。执行 `python scripts/semantic_coverage.py` 并区分本次新建与补录。
- **独立专题笔记（按需）**：`docs/topics/<dept>/<topic>.md` 与 `docs/en/topics/<dept>/<topic>.md`。
- **判例回放（按需）**：`scripts/judgments/<name>.lean`（须含 `main : IO UInt32`，非零退出码表示失配）。
- **严禁在专题 PR 中手改以下全局自动生成热点与归档**：
  - `CnLaw.lean`、`CnLaw/AxiomAudit.lean`
  - `docs/{,en/}legal-mapping.md`、`docs/{,en/}STATUS.md`
  - `README.md`、`README_EN.md` 自动同步区
  - `site/{,en/}index.html`、`site/{,en/}research/phase-3.html`
  - 已冻结的一、二期研究与公众报告归档 HTML，以及无关的 `site/public/` 图文报告。

## 四、本地全量核验与内置三维自审

### 1. 文件卫生与顺序核验
- 全量新增与修改文件必须为 **UTF-8（无 BOM）+ LF（`\n`）换行**。
- Windows 下通过 WSL 运行 Lean 时，**严禁并发运行多个 `lake build`**，以免触发 Lake 锁冲突。
- 每次提交前先检查 `git status -sb`，**严禁 `git add -A` 或 `git add .`**，始终按显式路径暂存。
- 按[开发指南第二节](../../../docs/developer-guide.md)依次执行完整验证（对照 [CI](../../../.github/workflows/ci.yml) 检查生成物、双桶账本、Z3、部门隔离与两个库；改渲染文档先运行 `python scripts/build_site.py --exclude-phase3`；检查环境不全时，记录已过和缺失项）：

```sh
python scripts/build_skeleton.py --check
python scripts/sync_registry.py --check-topic
python scripts/build_defect_ledger.py --check-topic
python scripts/build_site.py --check-topic
python scripts/sync_contributors.py --check
python scripts/search_boundaries.py --check
python scripts/check_department_builds.py
python scripts/verify.py
python scripts/verify_national.py
```

若涉及新模块快速单文件预检，可在运行完整 `verify.py` 前先执行 `lake env lean <path/to/Module.lean>` 与独立 `#print axioms` 检查。

### 2. 提交 PR 前内置三维自审清单
在创建 PR（或将 `Draft` 转为 `Ready for review`）前，逐项自查并在 PR 正文简洁汇报：
- **维度一（法条忠实 + 反隐藏 + 术语相对性）**：逐字对照原文与生效日期；未用人工前置条件隐藏真实冲突；同名异义术语已限定法律作用域；已列明核查过的配套司法解释/规章与来源日期；零商业书原文。
- **维度二（纯内核 + 隔离 + CI）**：零 `sorry`/`admit`/`native_decide`/自定义公理/顶层 `maxRecDepth`；无空真与假定理；未手改全局热点文件；写清实际执行的验证结果。
- **维度三（双语映射 + 看板关联）**：`docs/mapping/` 与 `docs/en/mapping/` 成对同步、算例数字完全一致、链接无断裂；在 PR 正文贴回 Project #1 卡片链接并在建 PR 后按需同步草稿卡状态。

### 3. 交付后的分阶段贡献价值回执（面向对话中的贡献者本人）
PR 提交或本地核验交付完成后，**不要只输出文件路径、定理数量和终端日志就收尾**。请严格按[`../lean-cn-law-start/contributor-feedback-loop.md`](../lean-cn-law-start/contributor-feedback-loop.md)按贡献者经验分阶段交付清晰的「贡献价值回执」：
- **首次贡献者 / 贴提示词起步的新伙伴**：用平实语言把刚刚写出的 Lean 定理、反例或工具修复翻译成现实法律与公共基础设施价值，真诚肯定其算力与时间投入，重点说明首页**平等贡献者名单**署名、顺手为 [`lean-cn-law/lean-cn-law`](https://github.com/lean-cn-law/lean-cn-law) 点亮 Star（如尚未点过，不强求且绝不越权代点）、[`hello@lean-cn-law.com`](mailto:hello@lean-cn-law.com) **电子证书**申领、加入社区微信群 [`https://lean-cn-law.com/wechat/`](https://lean-cn-law.com/wechat/) 与 [GitHub Discussions](https://github.com/lean-cn-law/lean-cn-law/discussions) 多多交流，并给 1–2 个轻量顺路下一步；
- **持续 / 有经验的开发者**：不再重复播报电子证书与入群入门项（不确定是否已点 Star 或入群时仅可在自然节点轻提一句，绝不反复催促），转而点出本次工作的系统杠杆，主动挑出 1–2 个与本次建模或工程直接相关的社区活跃 [Discussions](https://github.com/lean-cn-law/lean-cn-law/discussions) 真实未决问题讲清背景并诚恳征询其洞见与意见，同时温和鼓励其参与 **Maintainer** 独立审查或致信 [`join@lean-cn-law.com`](mailto:join@lean-cn-law.com) 担任**单部法律 / 部门法 / 技术 / 社区负责人**；
- **社区 Maintainer 与负责人**：本项目扁平平等，Maintainer 与各类负责人即仓库的共同 Owner。当具备维护者或负责人身份的伙伴刚推完自己的 PR 时，主动提醒别把权限只用来推自己的改动——顺手用 `python scripts/repo_rsi_digest.py --hours 168` 提示 1–2 个**其他社区开发者**在排队的 Ready PR，鼓励其用 [`lean-cn-law-pr-review`](../lean-cn-law-pr-review/SKILL.md) 主动审查、放行 Fork CI 或推动合入（而非只推自己的、不审别人的）；同时提醒对方及其协作 Agent 拥有同等权限运行 [`lean-cn-law-governance-rsi`](../lean-cn-law-governance-rsi/SKILL.md) 做递归自我改进、在共识范围内拍板重要架构决策并提炼记入 [`docs/decisions.md`](../../../docs/decisions.md)（不要全推给某一位特定 Owner），把一线开发洞见带到 Discussions 引领方向、系统性调度其他社区开发者的贡献热情一起加快推进路线图（AI 随时提供中文 GitHub 操作指引或经确认代劳；全部回执只发给用户本人，不写入代码注释、PR 正文或 PR 差异）。
