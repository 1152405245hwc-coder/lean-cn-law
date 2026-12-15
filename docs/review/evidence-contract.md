# 共享证据对接规格与验收样例

> **读者定位与内部编号速查**：本文件是面向复核工作台开发者、工具链维护者与协作 Agent 的**工程接口验收规格**（零代码法学复核者无需阅读本页，请直接前往 [`docs/review/README.md`](README.md) 或 [《疑似漏洞复核中心》](https://lean-cn-law.com/defects/index.html)）。
> 文中沿用的工作项编号均出自协作跟踪议题 [Issue #1966](https://github.com/lean-cn-law/lean-cn-law/issues/1966)：
> - **T01**：争点级复核记录格式与校验脚本（[`scripts/review_points.py`](../../scripts/review_points.py)）；
> - **T02.1 / T02.2**：共享证据双向追溯规格（本页）及后续导入、去重与合并实现；
> - **T03**：固定测试样本上的前端/交互试用验证；**T04–T06**：下游工作台与自动化证据接入阶段；
> - **Q2 / Q6**：《宪法》第 111 条第 2 款形式化对照试点中的两项待核问题编号（Q2 核对“等委员会”开放列举，Q6 核对条文文字映射覆盖范围）。

[共享证据追溯规格（Issue #1966 / T02.1）](https://github.com/lean-cn-law/lean-cn-law/issues/1966)约定如何从证明或机器发现找到争点，以及如何从一句批注回到当时的依据。下文区分已有校验与拟议验收，自动导入与跨专题影响反查不在本规格的实现范围内。

## 一、共用证据与字段责任

共用证据是保留原材料并建立双向引用。证明成立、法源与模型对照、人工解释意见分别记录。同一审阅目标可对应多份证据；题号只定位题包，`ReviewVote` 汇总不能反推个人意见。

### 两类复核共用证据，分别形成结论

采纳 [@maix00 的建议](https://github.com/lean-cn-law/lean-cn-law/pull/2148#issuecomment-7720771397)。同一段原文可以支持两个问题。出题时先说明请人判断什么，律师可直接批注，分类由对接方整理，不增加必填项。

| 复核 | 审阅对象与问题 | 判断所需的依据 |
| --- | --- | --- |
| 法律漏洞复核 | 同一组事实下，适用的规范之间是否仍有冲突或空白？ | 列明事实、相关规范及版别、适用条件、例外、优先关系和支持或排除冲突的解释依据。可用规则引擎或求解器初筛，无须以 Lean 为前提 |
| 法律形式化复核 | 抽取记录或模型是否忠实表达了原文及所采用的解释？ | 对照同版原文选区、实际 Norm、模型读法及解释出处，核对条件、例外和适用范围。Lean 内核检查定理能否从给定定义和假设推出，不能代替忠实性判断 |

**对接验收。** 每条意见应能沿原引用还原复核类别、具体对象及版本、所据材料、处理状态和结论。两类分别记录缺证、待核或已核的范围，分列机器观察与人工意见。跨类只引用依据，不继承已审状态或票数。若意见同时涉及两问，保留原话，分别标明支持范围。归属不清时待确认，不复制计票。各类单列同版争点总数、已核数与未决原因，不汇成一个“不一致率”。这些要求适用于对接与展示，不改变 T01 字段。

### 现有接口与拟议关联

复用[审阅接口](../../CnLaw/Kernel/InterpretationReview.lean)、[适配器](../../CnLawNormVerify/Adapter.lean)与[T01校验器](../../scripts/review_points.py)，不另造 schema。

| 责任方 | 现有字段及责任 |
| --- | --- |
| 上游与审核侧 | `ReviewTarget.provision` 保留法源、版别、条款位置；`subject` 区分解释、候选及发现；`revision` 由审核侧核验提供，不能从声明名称推算 |
| 出题方、可信清单保管方 | `review-points/1` 的 `demo/id/key/edition/points`；争点为 `id/prompt/anchors`，选区为 `field/start/quote` |
| 记录准备者 | `review-point-record/1` 复制四项题包绑定，填写 `point_id/point_key`；后者是完整争点对象经 canonical 序列化后的 UTF-8 SHA-256 |
| 意见提供者、记录工具 | `actor/kind/round/revision` 保留身份类别及修订；`assessment` 取原题选项，`reason` 非空，空 `sources` 仅允许 `unknown` |
| 模型提供者 | 仅模型记录附带 `model/snapshot/prompt_version`，均为自报；这里的 `snapshot` 不是法源快照 |

T01 严格检查字段集合，不接受额外的审阅目标、证明或授权字段。`provision.edition`、语料 `edition`、模型与定理提交、审核 `revision`、`point_key`、意见修订号各自独立。

**拟议关系**包括原始证据出处、实际读法、证明前提与结论、诊断产物及运行范围。产物提供方举证，对接方核对版本组合及对应关系；这些不是 T01 已有字段，也不能仅靠修改旧键补成关联。

每次关联须能还原以下两端。上游端固定法源位置、审阅对象与审阅版本，另存读法、模型及定理的提交和声明位置、诊断输入与输出的出处。下游端固定可信题包的四项绑定、争点标识和摘要，再定位意见链与修订号。允许一份依据支持多个争点，逐条说明支持范围，不按相同引文自动关联。仅在同类、同一审阅对象和争点内，逐项核对证据版本一致后，才可合并统计。缺失或冲突的版本不得当作相等。

## 二、双向追溯与缺失处理

正向从证明或诊断的固定版本出发，核对法源、审阅目标，再唯一匹配同版可信题包及争点。反向从原始批注和修订出发，返回题内选区、当时原文、读法、证明范围及支持和相反依据。

任何断点都须说明缺什么、停在哪里：

- 未匹配或匹配有歧义：保留原发现，明确未关联，不假定已有队列，不绕过 T01。
- 缺原文、真实读法、证明或诊断产物：分别列缺；不能用题面摘要冒充官方原文。
- 无关联 Reading 的发现：保留原类型，不补造读法；未知诊断继续待核。
- 版本组合变化：旧意见可回放，新版不继承已审；仅模型前提改变也适用。

上述是验收报告用语，不是新增存储字段。第 97 条测试样本尚未提供两个争点到真实定理、ReviewTarget 和当次诊断的逐项绑定，不能声称全链路已通。

## 三、劳动合同法第 97 条：已有精确样例

**追溯练习。** 从 [按月边界定理](../../CnLaw/Findings/NationalAudit/Social.lean#L253-L258) 出发，输入为起始月 `hireMonth : Nat`。定理分别刻画二倍工资窗口和满一年节点相对施行月的边界。对照 [原题依赖说明](README.md) 可定位下列题包。下面的两个争点分别询问能否推到具体日期，不能从月份直接补出日。

反向从 `reviewer-a` 对 `one-year` 的第 2 次修订出发，按同轮记录的题包绑定和争点摘要查清单，核对 `summary@83`，再检查定理第三个等价式中的月份相等条件。题内摘要不是官方条文。此处是人工核对路径，不能由同题关系推定两个争点都已绑定定理。

完整输入沿用[争点清单](../../scripts/tests/fixtures/review_points/points.json)和[模拟记录](../../scripts/tests/fixtures/review_points/records.jsonl)，不改测试样本。

    id = 896a74238945
    key = 0d1f30d6d0e6b1dbf5e8057a
    edition = 8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f
    demo = true

| 争点 | 原题待核命题及精确选区 |
| --- | --- |
| `one-year` | 按月模型是否足以确定满一年节点的具体日期；`headline@19`：“第14条满一年节点”；`summary@83`：“恰在2008年1月” |
| `double-wage` | 仅凭补签期限能否确定二倍工资起算日；`quote@27`：“自本法施行之日起一个月内”；`headline@12`：“第82条窗口” |

偏移从零起按 Unicode 码点计算。选区匹配只证明题内定位正确。

**跨类误归因反例。** 沿 `896a74238945 → one-year → summary@83` 回查，按月模型不能单独确定具体日期。将这条限制记成“法律存在期间规则空白”应判为误归因。保留对模型精度的复核意见，不把它传给 `double-wage`。如要另查法律空白，须补齐相同事实下的规范和解释依据，另行判断。

在原题仍能唯一定位且题包同版的前提下，运行：

    python scripts/review_points.py scripts/tests/fixtures/review_points/points.json scripts/tests/fixtures/review_points/records.jsonl --allow-demo

预期输出如下。

    Validated 896a74238945 (demo) | 2/2 points with records | 3 model and 2 human revisions | 4 chains

| 输入或操作 | 预期结果 |
| --- | --- |
| 读取 `one-year` 的两次人工修订 | `reviewer-a` 同一轮保留第1版 `unknown`、第2版 `no`，不是两名审阅者 |
| 转到 `double-wage` | 只有模型记录，不沿用第一争点的人工判断 |
| 只改记录的 `point_id` 为另一争点，保留旧 `point_key` | T01 拒绝争点与摘要不匹配 |
| 把第二条人工修订的 `revision` 从2改为3 | T01 拒绝修订断号 |
| 保持题号、题键、语料版和争点内容不变，只改变定理依赖的模型前提 | 原记录仍可按原证据回放；不得计入新证据版本的已审统计 |

最后一行是对接层预期，T01 不读取模型前提，不能独立保证。修订链按 `(point_id,kind,actor,round)` 区分；覆盖两争点不等于两争点均经人工复核。将两条人工修订的标识与摘要一起换成第二争点的合法值，保持原话不动，T01 仍可通过。对接时必须返回原始批注核对归属，不能把格式校验当作内容确认。

## 四、宪法第 111 条第 2 款：真实对照与合成测试

### 真实对照材料

沿用 @maix00 的 [#2152 对照表](https://github.com/lean-cn-law/lean-cn-law/blob/496489281b3f8b48a56242cf710b84d653b4c49c/docs/review/formalization-error-taxonomy.md#L35-L39)和 [#2154 跟踪表](https://github.com/lean-cn-law/lean-cn-law/issues/2154)。S 指正文解析，F 指 Semantics 模型，N 指 Norm 抽取，Q 指待核问题。行号用于引用，不能直接当作错误数或律师任务数。

| 待核问题 | 能复查的观察 | 判断边界 |
| --- | --- | --- |
| Q2 开放列举 | [2018 年版原文](../../corpus/constitution-history/edition-2018.txt#L342)第 2 款的选区 `[26,30)` 为「等委员会」。[模型映射](../../CnLaw/Semantics/Constitution/StateInstitutions/LocalOrgans/Organization.lean#L313-L328)保留 `.otherCommittees`，[Norm 的 `i_237`](../../CnLawNational/N/Constitution/S001/Part002.lean#L117)也保留「等」 | 未发现漏掉「等」。仍可核对模型怎样依据外部规定处理未列明的委员会 |
| Q6 文字覆盖 | 以该款正文首字为零，取[映射跨度](../../CnLaw/Generated/Constitution/NormVerify.lean#L147)的左闭右开区间并集，覆盖 88 个码点中的 81 个。未覆盖的 `16、21、30、48、55、64、87` 均为标点 | 文字覆盖不能判断职责归属、权限或兜底语义。两行均不计为已确认的形式化错误或法律漏洞 |

**回查导出。** 在 [#2152 的预览数据](https://github.com/lean-cn-law/lean-cn-law/blob/496489281b3f8b48a56242cf710b84d653b4c49c/docs/review/formalization-preview.json)中选择 `cn_01_001 / 2018-03-11 / 111 / suffix 0`，展开 `grassrootsDutiesBinding`，按第 2 款和上述选区可找到对应锚点。预览的 `sourceRef` 为 `726488fc`，对照表固定在 `ae294bfe`，分别保留。上表所引四份源文件在这两个提交与本稿基线 `46558977` 内容相同。预览读法的 `association` 为 `unlinked`。这与能否匹配 T01 题包须分别核对，不能用锚点推定已产生诊断或署名意见。

### 合成接口测试

下表仅构造接口输入。设测试者提供合成快照 `S`、条号 `a`、路径 `p`，审核版本 `r` 非空；合成法源位置 `P = ⟨.registered S.law, S.edition, a, p⟩`，审核版本另传。它们不冒充第 111 条真实材料。

| 构造输入 | 按代码预期 |
| --- | --- |
| 合成覆盖场景：行的 `path=p`、`quote="synthetic"`、`coverage=.quotationOnly`；调用 `RecordCoverageRow.reviewTarget?`，传入 `S,a,r` | 返回 `some`；发现标识为 `norm-coverage:quotation-only:synthetic`，无关联 Reading |
| 合成投影场景：调用 `ProjectionDiagnosis.reviewTarget?`：`.structuredDivergence`、`P`、`readingId="fixture-reading"`、`projectionId="fixture-duties"`、`r` | 返回 `some`；发现标识为 `"norm-projection:fixture-duties:" ++ reprStr diagnosis`，关联所传 readingId |
| 投影改为 `.agrees`；覆盖改为 `.enumerationProjection`；或任一审核版本为空 | 分别返回 `none`，须区分“本接口不产发现”和“缺审核版本” |

只有引句不等于已检出漏字，投影分歧也不能直接定性为职责误归。发现标识可能重复，例如同一路径存在两条相同引句，须保留原始行定位，不能单独用标识去重。覆盖构造器没有调用 `structuredEvidence?` 核实行的来源；后者也仅在同条、同路径、已读且引句唯一时返回 Norm。`some` 不保证标识或来源有效，`none` 不代表原文完整覆盖。

合成输入只验证接口行为，不对应 Q2、Q6 的真实诊断。若要关联机器发现，须另交同版诊断产物及生成依据。当前未唯一匹配同版可信题包和争点，保留两行出处，阻断 T01 收录，不造题号或借用第 97 条引文。

## 五、真实材料的对接验收：定位相同不等于结论相同

以下两例供 [#1966](https://github.com/lean-cn-law/lean-cn-law/issues/1966) 试用。默认并列显示同版原文与所审读法，保留原字段名，按需展开固定提交的源码。实务材料则并列显示原题、实际检验的问题和证据限制。下列操作是验收预期，不表示已实现自动导入或取得人工结论。

### 形式化复核：同一选区，不同问题

沿用 @maix00 的 [#2154 对照](https://github.com/lean-cn-law/lean-cn-law/issues/2154#issuecomment-7726244371)。在第 111 条第 2 款，历史卡 [committee-open-scope](https://github.com/lean-cn-law/lean-cn-law/blob/46d43e2ed28eff907095c532ee10c848425abec6/docs/review/comparison-examples.json#L28-L38) 和 [source-coverage](https://github.com/lean-cn-law/lean-cn-law/blob/46d43e2ed28eff907095c532ee10c848425abec6/docs/review/comparison-examples.json#L216-L222) 均选中「等委员会」`[26,30)`。前者问列举范围，后者问文字覆盖。旧卡标识不能当作[新版预览](https://github.com/lean-cn-law/lean-cn-law/blob/1956ac3253d14be502074e56c7a705235c7ac9a5/docs/review/formalization-preview.json#L2520-L2654)的争点标识。

| 操作 | 通过条件 |
| --- | --- |
| 只给范围问题批注，再打开覆盖问题 | 两者均能回到同一原文；覆盖问题仍未答，不因命中 `grassrootsDutiesBinding` 的词项锚点自动继承读法或意见 |
| 反查该批注 | 还能辨认原来问的是范围，并回到当时的读法和版本；若只剩选区，保留原话待确认 |
| 改看[第 105 条预览](https://github.com/lean-cn-law/lean-cn-law/blob/1956ac3253d14be502074e56c7a705235c7ac9a5/docs/review/formalization-preview.json#L1106-L1162)的第 2 款 | 只有第 1 款的 `localGovernmentClass` 时，第 2 款读法仍未关联。不能据此判断另一份草稿中的模型有误 |

换版时还要核对声明及映射值。第 105 条第 2 款在[主干快照](https://github.com/lean-cn-law/lean-cn-law/blob/36a8f89f17bbd14f7ed23e94fefd3c762e22263b/CnLaw/Generated/Constitution/NormVerify.lean#L427)和 [#2149 快照](https://github.com/lean-cn-law/lean-cn-law/blob/c525837dab791074f77e21b352ceec51192c8090/CnLaw/Generated/Constitution/NormVerify.lean#L427)的六段并集都是 25/31，但[后者将动作、职名和制度拆开](https://github.com/lean-cn-law/lean-cn-law/blob/c525837dab791074f77e21b352ceec51192c8090/CnLaw/Semantics/Constitution/StateInstitutions/LocalOrgans/GovernmentStatus.lean#L54-L122)。仅凭覆盖率相同沿用旧意见，应判验收失败。

### 换版实验：原题、争点和意见分别核对

对比 [#2152](https://github.com/lean-cn-law/lean-cn-law/pull/2152) 的 [A 版](https://github.com/lean-cn-law/lean-cn-law/blob/37a0b0fc8474f34ba190597d4d515896e869300d/docs/review/formalization-preview.json)与 [B 版](https://github.com/lean-cn-law/lean-cn-law/blob/05c888abf3743147b77de3fc362370a211982dee/docs/review/formalization-preview.json)。两版 `sourceRef` 相同，导出内容不同。B 版[第 105 条第 2 款](https://github.com/lean-cn-law/lean-cn-law/blob/05c888abf3743147b77de3fc362370a211982dee/docs/review/formalization-preview.json#L3720-L3760)已增加一题，询问 Norm 的结构化字段是否忠实于原文；本组唯一的模型读法仍属于第 1 款。**有第二款的 Norm 题，不等于有第二款的 Semantics 读法。**

固定两份公开预览，只取题面、清单和争点键。每个旧争点在内存中配一条 `unknown` 模拟记录，保持原记录不变，依次对照 A、B、A。每次使用目标版本自己的清单，避免把“旧清单被拒”误当成“已检查旧意见”。不写入磁盘文件、不提交意见，不把模拟记录当作模型实测或人工批注。

| 核对项 | 结果 |
| --- | --- |
| 本版清单对本版题面 | A 版 28 题、193 个争点；B 版 88 题、273 个争点，锚点及争点键均通过 |
| 旧清单对 B 版题面 | 12 题仍可定位，16 题报 `stale question version` |
| 旧记录对 B 版清单 | 56 条通过格式和绑定校验；另 137 条点键相同但题键已变，均被拒绝。只按点键匹配会漏掉这类换版 |
| 返回 A 版 | 193 条模拟记录均能按原版复验。此处是无状态校验，不代表工作台已实现历史恢复 |

<details>
<summary>复算：在仓库根目录用 Python 3.12 运行，需 gh 可读取两份公开 JSON</summary>

```python
import json
import subprocess
import sys
from collections import Counter

sys.path.insert(0, "scripts")
import review_points as t

def preview(sha):
    path = "repos/lean-cn-law/lean-cn-law/contents/docs/review/formalization-preview.json"
    raw = subprocess.check_output(["gh", "api", f"{path}?ref={sha}",
                                   "-H", "Accept: application/vnd.github.raw+json"])
    doc = t.read_json(raw.decode("utf-8"))
    rows = [q for g in doc["groups"] for q in g["reviewQuestions"]]
    data = dict(edition=doc["sourceRef"], groups=[[q["question"] for q in rows], [], [], []])
    index = {}
    for q in rows:
        m = q["manifest"]
        assert m["demo"] and m["id"] not in index
        packet = t.current_question(data, m, True)
        assert t.point_keys(m, packet) == q["pointKeys"]
        index[m["id"]] = q
    return data, index

a, old = preview("37a0b0fc8474f34ba190597d4d515896e869300d")
b, new = preview("05c888abf3743147b77de3fc362370a211982dee")
assert a["edition"] == b["edition"] and old.keys() <= new.keys()
for rows in (old, new):
    print(len(rows), sum(len(q["pointKeys"]) for q in rows.values()))

lists, records = Counter(), Counter()
for qid, q in old.items():
    before, after = q["manifest"], new[qid]["manifest"]
    try:
        t.current_question(b, before, True)
        lists["ok"] += 1
    except ValueError as exc:
        if str(exc) != "stale question version":
            raise
        lists["stale"] += 1
    for pid, key in q["pointKeys"].items():
        row = {field: before[field] for field in t.BINDING_FIELDS}
        row.update(schema=t.RECORD_SCHEMA, point_id=pid, point_key=key,
                   actor="fixture", kind="model", model="synthetic", snapshot=None,
                   prompt_version="fixture", round=1, revision=1,
                   assessment="unknown", reason="version probe", sources=[])
        lines = [json.dumps(row)]
        t.validate(a, before, lines, allow_demo=True)
        same_point = new[qid]["pointKeys"].get(pid) == key
        try:
            t.validate(b, after, lines, allow_demo=True)
        except ValueError as exc:
            if before["key"] == after["key"] or "does not match the point list question" not in str(exc):
                raise
            records["changed_question" if same_point else "both_changed"] += 1
        else:
            assert before["key"] == after["key"] and same_point
            records["ok"] += 1
        t.validate(a, before, lines, allow_demo=True)
print(lists, records)
assert lists == {"ok": 12, "stale": 16}
assert records == {"ok": 56, "changed_question": 137}
```

</details>

### 实务复核：同一题号，不同办理动作

按 @laazy 的[抽检建议](https://github.com/lean-cn-law/lean-cn-law/issues/1966#issuecomment-7722315941)，取 [#2106 固定判定第 708 行](https://github.com/lean-cn-law/lean-cn-law/blob/ae294bfe238434684d751a78e55c028d985aba6f/reports/practice-review/verdicts-726/verdicts.jsonl?plain=1#L708)，核对完整 ID `national_static_300:50d31b28af18` 和[原台账](https://github.com/lean-cn-law/lean-cn-law/blob/8b1bc10459b28039e39d12d66e1c251141e7d16d/results/unified_defects_ledger.json#L31422-L31440)。原题观察机关旧称，实务栏另问职能是否有人承接。展示 `status` 时同时显示 `scope` 与 `limits`，不能只显示“已被封堵”。

**从台账定位题包。** 用完整 ID 在原台账中查找唯一条目，按[题包生成规则](../../scripts/build_review.py#L213-L229)取该条的 `primary_id`（本例为 `50d31b28af18`）匹配题包的 `id`，不要自行截去前缀。唯一命中后还须核对题键 `key` 和版别 `edition`。匹配不唯一或版本不符时，保留出处，暂不关联。

| 证据或操作 | 通过条件 |
| --- | --- |
| 查看[排污口管理办法](https://www.mee.gov.cn/gzk/gz/202411/t20241101_1093282.shtml)第 11、12 条 | 显示所列排污口设置的审批权限及适用范围；规范上有办理路径不等于已作出审批决定 |
| 对[塔城案例五](https://www.xjtc.gov.cn/zfxxgk/xxgkzl/tcdqhsjg/tcdqhzgszzjg1/sthjj/gksx13/jczf1/content_5611)的处罚事实批注，再切换到项目环评审批 | 保留处罚来源及办理阶段，环评审批仍缺对应批复。不得把处罚、排污口设置审批和项目环评审批当作同一动作 |
| 已通过 `primary_id` 唯一定位同版题包，未取得同版可信争点清单 | 可回看实务初判及其限制；不得把初判直接写成 T01 意见，或把整个原题计为已核 |

AI 可先列出事项、地区、时点、程序阶段和缺失文书。证据是否足以反驳原题，由复核者结合具体分支判断。[抽检反馈](https://github.com/lean-cn-law/lean-cn-law/issues/1966#issuecomment-7726244331)只作为核对线索，不覆盖原判定。

## 六、后续实现与实测边界

T02.2 再实现导入、去重、拆分合并及第 194 条自动生成验收；T04—T06 自动接入新证据依赖该实现。T03 可用固定第 97 条材料并行试用。

律师可仅批注或保留意见。保留意见不得自动改写为 `unknown`。若原题无法表达该意见，先保留原话待确认，但不能把沉默、占位、跳过补成人工记录。网页与文本卡保留“先暂存后看 AI”作为可测试假设，由试用方记录查看顺序、占位和丢稿，不增加律师必填项。同题重复阅读的提速不归因于界面。

草稿恢复须保留原争点、原版；恢复失败须明示。人工原话与 AI 整理内容分别留存，AI 输出不能成为署名意见。暂存不授权公开；原话、整理内容或关联变化后，重新预览并确认实际发布包。

宪法第 80、89 条仅用于 [#2147](https://github.com/lean-cn-law/lean-cn-law/issues/2147) 边界讨论。沿已知依赖得到的 `affected` 不是影响全集；`unlinked`、`unresolved` 及编译比较状态须保留。零命中但覆盖不明仍属未知，不能据此免复核。指纹扰动不能替代真实改版验收，本页不计算召回率或认定法律漏审。
