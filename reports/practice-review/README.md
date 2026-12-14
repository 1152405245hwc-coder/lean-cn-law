# 从裁判和执法记录回查 30 条疑似漏洞

2026-12-14 · AI 辅助公开检索，待独立法学复核 · [原讨论](https://github.com/lean-cn-law/lean-cn-law/discussions/2048#discussioncomment-20377754) · [如何认领](../../docs/review/practice.md) · [逐题记录、检索式和证据链接](pilot.json)

**最值得复核的是两类差异。** 有的推断把法条没有写清的程序当成实践中无法办理，有的把请求遭驳回当成对方成功避责。下面的案例说明怎样区分。没有一条达到可确认利用成功的证据标准，也没有足够的同类尝试样本计算成功率。

## 五条直接触及争点的记录

### 诉4 · 对裁定上诉后，能否撤回？

[广东高院（2018）粤民辖终29号终审裁定](https://www.gdcourts.gov.cn/caipanwenshuxuandeng/caipanwenshuxuandeng/content/mpost_1045821.html)记载，当事人对管辖权异议裁定上诉，案外和解后申请撤回。法院依据当时民诉法第173、175条准许撤回。另三份后续判决转载记载了其他准许撤回的裁定，仅作间接佐证。

这足以反驳“实践中一概无法撤回”。仍请核对[现行第178、180条](https://ipc.court.gov.cn/zh-cn/news/view-6231.html)和[民诉法解释第335条](https://ipc.court.gov.cn/zh-cn/news/view-6228.html)下的最迟申请时点。旧案不能直接回答这个问题。

### 诉1 · 谁可以代理被申请人？

原模型在近亲属为空、近亲属只有申请人两种情形下，算出可选近亲属为空。[民诉法解释第350条](https://ipc.court.gov.cn/zh-cn/news/view-6228.html)为没有近亲属的情形另设指定和组织兜底机制。[（2023）沪0110民特713号转载](https://zh.wikisource.org/?curid=5788557)记载，独生女申请，其他亲属联系困难，某委员会担任代理人，法院援引该条。

请分开复核没有近亲属、唯一近亲属为申请人、其余亲属联系不上三种情况。近亲属集合为空仍可能有其他代理人。个案中代理人与最终监护人也要区分。

### 劳3 · 老员工未签合同，败诉原因是什么？

[（2022）沪0104民初17310号转载](https://zh.wikisource.org/?curid=5842017)涉及跨越2008年施行日的劳动关系。法院对2008年二倍工资请求考虑了时效，并在假设未签合同的说理中提及2009年1月起视为订立无固定期限合同。不能由败诉推断单位成功避责。下一步应找未超过时效的对照案，核实过渡期如何起算。

### 劳4 · 代通知金采用什么工资基数？

[北京二审转载](https://search.laborinfocn.com/lawcases/case/334059)涉及待岗、最低工资及正常工作期均薪主张。[昆山一审转载](https://zh.wikisource.org/?curid=1699931)综合考虑十二个月均薪和未提前通知天数。还需核实后一案的效力，并控制待岗、通知天数等差异。没有证据表明单位故意压低上月工资。

### 劳1 · 两次固定期限合同后拒签

[最高法2024年劳动争议典型案例二](https://www.court.gov.cn/zixun/xiangqing/431252.html)中，仲裁驳回请求，法院在劳动者符合条件时判令公交公司订立无固定期限劳动合同。仲裁理由未披露。这是台账已知的对照，不能算新增发现。

## 经济利益类，缺少什么证据？

消2、消3均能找到[上海市场监管部门公布的案例](https://wenming.shpt.gov.cn/jjpt/20250522/960034.html)。浦东强制消费案只给出罚没合计，静安预付式服务案仅警告。两者都无法验证微额违法所得是否实际降低罚款。优先找同一处罚依据下分别记录违法所得、没收、裁量理由和罚款的决定书，并查复议或诉讼结果。检索词也会误导，消3首轮用了商业短信，核对[条例第22、50条](https://app.www.gov.cn/govdata/gov/202403/19/513111/article.html)后，改看预付式消费。

## 统计口径与复查

从[固定版待核台账](https://github.com/lean-cn-law/lean-cn-law/blob/4c38ce030d3256b344c68f841fa19bdc42c1f63b/results/unified_defects_ledger.json)目的抽样，按完整 ID 去重。含关联法规、司法解释、技术引文和已知对照。直接表示案例触及争议事实，相近表示缺必要条件，未命中仅限本轮公开检索。未穷尽商业库和裁判文书库。转载待核原件与效力，未独立复核的材料不得变更台账。

| 样本 | 直接 | 相近 | 未命中 |
| --- | ---: | ---: | ---: |
| 劳动用工 | 3 | 0 | 3 |
| 公司 | 0 | 5 | 1 |
| 合同及动产担保 | 0 | 1 | 5 |
| 消费及食品标签 | 0 | 4 | 2 |
| 民事诉讼 | 2 | 1 | 3 |
| 合计 | 5 | 11 | 14 |

另有三题至少一个分支有明确补充规则，和案例匹配可重叠。除诉1外，[公1失权减资登记](https://scjg.ezhou.gov.cn/xxgk/zc/zcjd/202605/t20260518_764814.html)和[合6多个价款优先权排序](https://www.court.gov.cn/zixun/xiangqing/282721.html)在原台账已有提示。机构承接和条号映射单列。不能据此估算全库误报率。

在仓库根目录复算分组。记录中 query 是起始检索式，sources 是选留材料，可跨题重复。复核方向 review 只标记本次证据类型。

```sh
python - <<'PY'
from collections import Counter
import json
from pathlib import Path
rows = json.loads(Path("reports/practice-review/pilot.json").read_text(encoding="utf-8"))["items"]
assert len(rows) == len({row["id"] for row in rows}) == 30
for group in "劳公合消诉":
    print(group, Counter(row["case_match"] for row in rows if row["sample"].startswith(group)))
print([row["sample"] for row in rows if row["review"] == "覆盖"])
PY
```

## English summary

The [claim guide](../../docs/en/review/practice.md) explains how to contribute. Of 30 deliberately selected leads, five had directly relevant cases, eleven had related cases and fourteen had no match in this search. Three had a rule addressing at least one branch. No successful exploitation was established. Neither prevalence nor a false positive rate can be estimated. The [data](pilot.json) preserve the starting queries, source links, limitations and ledger IDs. All findings await independent legal review.
