# 从 Lean 编译结果评测规范要件

[English](en/element-evaluation.md) · [评测结果](../reports/element_evaluation.md) · [取样和标注](element-reference.md) · [逐字段差异](../results/element_evaluation/differences.jsonl)

## 怎样读分数

程序让 Lean 直接读取 300 部法律编译后的 `items`，逐款输出规范类型、主体、条件、例外、时间、金额及比例和引文。先核对覆盖报告的法律集合、款数、规范总数及各类型计数。带镜像运行时还会核对 **48,546 条引文**在原法、原条、原款中的位置，忽略空白并保留列项。引文通过只表明这段文字有出处。

[独立参考集](element-reference.md)主样本每条选一款，覆盖 1,800 个不同条号。另列九部门的 130 款定向样本。两组分别评分。每一款按字段汇集所有规范，去空白、去重，再把各款的命中、多出、缺失个数分别求和。逐字精确率和召回率按值计，F1 为两者的调和平均。未标字段跳过，无预测的已标字段按空集评分。片段召回允许预测包含参考片段，排除连续数字的局部匹配。存在性只按款比较该字段有无值。各部门计数和两个输入摘要见[机器统计](../results/element_evaluation/summary.json)。

主样本 854 个标有条件的款中，840 个也有条件预测，但 1,102 个参考条件中只有 116 个逐字相同。逐条复核时先看原文。例如[民法典第 1083 条](https://www.dg.gov.cn/zmt/zwgk/zdly/mzxx/content/post_4073040.html)的参考条件仅取“离婚后”，漏掉双方自愿恢复婚姻关系这一前提。差异表的 `extra` 和 `missing` 均相对于自动参考，可能反映参考遗漏、预测错误或切分差异。主体只有正例。六字段评分不覆盖 `what`、`scope`、`refs` 或同款内规则的要件配对，不能据此估计全国法律的语义正确率。

## 复现和独立复核

使用项目锁定的 Lean 版本。在仓库根目录执行。将镜像路径替换为本地路径，固定提交见[参考集说明](element-reference.md)。

```sh
lake build CnLawNational
python scripts/element_reference.py --mirror /path/to/china-law --check
python scripts/evaluate_elements.py --mirror /path/to/china-law --check
```

`verify_national.py` 在内核审计后自动执行离线 `--check`。需要更新报告时用 `--write` 代替 `--check`。更新参考规则或语料时先冻结参考集，再读取预测并记录差异。

```sh
python scripts/evaluate_elements.py --blind > blank.jsonl
python scripts/evaluate_elements.py --reviewed adjudicated.jsonl > reviewed.json
```

第一条命令仅导出 1,800 个主样本的原文、定位、日期和空表。两位复核者可分别标注，再对分歧形成裁定。每行保留全部定位和原文，将 `review_id` 填为可追溯的裁定记录编号，把六个 `null` 改为[字段定义](element-reference.md)中的字符串数组。无值填 `[]`，待定项保持 `null` 直到裁定。第二条命令要求每一款恰有一份完整裁定。若漏款、重复、换版、改文、缺项或出现非法模态，程序拒绝计分。结果仅写入标准输出。复核人的独立性和裁定来源应由维护者核实。
