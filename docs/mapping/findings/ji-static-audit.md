# 法条与 Lean 4 声明映射：两高司法解释全量静态体检（727 目录）

> 本分片由 `python scripts/sync_registry.py --sync-mapping` 自动汇总至 [`docs/legal-mapping.md`](../../legal-mapping.md)。

## 两高司法解释全量确定性静态体检与 Lean 4.36.0 内核证明（M3.2 收口）

在完成 310 部全国性法律与 716 部国务院行政法规的确定性静态体检后，本项工作将零大模型静态体检流水线完整推广至固定镜像 `lexifina/china-law@8cfb75cfc5` 下的全部 **727 个最高人民法院与最高人民检察院司法解释目录**（最高人民法院 681 件、最高人民检察院 46 件，另排除 180 个历史目录树）。经过逐目录效力核对并前置排除 137 件已废止目录（含 6 件经官方公告核实的镜像漏标已废止目录）、7 件旧版/旧名被取代目录及 7 件日期待核目录后，共对 **576 件现行有效司法解释**（最高法 536 件、最高检 40 件；含 366 件分条式、203 件全文/批复式与 7 件罪名补充规定表，合计 **9,016 条 / 14,160 款** 及 **3,451 行**序言、全文与附件正文）实施了全量静态核验，并在 250 处已知缺陷变异注入基准上取得 **100.0%（250/250）** 精确召回率。

全部 **71 项**可由算术与登记表严格判定的静态结论已生成纯 Lean 4.36.0 内核证明证书 [`CnLaw/Generated/JudicialInterpAudit.lean`](../../../CnLaw/Generated/JudicialInterpAudit.lean)（采用 32 条分块 `list_all_append` 构造，零 `sorry`、零 `admit`、零 `native_decide`、零 `maxRecDepth`、零自定义公理，全部 **8 条公开定理**仅依赖标准公理 `{propext, Classical.choice, Quot.sound}`）；其余 **9 项**机构改革前旧称线索按规范标为 `mechanical` 留待人工区分现行适用与历史引述。

- **完整报告与机读数据**：[全量静态体检报告](../../../reports/ji_static_audit.md) · [标准化 CSV 清单](../../../results/ji_static_audit/faults.csv) · [JSONL 明细](../../../results/ji_static_audit/faults.jsonl) · [统计摘要](../../../results/ji_static_audit/summary.json) · [审计脚本](../../../scripts/ji_static_audit.py)

### 检出分类与 Lean 4 定理索引（`CnLaw.Generated.JudicialInterpAudit.*`）

| 核验维度 / 缺陷类别 | 判定依据 | 实测数量 | 关键发现摘要 | 对应 Lean 4 公开定理 |
| --- | --- | ---: | --- | --- |
| 镜像两高机构守恒 | `proved` | 681 + 46 = 727 | 最高人民法院 681 个与最高人民检察院 46 个目录严格相加等于镜像全部 727 个司法解释目录 | `court_partition_sound` |
| 镜像四态效力守恒 | `proved` | 576 + 7 + 137 + 7 = 727 | 现行扫描、旧版/更名取代、已废止与日期待核四态互斥且严格守恒 | `catalog_partition_sound` |
| 已废止规范登记表时效 | `proved` | 48 部 | 全部 48 部已明文废止全国性法律与旧条例的废止日期均不晚于基准日 `2026-12-12` | `repealed_registry_dates_valid` |
| 援引已废止上位法（`refToInactive`） | `proved` | **17 处** | 涵盖 2026-08-15 随《生态环境法典》第 1242 条废止的旧环保单行法（如《环境侵权解释》《矿业权解释》及《民诉法解释》第 282 条），以及《船舶碰撞规定》2020 年修正后仍遗留在第 3 条第 2 款的《民法通则》援引等 | `all_repealed_citations_verified` |
| 跨层级/解释内条号越界（`danglingRef`） | `proved` | **0 处** | 4,310 处显式引用中无条号越界，与 `scripts/judicial_links.py` 独立统计一致 | `all_dangling_out_of_range_verified` |
| 跨层级上位法款号悬空（`danglingRef`） | `proved` | **50 处** | 集中反映 2014–2025 年多部主干法律修订重排条号后的未同步漂移：《民事诉讼法》19 处、《反不正当竞争法》13 处、《公司法》6 处、《刑事诉讼法》4 处、《海商法》2 处、《仲裁法》2 处及《刑法》《专利法》《行政诉讼法》《行政处罚法》各 1 处（32 条分块证明） | `all_dangling_para_verified` |
| 解释内条号跳号（`designationGap`） | `proved` | **0 处** | 366 件分条式现行司法解释（9,016 条）内部编号完整连续，无跳号或重号 | `all_numbering_gaps_verified` |
| 成对标点失衡（`punctuation`） | `proved` | **4 处** | 包括《农村集体土地行政案件规定》第 14 条 `《中华人民共和国行政诉讼法>`、《确定罪名的补充规定（七）》第 299 条 `（《刑法修正案（十》）` 以及 2 处附件全半角括号混用 | `all_punctuation_imbalances_verified` |
| 机构改革前旧称（`staleName`） | `mechanical` | **9 处** | 如《北京金融法院案件管辖的规定》第 6/10 条“中国银行保险监督管理委员会”、《劳动争议解释（二）》第 17 条“国务院安全生产监督管理部门”等，标为机械线索供复核 | —（`mechanical`） |

> 本批次同时定位并前置隔离了 12 项上游镜像勘误与切分边界（包括 6 件镜像漏标废止目录、1 件更名旧版重复目录、《刑诉法解释》附件 1 实含第 181–655 条续编正文、《专利侵权解释（二）》混入 30 个 `-2`/`-3` 打包修正文件，以及 3 处无条号通知被误切条号文件），详见 [报告第五节](../../../reports/ji_static_audit.md)。
