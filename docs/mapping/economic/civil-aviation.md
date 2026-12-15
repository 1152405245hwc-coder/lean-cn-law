---

## 航空运输中的异议期限、受领人与索赔诉讼限制

[《中华人民共和国民用航空法》](https://www.caac.gov.cn/XXGK/XXGK/FLFG/202512/t20251227_229597.html)（2025年12月27日修订，[2026年7月1日施行](https://www.caac.gov.cn/XWZX/MHYW/202512/t20251228_229598.html)）。全国目录 `cn_05_024`，以施行日定位。2026年12月14日将民航局第50、51、142、148条按镜像 Markdown 格式还原，四个 Git blob 均与 `lexifina/china-law@8cfb75cf` 一致，无异文。

新增模块及命名空间 `CnLaw.Semantics.Economic.CivilAviation.Objections`。限本章适用、旅客或收货人及承运人身份已核定的场景。同一运输的损失和延误分别核验。

| 条款 | 模型与公开定理 | 改变结论的事实 |
| --- | --- | --- |
| 第142条第2款 | `timing`、`loss_iff`、`loss_window` | 损失须在发现后提出。收到后第7日两类均未超期，第8至14日只有货物未超期，第15日两类均超期。发现不重启期间。 |
| 第142条第2款 | `delay_iff`、`missing_clock` | 延误按交付处置计，第21日仍及时，第22日超期。收到日数不能替代交付处置日数。起点未核则待定，已确认不在发现后提出的损失异议仍不满足条件。 |
| 第148条 | `recipient`、`recipient_difference` | 异议向缔约或实际承运人提出同效。第123条指示仅向缔约承运人发出才符合对象要求。是否属该指示未定时，对实际承运人保留未定。 |
| 第142条第2至4款及第148条 | `compliant_iff`、`compliant_precludes_bar` | 一次异议须同时及时且书面。同一事项有一次合规记录即可排除第4款限制。 |
| 第142条第4款 | `claimBar`、`bar_iff`、`bar_excluded_iff` | 期满后确认未按期异议且排除承运人欺诈才触发限制。欺诈成立独立排除限制，欺诈待核且已逾期则待定。 |

以事件日为0，输入经核定的计期日数，不裁定顺延、未交付时的救济、第1款初步证据效力或第143条时效。一次不合规不能证明从未及时提出。仅有期内口头异议时，书面条件不满足，其对第4款的效果待法学复核，未核时按期异议事实传未定。排除限制不保证胜诉。未发现新增确定缺陷，尚无独立 Norm 对照。

补登记 [#1718](https://github.com/lean-cn-law/lean-cn-law/pull/1718) 的 `CnLaw.Findings.NationalAudit.Economic.civilAviation_art50_art51_single_pilot_no_deputy`，按第50条登记一次，第51条交叉引用。仅一名驾驶员且不需其他空勤人员时，机长飞行中失能的次席代理问题见[复核线索 #64](../../../reports/national_300_semantic_audit/05_economic.md#L814)。原证明仅说明单元素名单无第二人，不证明所有替代机制缺失。
