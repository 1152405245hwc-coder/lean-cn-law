# 从已有专题证明追溯全国法律

[English](../../en/topics/cross-department/findings-coverage.md) · [证据清单](../../../data/semantic_coverage/findings.json) · [全国法律版本索引](../../../reports/national_300_skeleton_index.json)

下表从既有 Findings 模块选取代表定理。每个模型都把法条中的条件、程序或数值关系写成可核验的规则，再对一组输入证明性质。仅列条号、比对字符串或展示单个数值的结果不计入本表。

点击条号可查看定理及其前提。表中只登记专题所涉及的法律，全部条款的完成度及候选问题的法学定性另行评估。含修法方案的定理应分开阅读现行规则和假设规则。

| 法律 | 版本生效日 | 代表条号 | 模型范围 |
|---|---|---|---|
| 地方各级人民代表大会和地方各级人民政府组织法 | 2022-03-12 | [27](../../../CnLaw/Findings/NationalZ3Discoveries.lean#L53) | 常委会委员差额名额何时有整数解（第 27、29 条） |
| 城市居民委员会组织法 | 2026-01-01 | [26](../../../CnLaw/Findings/NationalAudit/Constitutional.lean#L346) | 只计居委会召集的补选时，从全体去职状态能否恢复 |
| 中国人民解放军选举全国人民代表大会和县级以上地方各级人民代表大会代表的办法 | 2021-04-30 | [19](../../../CnLaw/Findings/NationalZ3Discoveries.lean#L85) | 军人代表大会选举单席位时的候选人数约束 |
| 监察法 | 2025-06-01 | [56](../../../CnLaw/Findings/NationalAudit/Constitutional.lean#L100) | 既有模型将一个月简化为 30 日。此处仅用未收到复审决定的分支，结论与月长无关 |
| 海商法 | 2026-05-01 | [58](../../../CnLaw/Findings/NationalAudit/CivilCommercial.lean#L166) | 按第 57 条通常限额计算时，复合损害限额与单纯迟延限额的大小关系 |
| 证券投资基金法 | 2015-04-24 | [119](../../../CnLaw/Findings/NationalAudit/CivilCommercial.lean#L115) | 第 1、2 款两组罚款区间。违法所得按整元输入 |
| 农村集体经济组织法 | 2025-05-01 | [22](../../../CnLaw/Findings/NationalAudit/CivilCommercial.lean#L615) | 仅按理事会召集规则考察首次选举的可达性（第 22、27、29 条） |
| 药品管理法 | 2019-12-01 | [117](../../../CnLaw/Findings/NationalAudit/Administrative.lean#L128) | 劣药零售与特定中药饮片两个分支的罚款上限，货值按整元输入 |
| 测绘法 | 2017-07-01 | [65](../../../CnLaw/Findings/NationalAudit/Administrative.lean#L169) | 第 2 款按违法所得计罚与第 1 款未登记罚款上限，按整元比较 |
| 公务员法 | 2019-06-01 | [95](../../../CnLaw/Findings/NationalAudit/Administrative.lean#L274) | 直接申诉期限届满、复核决定尚未收到时的两个入口 |
| 治安管理处罚法 | 2026-01-01 | [27](../../../CnLaw/Findings/NationalAudit/Administrative.lean#L45) | 只比考试秩序两档的明示罚款数额，按整元计，不评价拘留轻重 |
| 出境入境管理法 | 2013-07-01 | [60](../../../CnLaw/Findings/NationalAudit/Administrative.lean#L195) | 延长至 60 日的情形，查清身份日期如何影响届满日 |
| 核安全法 | 2018-01-01 | [28](../../../CnLaw/Findings/NationalAudit/Administrative.lean#L214) | 延期申请时间与假定设计寿期的关系（第 27、28 条） |
| 医师法 | 2022-03-01 | [16](../../../CnLaw/Findings/NationalAudit/Administrative.lean#L318) | 仅看第 2 项中刑罚执行完毕后两年的分支，按年比较 |
| 预备役人员法 | 2023-03-01 | [53](../../../CnLaw/Findings/NationalAudit/Administrative.lean#L523) | 第 53、54 条年限与年龄前提的重叠，不处理各项其他条件 |
| 广告法 | 2021-04-29 | [44](../../../CnLaw/Findings/NationalAudit/Economic.lean#L892) | 弹窗广告正常使用、一键关闭与第 62 条列举行为的对应 |
| 反洗钱法 | 2025-01-01 | [55](../../../CnLaw/Findings/NationalAudit/Economic.lean#L370) | 分档罚款下限与前档上限的关系，涉案金额按整元输入 |
| 石油天然气管道保护法 | 2010-10-01 | [42](../../../CnLaw/Findings/NationalAudit/Economic.lean#L841) | 停运后的防护与备案义务对照第 50 条第 7 项 |
| 船舶吨税法 | 2018-10-26 | [9](../../../CnLaw/Findings/NationalAudit/Economic.lean#L451) | 普通税率下两种执照的免税门槛，仅看净吨位为 4 至 23 的整数（第 4、9 条及税率表） |
| 资源税法 | 2020-09-01 | [4](../../../CnLaw/Findings/NationalAudit/Economic.lean#L302) | 第 3、4 条从价与从量比较，数学模型允许零单价，不裁定实际适用税率 |
| 关税法 | 2024-12-01 | [14](../../../CnLaw/Findings/NationalAudit/Economic.lean#L594) | 存在暂定税率时配额内外两种选率规则的比较（第 13、14 条） |
| 矿山安全法 | 2009-08-27 | [37](../../../CnLaw/Findings/NationalAudit/Social.lean#L195) | 有人员伤亡的一般事故调查主体，对照《生产安全事故报告和调查处理条例》第 19 条 |
| 特种设备安全法 | 2014-01-01 | [69](../../../CnLaw/Findings/NationalAudit/Social.lean#L121) | 应急预案与演练两项义务对照第 83 条第 6 项 |
| 反家庭暴力法 | 2016-03-01 | [31](../../../CnLaw/Findings/NationalAudit/Social.lean#L293) | 按连续日序比较保护令复议期限和送达日，不含期间顺延 |
| 境外非政府组织境内活动管理法 | 2017-11-05 | [31](../../../CnLaw/Findings/NationalAudit/Social.lean#L213) | 平年中主管单位意见与年报报送日期的先后限制 |
| 生态环境法典 | 2026-08-15 | [1226](../../../CnLaw/Findings/NationalAudit/Ecological.lean#L198) | 逾期清缴碳配额的计罚基数分别按单价和总额解释 |
| 森林法 | 2020-07-01 | [77](../../../CnLaw/Findings/NationalAudit/Ecological.lean#L62) | 采伐许可证相关罚款的无所得分支与倍数上限 |
| 草原法 | 2021-04-29 | [69](../../../CnLaw/Findings/NationalAudit/Ecological.lean#L88) | 旅游破坏植被时以前三年平均产值或违法所得计算罚款上限 |
| 矿产资源法 | 2025-07-01 | [64](../../../CnLaw/Findings/NationalSweepDiscoveries.lean#L261) | 未取得采矿权开采的定额与倍数罚款上限 |
| 野生动物保护法 | 2023-05-01 | [55](../../../CnLaw/Findings/NationalZ3Discoveries.lean#L202) | 违法交易服务的罚款上限在分档点附近的变化 |
| 水土保持法 | 2011-03-01 | [51](../../../CnLaw/Findings/NationalAudit/Ecological.lean#L71) | 采集等行为的无所得分支和倍数上限，仅看不转用草原法的情形 |
| 反间谍法 | 2023-07-01 | [62](../../../CnLaw/Findings/NationalAudit/CriminalProcedural.lean#L220) | 按四项事实输入检查财物处置分支的覆盖 |
| 农村土地承包经营纠纷调解仲裁法 | 2010-01-01 | [34](../../../CnLaw/Findings/NationalAudit/CriminalProcedural.lean#L507) | 以申请人缺席视为撤回为前提，对照反请求与缺席裁决（第 34、35 条） |
