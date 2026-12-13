---

## 生物安全法 · 外来物种禁令与行政责任

[《中华人民共和国生物安全法》](https://www.mee.gov.cn/ywgz/fgbz/fl/202612/t20261209_1189054.shtml)于2020年10月17日通过，2021年4月15日施行。[2024年4月26日修正决定](https://www.forestry.gov.cn/c/www/xxyd/559916.jhtml)自公布之日起施行。第60条第3款和第81条两款的引文与 lexifina/china-law@8cfb75cf 一致。
模块 `CnLaw.Semantics.Ecology.Biosecurity.AlienSpecies`，定理前缀 `CnLaw.Semantics.Biosecurity`。

| 条款 | 核验问题与结论 | 定理 |
| --- | --- | --- |
| 第60条第3款 | 单位、个人均适用。外来物种、行为发生和未经相应批准须同时成立。任一要件被否定即排除本款路径。 | `ban_iff`、`excluded_iff` |
| 第81条第1款 | 擅自引进时没收引进的外来物种，并处5万至25万元罚款。拟罚金额越界不改变没收要求。 | `introduction` |
| 第81条第2款 | 擅自释放或丢弃时责令限期捕回、找回，处1万至5万元罚款。 | `recovery_cases` |
| 第81条两款 | 两个闭区间仅在5万元相交。物种与行为已确定而批准待核时，档内金额仍待核，档外金额可排除。 | `shared_fine_iff`、`approval_pending` |

按单个行为核定，金额以分计。4,999,999分低于引进下限，5,000,001分超过释放、丢弃上限。同额不表示措施相同，也不表明存在罚则倒挂。
暂将“擅自”理解为未经相应批准自行实施，待复核批准范围与证据要求。外来物种不附加入侵名录条件。模型不判断许可程序、个案减免、管辖或数行为并罚。[《生态环境法典》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2026/art_e81fe47c6817477da98d33f96fdd11a3.html)第1213条转引本法及野生动物保护法等，具体部门分工与竞合另核。

### 既有证明补登记

- 第61条第3款与第2款对照，见 [#1718](https://github.com/lean-cn-law/lean-cn-law/pull/1718) 的 `CnLaw.Findings.NationalAudit.Ecological.biosecurity_art61_para3_omits_assist_store_possess_use`。仅记录既有明列范围差异，不能据此认定许可或法律漏洞。
- 第75条第1款，见 [#1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771) 的 `CnLaw.Semantics.Administrative.FixedFines.Ecology`，命名空间 `CnLaw.Semantics.FixedFine.Biosafety`。一般档可并处2万至20万元，拒不改正或造成严重后果时并处20万至200万元。登记 `admissible_iff`、`edges1`、`edges2`、`common_positive_iff`，共用正金额仅20万元。
