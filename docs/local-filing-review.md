# 地方立法备案审查与六省市横向比较（M3.6）

[越权备案审查契约](../CnLaw/Semantics/Administrative/FilingReview/LocalUltraViresContract.lean) · [六省市婚育假期对照模型](../CnLaw/Semantics/Social/LocalComparison/SixProvinceFamilyLeave.lean) · [行政法分片映射](mapping/administrative/local-filing-review.md) · [社会法分片映射](mapping/social/six-province-family-leave.md) · [English](en/local-filing-review.md)

我国既有统一的国家法律底线，又允许各省、自治区、直辖市及设区的市因地制宜开展地方立法。对全国人大常委会备案审查工作与跨地区合规实务而言，最核心的一道分界线始终清晰却极难靠人工逐条穷举：**同样是地方规定与上位法或外省规定“不一样”，哪一种属于法律鼓励的合法地方差异，哪一种属于越出授权红线的实质抵触，哪一种又属于条文留白与规范层级落差？**

本专题在纯 Lean 4.36.0 内核中落地了两套相互衔接的可复用模块（合计 **32 条公开定理**，零 Mathlib、零 `sorry`、仅依赖 Lean 标准逻辑公理）：一套面向全国人大常委会备案审查机制的**地方越权审查契约**，另一套以**北京、上海、广东、深圳、浙江、江苏**六省市婚育假期为实证蓝本的**跨省同契约横向比较模型**。

---

## 一、地方立法备案审查契约：把《立法法》与处罚、许可红线写进数学内核

[`LocalUltraViresContract.lean`](../CnLaw/Semantics/Administrative/FilingReview/LocalUltraViresContract.lean)（16 条公开定理）不重复造轮子，而是直接复用仓内已核验的 [`LocalLegislation.lean`](../CnLaw/Semantics/Constitutional/Legislation/LocalLegislation.lean)（《立法法》第 80–90 条）、[`Supervision.lean`](../CnLaw/Semantics/Constitutional/Legislation/Supervision.lean)（第 98–109 条）、[`RecordReview.lean`](../CnLaw/Semantics/Constitutional/Legislation/RecordReview.lean)（第 110–120 条）与 [`WheelchairRegistration.lean`](../CnLaw/Semantics/Administrative/VehicleRegistration/WheelchairRegistration.lean)，将四组高频备案审查红线收束进同一个 Fail-Closed 判定函数 `evaluateFilingReview`：

| 审查维度 | 核验上位法依据 | 契约自动拦截的典型越权情形 | 核心定理 |
|---|---|---|---|
| **立法权限、批准与生效失效** | [《立法法》](https://jtyst.jl.gov.cn/zw_133208/zcfg/flfg/202309/t20230904_8792129.html)（2023 版）第 11、80–82、88、99 条 | 地方性法规侵入第 11 条绝对法律保留；设区的市法规未经省级人大常委会批准即公布；先制地方法规在上位国家法生效当日抵触失效 | `art11_reserved_matter_always_triggers_ultra_vires`、`unapproved_city_regulation_flagged`、`first_mover_displacement_boundary_bridge`、`hierarchy_art99_and_rule_supervision_bridge` |
| **行政处罚设定越界** | [《行政处罚法》](https://www.miit.gov.cn/zwgk/zcwj/flfg/art/2022/art_76d37c09bd594d67b80ec2aa6fababcc.html)（2021 版）第 9、12–14 条 | 地方性法规设定限制人身自由或吊销营业执照；突破上位法处罚行为、种类或罚款上下限（按“分”精确比较）；补充设定处罚缺听证论证或备案说明；部门/地方政府规章无上位法时创设警告/通报批评/限额内罚款以外的重罚或超限额罚款 | `local_reg_never_permits_freedom_or_business_license`、`local_reg_exceeding_upper_penalty_bounds_flagged`、`local_reg_supplemental_penalty_requires_procedure`、`rules_without_upper_law_reject_heavy_penalties`、`local_gov_rule_fine_over_cap_flagged` |
| **行政许可与市场壁垒** | 《行政许可法》（2019 版，见 [`S043.lean`](../CnLawNational/S/Administrative/S043.lean)）第 15、17 条 | 地方设定国家统一资格资质许可、企业设立登记前置许可、限制外地个人企业经营或外地商品进入；省级规章临时性许可超过 12 个月或已有地方性法规；设区的市规章、部门规章及规范性文件创设许可（`unauthorizedLicenseCreator`） | `licensing_art15_prohibited_scope_always_flagged`、`licensing_temporary_one_year_and_city_rule_boundary` |
| **全国底线与权利/户籍门槛** | 《立法法》第 93 条第 6 款、第 99、107–110 条 | 地方压低上位法强制最低底线；地方政府规章或规范性文件无上位法依据减损权利或增加义务；无上位法授权仅以本地户籍排除同住所合格常住居民 | `floor_regression_iff`、`local_gov_rule_unbacked_burden_flagged`、`assessment_taxonomy_partition`、`npcsc_local_reg_supervision_and_citizen_suggestion_bridge` |

### 关键制度设计：严守三类定性与监督主体分工

备案审查契约的核心定理 `assessment_taxonomy_partition` 证明了严格的**三路划分与 Fail-Closed 保护**：

1. **事实未核实绝不静默放行**：只要 `factsVerified = false`，契约一律返回 `pendingVerification` 并标注为 `interpretiveGap`，防止在法源或事实不清时误报“合规”。
2. **明确区分监督主体的改变权与撤销权**：通过衔接 `Supervision.authorized` 与 `RecordReview.intake`，定理 `npcsc_local_reg_supervision_and_citizen_suggestion_bridge` 证明——对与上位法抵触的地方性法规，全国人大常委会依据《立法法》第 108 条第 2 项享有**撤销权**（`annulText`）而非直接修改文本的**改变权**（`changeText`），且公民书面提出的审查建议依法进入常委会工作机构审查通道。
3. **诚实区分合法地方差异与越权冲突**：零瑕疵且事实已核实的条款进入 `lawfulLocalDiversity`（`constructiveLeave`），不把正当的地方探索错打为漏洞。

### 实证基准：议题 `#245`（北京与杭州残疾人机动轮椅车登记户籍门槛对照）

在社区议题 [`#245`](https://github.com/lean-cn-law/lean-cn-law/issues/245) 中，对照了同一组本地长期居住、下肢残疾、持有效残疾人证与合格车辆、全部安全查验合格、仅户籍不同的两名成年申请人：

- **北京公开指南路径**：[《北京市非机动车管理条例》](https://www.bjrd.gov.cn/rdzl/dfxfgk/dfxfg/202512/t20251201_4315157.html)第 14–15、20 条围绕身份、来历、合格证与安全查验设定义务并授权交管部门制定登记办法；2026 年 12 月 2 日版[北京交管局办事指南](https://jtgl.beijing.gov.cn/jgj/93950/jwgk/fjdcgl/744001086/index.html)及[专项登记规定](https://jtgl.beijing.gov.cn/jgj/93950/jwgk/fjdcgl/606505/index.html)则同时列出“本市户籍”条件。将 `WheelchairRegistration.screen` 接入本契约后，定理 `beijing_vs_hangzhou_wheelchair_filing_review_benchmark` 证明：`hukouRequired` 筛出不对称结果（京籍 `some true`、非京籍持居住证 `some false`），触发 `unbackedRightsRestriction` 与 `hukouAccessBarrier` 警示（待复核 `legislativeDefect`）。同时模型严格守住证据边界：仅检视公开指南条件，不推定尚未查见的个案窗口拒办决定。
- **杭州 2026 年修法纠正路径**：在[2025 年全国人大常委会法工委备案审查报告](https://news.bjd.com.cn/2025/12/27/11489497.shtml)指出此类户籍限制不合理并致函研究修改后，杭州于 2026 年 3–4 月完成[地方性法规修订](https://hzdaily.hangzhou.com.cn/hzrb/2026/04/14/article_detail_1_20260414A053.html)并于 6 月出台[杭州市政府令第 355 号](https://zfgb.hangzhou.gov.cn/9/106220263/t109220263064/530493.shtml)（第 8–10 条），改采“住所地 + 居住登记凭证/居住证”路径（`residenceDocumentAlternative`）。接入同一契约后，两名同住所申请人均通过筛查，户籍障碍清零，契约给出 `lawfulLocalDiversity`（`constructiveLeave`）。

---

## 二、六省市婚育假期横向比较：同事实差异与 98 天国家底线不减损

[`SixProvinceFamilyLeave.lean`](../CnLaw/Semantics/Social/LocalComparison/SixProvinceFamilyLeave.lean)（16 条公开定理）以《中华人民共和国人口与计划生育法》（2021-08-20 修正）第 25 条和[《女职工劳动保护特别规定》](https://xzfg.moj.gov.cn/front/law/detail?LawID=343)（国务院令第 619 号，2012-04-28）第 7 条为上位法锚点，将**北京、上海、广东、深圳、浙江、江苏**六地现行有效规则放入同一组家庭与生育事实下自动比对。

### 同一组事实（2026-12-01，已婚，单胎顺产，符合法规生育，子女未满 3 周岁）的六地对照

| 对比项目 | 国家底线 | 北京 | 上海（含沪府规〔2022〕18 号） | 广东（含粤人社规〔2023〕17 号第 9 条） | 深圳（特区旧规废止后适用省条例） | 浙江（含 2024 婚假新规与省卫健委口径） | 江苏（条例底线 / 实施方案） |
|---|---|---|---|---|---|---|---|
| **婚假** | 1–3 天 | 10 日（**工作日**） | 10 天（增加的 7 天**遇法定节假日顺延**） | 3 天（自然日） | 3 天（自然日） | **13 天**（剔除法定休假日与休息日；第 9 条含 1 年内补足） | **13 天**（剔除法定休假日） |
| **一孩顺产总产假** | 98 天（自然日） | 158 日（延长假未载换算口径） | 158 天（60 天生育假**遇法定节假日顺延**） | **178 天**（自然日） | **178 天**（自然日） | 158 天（自然日） | 128 天（条例）/ 158 天（方案，延长部分不计法定休假日） |
| **二孩/三孩顺产总产假** | 98 天 | 158 日 | 158 天 | 178 天 | 178 天 | **188 天**（自然日） | 128 天（条例）/ 158 天（方案） |
| **一孩单胎难产总产假** | 113 天 | 173 日 | 173 天 | **208 天**（自然日） | **208 天**（自然日） | 173 天（自然日） | 143 天（条例）/ 173 天（方案） |
| **男方陪产假/护理假** | 无统一天数 | 15 日（条文写“日”） | 10 天（**遇法定节假日顺延**） | 15 日（自然日） | 15 日（自然日） | **15 天**（不含法定节假日、休息日和职业假） | 15 天（剔除法定休假日） |
| **育儿假（单方/年）** | 支持地方设立 | **5 个工作日** | 5 天（条文写“各 5 天”，实务多按工作日） | 10 日（自然日） | 10 日（自然日） | **10 天**（不含法定节假日、休息日和职业假） | 条例留白（`none`）/ 方案 **10 天**（剔除法定休假日） |

### 机器证明揭示的四项核心法理发现

1. **六地全部严格不减损国家 98 天基础产假底线（合法地方差异 `constructiveLeave`）**：全称定理 `all_six_provinces_never_regress_below_national_floor` 与 `compliant_birth_strictly_exceeds_national_floor` 证明，在任意婴儿数（≥ 1）、顺产/难产与合规生育情形下，六省市总产假不仅全部不低于国家第 7 条底线，而且符合法规 1–3 孩生育时至少高出国家底线 30 天；即使不符合地方计生奖励条件（`compliantBirth = false`），`noncompliant_birth_keeps_national_floor` 也证明国家 98 天基础产假（及广东/深圳粤府令第 227 号的难产 30 天保护）完整保留。经 `maternityFloorReviewAssessment` 接入 `LocalUltraViresContract` 后，六地一致判定为 `lawfulLocalDiversity`（`constructiveLeave`）。
2. **同一套家庭事实在六地分化显著，且“天数”背后藏着六类不同法定日口径**：
   - **孩次与难产分化**：一孩顺产时广东与深圳凭 80 日奖励假以 **178 天**领先（比京沪浙苏方案多 20 天）；二、三孩顺产时浙江凭 90 天延长产假跃升至 **188 天**反超粤深 10 天、领先京沪苏方案 30 天；一孩难产时广东与深圳依据粤府令第 227 号第 11 条难产加 30 天（高于国家 15 天）达到 **208 天**，比其余四地高出 35 天。
   - **法律术语相对性**：同样写着“5 天/10 天/13 天”，广东与深圳经粤人社规〔2023〕17 号第 9 条明文按**自然日**（`calendarDays`）计且不另加；浙江产假按自然日，但浙江婚假（2024 规定第 3 条）及护理假、育儿假（省卫健委口径）均**不含法定节假日与休息日**（`daysExcludingStatutoryHolidaysAndRestDays`）；上海经沪府规〔2022〕18 号第 2 条明文规定增加的婚假、生育假、配偶陪产假**遇法定节假日顺延**（`baseCalendarPlusLocalHolidayExcluded` / `calendarDaysExcludingStatutoryHolidays`），而育儿假正文仅写“各 5 天”（`statutoryDaysUnspecified`）；江苏第 24 条第 3 款及育儿假口径剔除**国家法定休假日**；北京育儿假明文为**工作日**（`workingDays`），婚假经市人社局官方答复亦为工作日，延长生育假与陪产假条文仅写“日”未载换算口径（`statutoryDaysUnspecified`）。此外，对《浙江省婚假规定》（2024-09-27 施行），模型既刻画了施行前一日（2024-09-26）尚未生效的适用闸门（`zhejiang_marriage_leave_2024_effective_boundary`），也单独编码了第 9 条“施行前登记结婚未满一年者可按新规执行或补足至 13 天”的过渡补足规则（`zhejiang_marriage_art9_transitional_catchup`）。
3. **深圳特区旧规废止后的时际与省级对齐**：原《深圳经济特区人口与计划生育条例》已于 2017 年 3 月 21 日废止，原《深圳市计划生育若干规定》已由深圳市人民政府令第 348 号于 2023 年 4 月 6 日废止。定理 `shenzhen_aligns_with_guangdong_after_repeal` 证明，自 2023 年 7 月 1 日（含粤人社规〔2023〕17 号施行）起，在任意相同家庭与生育事实下，深圳四类假期的天数与日口径均与广东完全一致。
4. **反隐藏冲突铁律检出的两处真实规范留白（`interpretiveGap`）**：
   - **浙江第 22 条第 1 款四孩及以上枚举空白**（`zhejiang_fourth_child_extension_gap`）：条例原文写明“一孩延长产假六十天，二孩、三孩延长产假九十天”，对依法生育四孩及以上情形未规定延长天数。模型拒绝私自补填，诚实返回 `none`（`interpretiveGap`），同时证明国家第 7 条基础产假仍无条件成立。
   - **江苏地方性法规底线与《实施方案》两层落差**（`jiangsu_statute_vs_implementing_plan_gap`）：《江苏省人口与计划生育条例》（2021-09-29）第 24 条仅规定延长产假“不少于三十天”（底线 128 天）并将育儿假授权省政府制定办法（条例本身天数留白）；直到 2022 年 2 月 10 日印发的《实施方案》（苏发〔2022〕8 号）第 13 项才明确延长产假 60 天（达 158 天）及父母每年各 10 天育儿假。模型显性拆出 `JiangsuLayer.statuteOnly` 与 `JiangsuLayer.activeImplementingPlan`，把法规文本与政策落地之间的层级落差完整摊开在阳光下。

---

## 三、本地复现与扩展指南

在安装项目锁定版本 Lean 4.36.0 的环境中，可直接单独编译并核验两份模块与全部公理依赖：

```sh
lake build CnLaw.Semantics.Administrative.FilingReview.LocalUltraViresContract CnLaw.Semantics.Social.LocalComparison.SixProvinceFamilyLeave
lake env lean CnLaw/Semantics/Administrative/FilingReview/LocalUltraViresContract.lean
lake env lean CnLaw/Semantics/Social/LocalComparison/SixProvinceFamilyLeave.lean
python scripts/sync_registry.py --check-topic
python scripts/build_defect_ledger.py --check-topic
python scripts/build_site.py --check-topic
```

欢迎地方立法研究者、工会与劳动法实务人员以及形式化贡献者继续沿着 M3.6 轨道，将更多省市的数据条例、物业管理条例、行政处罚裁量基准或社保待遇配套规则接入 `LocalUltraViresContract`，一起把备案审查与跨省法律比较做成公开透明、可一键复验的公共法治工具。
