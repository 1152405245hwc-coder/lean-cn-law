---

## 防洪法 · 紧急防汛期的宣布、清障与财物调用

[《中华人民共和国防洪法》](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=51433)（`cn_05_028`，1998年1月1日起施行，采用2016年7月2日第三次修正本）。第33、41、42、45、52、53、57、58、62条正文逐段对照 `lexifina/china-law@8cfb75cf`，文字和标点一致。
模块 `CnLaw.Semantics.Economic.FloodControl.Emergency`，定理前缀 `CnLaw.Semantics.FloodControl.Emergency`。各项事实可成立、否定或未定。否定只排除本条路径。

| 条款 | 判断及边界 | 定理 |
| --- | --- | --- |
| 第41条第2款 | 有关县级以上人民政府防汛指挥机构可宣布进入紧急防汛期。江河湖泊接近保证水位或安全流量、水库接近设计洪水位、防洪工程设施重大险情，任一即可。均否定时不触发，仅余一项未核定时待定。 | `mayDeclare_iff`、`declaration_edges`、`actor_difference` |
| 第42条第1款 | 河道、湖泊范围内阻碍行洪，防汛指挥机构责令设障者限期清除。逾期且未清除才组织强清，费用归设障者。未逾期或已清除均不进后段。 | `clearance_iff`、`clearance_edges` |
| 第42条第2款 | 紧急防汛期内，壅水、阻水严重的桥梁、引道、码头和其他跨河工程设施可紧急处置。国家防指直接适格，流域或省级防指须获其授权。授权不明保留待定，不要求先逾期。 | `disposal_iff`、`clearance_edges` |
| 第45条第1款 | 防汛指挥机构在紧急防汛期内，因防汛抗洪需要，在管辖范围内调用物资、设备、交通运输工具和人力。具备宣布条件不证明已进入。 | `mobilization_iff`、`declaration_not_entry` |
| 第45条第2款 | 依前款实际调用的财物，以汛期结束为及时归还的时间条件。损坏或无法归还属于适当补偿或其他处理的事由。损坏但可归还时两项可并存。不计算补偿到期日、方式或数额。 | `aftercare_iff`、`aftercare_edges` |

**法学复核线索**（暂列 `interpretiveGap`，待复核）。[《中华人民共和国防汛条例》第23条](https://xzfg.moj.gov.cn/front/law/detail?LawID=1586)（2011年1月8日第二次修订，[正文](https://swj.sz.gov.cn/xxgk/zfxxgkml/lsgd/zcfg/content/post_2946475.html)）列县级以上地方人民政府，并规定报告。固定江河接近保证水位且情况紧急，分别输入仅具指挥机构、仅具政府身份，法律与条例的明列主体匹配结果互换。待核对署名、行为归属及报告程序，不能据此断言越权或规范冲突。未裁断水库指标和紧急程度的关系。条例第32条供对照调用善后，待核对汛期未结束时损坏财物的处理时点。未建模交通管制、取土占地或砍伐林木。

### 既有证据补登记

每条定理只登记一次。下列跨条对照以责任条款为登记锚点。沿用原审计假设及复核编号，不据此确认法律缺陷。

| 条款 | 来源与边界 | 定理 |
| --- | --- | --- |
| 第57条 | [#1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771) · `CnLaw.Semantics.FixedFine.FloodRemedy`。指定工程违法、影响行洪且尚可补救，可不罚或罚 1,000,000 至 10,000,000 分，含两端，向外各 1 分越界。 | `admissible_iff`、`edges1` |
| 第52、62条 | [#1718](https://github.com/lean-cn-law/lean-cn-law/pull/1718) · `CnLaw.Findings.NationalAudit.Economic`，下同。#15 在行政处分限公职人员的假设下检验私营主体，不排除其他责任。 | `flood_art52_art62_private_actor_sanction_gap` |
| 第33、58条 | #28 仅核对方案内容遗漏及非平顶房屋两类在既有罚则枚举中的位置。 | `flood_art33_art58_omits_plan_content_and_flat_roof` |
| 第53、57条 | #72 以严重影响防洪、影响行洪、尚可补救同时成立展示分支重叠及假设修法的互斥性。第53条使用影响防洪，原证明未单独核验该条全部条件。 | `flood_art53_art57_severe_yet_remediable_overlap` |
