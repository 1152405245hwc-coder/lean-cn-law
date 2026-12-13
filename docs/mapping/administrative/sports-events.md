---

## 体育法 · 赛事投保、许可、中止与组织者责任

[《中华人民共和国体育法》](https://www.sport.gov.cn/n10503/c24405484/content.html)（2022年6月24日修订，2023年1月1日起施行，`cn_04_025`）。模块 `CnLaw.Semantics.Administrative.Sports.Events`，定理前缀 `CnLaw.Semantics.Sports.Events`。对同一赛事组织者逐项核对，事实分成立、否定、待定。

| 条款 | 判断与边界 | 定理 |
| --- | --- | --- |
| 第90条第2、3款 | 大型赛事须与参与者协商投保体育意外伤害保险，高危险性赛事须投保。两者重叠时，已协商仍可欠缺投保。 | `insurance_iff`、`consultation_insufficient` |
| 第106条第1、3款 | 在目录许可范围内，专业人员、场地器材设施、保障措施三项均须符合要求，还须向县级以上地方人民政府体育行政部门申请。申请不等于取得许可。第3款仅为范围依据。 | `requirements_iff`、`permit_edges` |
| 第106条第2款 | 上述机关自收到申请起，实地核查和批准或不予批准的决定均须在30日内。输入是依法折算的已完成行为计日数，同日为0，29、30可取，任一为31即超限。不换算日历或推定逾期效果。 | `timely_iff`、`review_edges` |
| 第102条第4款、第113条第2项 | 突发事件导致不具备办赛条件时须及时中止。仍未中止时县级以上人民政府应责令中止。迟延后已中止，当前命令条件消失，未及时中止仍可触发处罚。 | `suspension_iff`、`late_stop` |
| 第113条第1至5项 | 未经许可举办应许可的高危险性赛事、上述未及时中止、安全条件不合要求、第4项违反体育道德和赛事规则等行为、未按要求采取保障措施，任一即触发县级以上地方人民政府体育行政部门责令改正并罚款。许可未明不等于无证，也不阻断已证实的其他项。 | `violation_iff`、`no_violation_iff`、`permit_edges` |
| 第113条法律效果 | 普通罚款5,000,000至50,000,000分，含两端，向外1分越界，0表示省略，1分不足。有违法所得即没收，情节严重另禁办1至3年。整月方案12、36可取，11、37不可取。数项并存不推算罚款总额。 | `fine_iff`、`additional_iff`、`sanction_edges` |

[《体育赛事活动管理办法》](https://www.sport.gov.cn/n315/n20001395/c25071703/content.html)（2023年1月1日起施行）第13至15、55条及[第一批目录配套通知](https://www.sport.gov.cn/hgzx/n15154/c25264250/part/25264341.pdf#page=6)供复核。须另核目录附加条件及体育行政部门及其事业单位、单项体育协会主办或承办等排除情形。许可范围不自动决定投保义务。第55条所涉委托执法、跨区域申请、及时性、严重程度及迟延中止的观察时点待个案或法学复核。

**既有证明补登**。第97条第2款登记 [#1716](https://github.com/lean-cn-law/lean-cn-law/pull/1716) 的 `CnLaw.Findings.NationalAudit.Administrative.sports_art97_art98_vacated_award_still_barred_literally`。第98条撤裁是场景，原证明只比较字面阻却和研究补丁，未证明实际救济断绝（复核号 `3633d3080395`）。第116条第1款登记 [#1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771) 的 `CnLaw.Semantics.FixedFine.SportsClosure` 下 `admissible_iff`、`edges1`，限无证经营高危险性体育项目逾期未关闭的10万至50万元罚款。

**文本校勘**。新增7段引文与 lexifina/china-law@8cfb75cf 去除排版换行后一致。补登关联的第98条第1款引句末尾，国家体育总局为“申请撤销裁决：”，镜像为“申请撤销裁决:”。未改旧证明，未新增缺陷定性。
