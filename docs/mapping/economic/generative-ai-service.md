---

## 生成式人工智能服务管理暂行办法：适用范围、训练数据与提供者义务

[《生成式人工智能服务管理暂行办法》](https://www.gov.cn/zhengce/zhengceku/202307/content_6891752.htm)（国家互联网信息办公室等七部门令第15号，2023年7月10日公布，2023年8月15日施行，共24条，现行有效）。
模块 `CnLaw.Semantics.Economic.ArtificialIntelligence.GenerativeAIService`，命名空间 `CnLaw.Semantics.Economic.ArtificialIntelligence`。法源使用待登记键 `cac-genai-2023`，尚未进入全国法律骨架及 Norm IR，本模型不伪造 `cn_` 编号；后续接入 corpus/Norm 后另行独立对照。因 `data/semantic_coverage` 的 `law_id` 目前只接受全国法律骨架编号，本专题暂不创建覆盖分片，待该办法接入骨架后补登本页全部公开定理。本专题只做正面规则核验，不主张存在立法缺陷。

| 条款 | 核验场景与结论 | 公开定理 |
| --- | --- | --- |
| 第2条 | 第1款须同时利用生成式人工智能技术并向境内公众提供所列内容服务。第2款特别规定仅在已进入服务范围时就特定活动优先，不并入第3款不适用。第3款仅排除研发、应用技术而未向境内公众提供服务的活动。公开事实未核定时不能确认进入范围。 | `scope_iff`、`specialRules_iff`、`excluded_iff`、`scope_service_undetermined`、`specialRules_preserve_scope` |
| 第7条 | 五项列明条件（数据与基础模型合法来源、不侵害知识产权、个人信息同意或其他法定情形、质量措施、其他法律行政法规及监管要求）并列，须全部成立才确认训练处理合规。未核定不返回合规；缺少完整事实记录返回未定。 | `lawfulTraining_iff`、`lawfulTraining_undetermined`、`trainingDecision_none`、`trainingDecision_some_iff` |
| 第8条 | 提供者在研发中进行数据标注时，同时触发清晰可操作规则、质量评估与抽样核验、标注人员培训监督三项义务。 | `annotationDuties_iff` |
| 第9条 | 提供者承担网络信息内容生产者责任、网络信息安全义务；仅在涉及个人信息时另承担个人信息处理者责任；存在注册使用者时触发服务协议义务。 | `providerDuties_iff` |
| 第10条 | 提供者同时触发公开适用人群场合用途、指导理性依法使用、防范未成年人沉迷三项义务。 | `disclosureDuties_iff` |
| 第11条 | 提供者未收集非必要个人信息、未非法留存、未非法提供时确认三项限制满足；收到请求时触发第2款受理处理义务。第2款明列查阅、复制、更正、补充、删除五类请求，已完成非动作枚举映射。 | `personalInfoStatus_iff`、`coveredRequestKinds_complete`、`requestHandling_iff` |
| 第12条 | 提供者对落入《互联网信息服务深度合成管理规定》标识范围的图片、视频等生成内容触发标识义务；标识方式与“等”字范围不复制该规定。 | `labelingDuty_iff` |
| 第14条 | 第1款发现违法内容触发停止生成、停止传输、消除、模型优化整改、报告五项义务。第2款发现使用者违法活动触发依法依约处置、保存记录、报告三项义务；措施梯度由法律和协议决定，不强制同时采取全部措施；两链触发条件独立。 | `contentResponse_iff`、`contentResponse_spec`、`userResponse_iff`、`userResponse_spec`、`art14_triggers_independent` |
| 第15条 | 提供者建立投诉举报机制、设置便捷入口、公布流程时限；收到投诉举报时另触发及时受理处理与反馈义务。 | `complaintDuties_iff` |
| 第17条 | 具有舆论属性或社会动员能力的服务同时触发安全评估与算法备案；发生需变更或注销备案情形时另触发变更注销手续。 | `filingDuties_iff` |
| 第21条 | 违反本办法先按上位法律、行政法规处罚；仅在上位法没有规定时进入警告、通报批评、责令限期改正兜底路径，拒不改正或情节严重才暂停服务。治安管理处罚与刑事责任独立于行政处罚路径。 | `liabilityResponse_iff`、`referral_fallback_exclusive`、`suspension_requires_fallback`、`criminal_independent_of_administrative`、`publicSecurity_independent_of_administrative` |
| 第23条 | 法律、行政法规设定行政许可时触发取得许可义务；应取得未取得才构成违反。外商投资合规义务独立触发，不以行政许可要求为前提；许可结果未定不能确认违反。 | `licensingStatus_iff`、`license_breach_requires_unheld`、`license_undetermined_not_breach`、`foreignInvestment_independent_of_license` |

**合成回归**　合成事实固定其余条件只改变一项。第2条：符合服务定义且无特别规定时仅在范围内；特别规定成立时仍在范围内且优先适用但不排除；仅研发应用且未向境内公众提供服务时排除。第7条：五项全成立才合规，一项否定即否定，个人信息依据未定即未定。第11条：三项违法事实均为否定且收到请求时三项限制满足并触发请求处理；非必要收集未定时不确认限制满足。第14条：只发现违法内容时用户处置义务不触发；只发现使用者违法活动时内容报告义务不触发。第17条：有舆论属性但无变更注销情形时仅安全评估和初始备案触发。第21条：无上位法处罚规定且情节严重时兜底与暂停服务成立、转致不成立；有上位法处罚规定时转致成立而兜底与暂停服务不成立，且治安、刑事责任仍可独立成立。第23条：要求许可而未取得时许可违反成立，外商投资义务不因许可事实而触发；取得许可后违反不成立。

**待法学复核**　第2条“另有规定从其规定”与不适用分支的边界、第7条第（三）项仅在训练数据条款内理解“同意或其他法定情形”而不扩张为跨法个人信息合法性标准、第10条“有效措施”与未成年人保护标准、第11条“必要”“非法”“及时”的认定、第14条第2款处置措施梯度与“依法依约”判断、第17条变更注销情形、第21条“法律、行政法规没有规定”“情节严重”及第23条许可设定依据，均须外部核定并待法学复核。未建模第1、3、4、5、6、13、16、18、19、20、22、24条；第12、17条援引的深度合成、算法推荐规定不在此模块复制。尚待全国 corpus/Norm 接入及独立 Norm–Semantics 对照，模型不等于已获采纳的法律解释。
