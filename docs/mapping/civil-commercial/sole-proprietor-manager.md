## 个人独资企业管理人越权，善意第三人与投资人能否同时受保护？

[《中华人民共和国个人独资企业法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_519614134f3c4afa9d7cd373b5491fdb.html)（1999 年 8 月 30 日通过，2000 年 1 月 1 日施行）第 19 条第 2 至 4 款、第 20 条第 6、7 项和第 38 条。[Lean 模型](../../../CnLaw/Semantics/CivilCommercial/SoleProprietorship/ManagerAuthority.lean)限投资人委托或聘用他人管理企业事务。须核实管理人身份、民事行为能力及具体事项。各项事实分别取证，未知不填否定。

| 法条 | 核验内容 | 定理 |
| --- | --- | --- |
| 第 19 条第 2 款 | 签订书面合同、明确委托的具体内容、明确授予的权利范围三项均须满足。书面形式欠缺时，合同成立和效力另查 | `writing_iff`、`authority_unverified` |
| 第 19 条第 4 款 | 投资人的相关职权限制不得对抗善意第三人。第三人身份或善意待查时不能直接确认保护，也不能反推投资人可对抗 | `shield_iff`、`good_faith_pending` |
| 第 20 条第 6、7 项 | 对竞争业务、同本企业订约或交易逐项核验行为和同意范围。允许竞争仍可能禁止自行交易，反之亦然 | `conflict_iff`、`permissions_independent`、`unresolved_consent`、`opposite_outcomes` |
| 第 19 条第 3 款、第 38 条 | 违反管理合同给投资人造成损害才触发该项赔偿。须另核合同义务，不从诚信、勤勉义务或第 20 条的禁令自动推定违约 | `damages_iff`、`causation_unresolved`、`no_damage`、`violation_alone_insufficient` |
| 第 19 条第 4 款、第 38 条 | 已确认超越授权构成违约且造成投资人损害，职权限制仍可能不得对抗善意第三人。因果待查不妨碍单独判断对外保护 | `dual_effect`、`external_and_internal` |

例如管理人超越投资人设定的采购限额与善意供应商交易。对外可认定该限额不得对抗供应商。对内即使已查明违约和投资人损害，仍须查明损害与违约的因果关系。模型不裁断交易效力、投资人损失金额，也不决定第 40 条所列退还财产、赔偿、没收或刑事责任。
