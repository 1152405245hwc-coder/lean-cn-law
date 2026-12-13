---

## 粮食安全保障法 · 耕地青苗保护与罚款上限

[市场监管总局公布的《中华人民共和国粮食安全保障法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_a42c9f9bfd5c4cdb9b7a4823a204f015.html)（2023-12-29 通过，第74条规定自2024-06-01施行）。第53条第2款、第68条和第70条与固定镜像 `lexifina/china-law@8cfb75cf` 对应正文逐字一致，含标点。

模块 `CnLaw.Semantics.Economic.FoodSecurity.Seedlings`，定理前缀 `CnLaw.Semantics.FoodSecurity.Seedlings`。

| 条款 | 同一行为下改变哪个事实 | 定理 |
| --- | --- | --- |
| 第53条第2款 | 故意、毁坏、在耕地上种植、属于粮食作物青苗须同时成立。第二款未重述第一款的生产者限制。其他要件均未被否定时，故意未明保留待定。 | `ban_iff`、`intent_pending_iff` |
| 第70条前段 | 触及禁令时，县级以上地方人民政府农业农村主管部门须责令停止，即使情节不严重。 | `stop_iff` |
| 第70条后段 | 同一机关在情节严重时可以罚款。无需先行拒不履行，不推定必须罚款。 | `fine_power_iff` |
| 第70条后段 | 只核对正额罚款。须有授权且金额不超过被毁青苗价值五倍。估值缺失时，正额且权限未被排除则待定。 | `positive_iff`、`missing_value` |
| 第70条后段 | 有授权且估值为正才有可通过核对的正额。超过五倍一分即排除。 | `exists_positive_iff`、`above_cap` |

金额以整数分表示。假设已获授权、被毁青苗价值1分，拟罚1、4、5分均符合本条上限，6分超限。0分表示未提出正额罚款，不能由此推导法定最低额。零估值仅作算术测试。情节严重、青苗属性及估价方法待个案核实。未判断第73条第2款参照适用、地域管辖、一般免责或具体裁量。未发现足以认定条文冲突的证据。

**补登记第68条**　[PR #1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771) 的 `CnLaw.Semantics.Administrative.FixedFines.Economic`，定理前缀 `CnLaw.Semantics.FixedFine.GrainInfrastructure`。针对政府投资建设的粮食流通基础设施，法定侵害发生且逾期既未恢复原状也未采取其他补救措施才进入罚款分支（`admissible_iff`）。个人5000至50000元（`edges1`），单位50000至500000元（`edges2`），两档唯一共同正额为50000元（`common_positive_iff`）。保留原模型，不将此条件移用于第70条。
