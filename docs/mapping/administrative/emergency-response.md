---

## 突发事件应对法 · 虚假信息禁令与责任

[《中华人民共和国突发事件应对法》](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=100335)（2024-06-28 修订，2024-11-01 施行）。第7条第二款、第96条、第97条与固定镜像 `lexifina/china-law@8cfb75cf` 对应正文一致。新增模块 `CnLaw.Semantics.Administrative.EmergencyResponse.FalseInformation`，定理前缀 `CnLaw.Semantics.EmergencyResponse`。

| 条款 | 可核验的判断 | 定理 |
| --- | --- | --- |
| 第7条第二款第一句 | 单位或个人编造有关突发事件的虚假信息，或故意传播该信息，均触及禁令。仅不完整不足以认定虚假。 | `ban_iff` |
| 第7条第二款第一句、第97条 | 同一主体编造但未传播，触及禁令，未满足本条责令改正、给予警告的条件。已确认编造时，传播未定则该条件未定。 | `fabrication_without_spread`、`spread_boundary` |
| 第97条 | 违反本法且传播上述虚假信息，编造或明知任一成立即可。非编造者故意传播时，仍须核实明知。 | `warning_iff`、`knowledge_boundary` |
| 第97条 | 造成严重后果才进入依法暂停业务或吊证分支。另对负有直接责任的公职人员依法处分。基础条件未证成，两项均不能确定触发。 | `suspension_or_revocation_iff`、`discipline_iff`、`no_additional_without_basis` |

**待法学复核**：同一信息、同一行为分别核定违法性、故意与明知。请复核两个分号后的条件能否分别承接基础行为。仅编造未传播的条件差异不推出其他责任豁免，暂不定性为缺陷。未处理政府澄清义务、个案裁量或其他法源竞合。

**补登记**：[PR #1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771) 的 `CnLaw.Semantics.Administrative.FixedFines.Administrative`，前缀 `CnLaw.Semantics.FixedFine.EmergencyResponse`。第96条第一款第一、二项仅在有关单位的相应行为导致较大以上突发事件时计算候选罚款。一般档 5 万至 20 万元，情节特别严重档 20 万至 100 万元，唯一共同金额为 20 万元（`admissible_iff`、`edges1`、`edges2`、`common_positive_iff`）。未覆盖第三、四项或第二款与其他法律的从重比较。
