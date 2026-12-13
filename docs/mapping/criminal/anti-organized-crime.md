---

## 反有组织犯罪法 · 紧急措施与协助责任

[《中华人民共和国反有组织犯罪法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_585ed2375e814e0e89d604acc1e25918.html)（2021-12-24 通过，2022-05-01 施行）。第27条第二款、第71条引句与 `lexifina/china-law@8cfb75cf` 一致。模块 `CnLaw.Semantics.Criminal.AntiOrganizedCrime.Emergency`，定理前缀 `CnLaw.Semantics.AntiOrganizedCrime`。

| 条款 | 核验场景与边界 | 定理 |
| --- | --- | --- |
| 第27条第二款 | 公安机关核查黑社会性质组织犯罪线索，发现有关涉案财产有灭失或转移的紧急风险，且获设区的市级以上公安机关负责人批准。仅县级批准不够。拟定期限可为 172800 秒，增加一秒即超限。 | `permission_iff` |
| 第27条第二款 | 已采取措施的期限届满、达到 48 小时或适用情形消失，任一触发立即解除。即使情形未定，60 秒期限到第 60 秒也须解除。 | `release_iff`、`pending_iff` |
| 第71条转引第27条 | 紧急止付、临时冻结在协助清单中，临时扣押仅在紧急措施清单中。依第27条采取时，金融机构等相关单位未协助，公安机关应责令改正。 | `scope_difference`、`correction_iff` |
| 第71条 | 拒不改正才并罚。单位 5000000 至 20000000 分，直接负责的主管人员和其他直接责任人员每人上限 5000000 分。越界一分即不符。金额合界且其他要件成立时，拒不改正未定仍为未定。 | `fine_iff`、`refusal_pending` |

时间从采取时按已核定整秒计，不作截断。零秒立即届满。仅验个人明文上限，零分通过上限比较不表示可处零元罚款。未建模严重情节下建议处分的裁量。待复核第71条转引中批准或期限有瑕疵对相关单位责任的影响。清单差异本身不足以认定缺陷。

[《公安机关反有组织犯罪工作规定》第30条](https://gat.hunan.gov.cn/gat/ztzl2/fzyd/flfg/202208/t20220831_28412855.html)（2022-10-01 施行）另要求符合立案条件时在届满前立案侦查并办理冻结、扣押手续。解除判断仅针对原紧急措施，未判断后续措施效力。

**既有线索补登记** · [#1718](https://github.com/lean-cn-law/lean-cn-law/pull/1718) 的 `CnLaw.Findings.NationalAudit.CriminalProcedural.antiOrganizedCrime_art36_art37_evil_force_ringleader_omitted` 按第37条登记一次，交叉引用第36条。线索 `4dd33cb53ecf` 仅比较恶势力组织首要分子的身份标签。第36条减刑另有刑种、刑期条件，假释另款规定。第37条未明列该身份，不能据此排除其他通知依据或认定立法遗漏。
