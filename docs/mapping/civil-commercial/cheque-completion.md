---

## 票据法 · 支票必记事项、授权补记与行为限制

[《票据法》2004年8月28日修正本](https://www.nfra.gov.cn/cn/view/pages/ItemDetail.html?docId=879935)（`cn_03_009`）与中国人民银行[《支付结算办法》](https://www.pbc.gov.cn/zhengwugongkai/attachDir/2025/11/2025111818072979794.pdf)（银发〔1997〕393号，1997年12月1日起施行）共同适用时，按同一张境内纸质支票、同一检查时点核对。[模型与引文](../../../CnLaw/Semantics/CivilCommercial/NegotiableInstruments/ChequeCompletion.lean)位于 `CnLaw.Semantics.ChequeCompletion`。

| 条款 | 如何核对 | 公开定理 |
| --- | --- | --- |
| 第84条 | 核对支票字样、无条件支付委托、确定金额、付款人名称、出票日期、出票人签章。确认缺一项即命中本条缺项条件，全部确认才排除；仅缺收款人不命中。 | `required_gap_iff`、`complete_iff` |
| 第85条 | 金额空白时，获授权可以补记，实际补记前仍不得使用。授权待核也不消除禁令。 | `amount_authority_iff`、`blank_amount` |
| 第86条第1款 | 收款人空白且获该项授权才能据此补记。填名无法修复缺少付款人等第84条缺项。 | `payee_authority_iff`、`payee_entry_effect` |
| 《支付结算办法》第119条 | 金额或收款人任一仍空白，均不得背书转让和提示付款。刚补完金额时，若收款人记载待核，此项限制也待核。 | `settlement_bar_iff`、`after_amount_entry` |

第84条缺项与第85条补记机制可能同时涉及金额空白。模型保留两个判断，未裁定补记前后票据的最终效力。争议记载作待核处理。排除特定禁令不代表可兑付，提示期限、追索及其他限制另查。
