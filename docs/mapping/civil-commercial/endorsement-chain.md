---

## 票据法 · 被背书人补记与转让背书的连续性

[《中华人民共和国票据法》](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=10593)（2004-08-28 修正施行，`cn_03_009`）第30、31条，结合[最高法票据纠纷规定](https://cicc.court.gov.cn/html/1/380/385/12842.html)（2020 年修正，2021-01-01 施行）第48、49条。模块 `CnLaw.Semantics.CivilCommercial.NegotiableInstruments.EndorsementChain`，定理前缀 `CnLaw.Semantics.NegotiableInstruments.EndorsementChain`。

| 条款 | 核验问题与边界 | 定理 |
| --- | --- | --- |
| 第30条、规定第48条 | 背书人记名，或留白交付后持票人亲自在被背书人栏补记自己的名称。补记他人名称、原记名和补记并存时暂停认定。 | `name_iff`、`own_name`、`other_name`、`conflicting_records` |
| 第31条、规定第49条 | 第一背书人为票载收款人，末位被背书人为持票人。仅一手仍查两端。无背书时不能据此路径证明。 | `empty_not_proof`、`single_iff`、`wrong_first`、`wrong_last` |
| 第31条第2款 | 非空前段末位被背书人与下一手签章人应一致。断点之后追加任意多手仍无法衔接。 | `append_one_iff`、`broken_prefix`、`mismatched_middle` |
| 第30、31条、规定第48、49条 | 逐手核对时，依法自填本名与原记名可以互换。首手留白、次手记名时，补记者、所填名称和次手签章人须一致。 | `self_fill_anywhere`、`fill_between` |

**反例。** 收款人 1 转给 2，2 留白交付给 3，3 补记本名再转给 4，结果为 `some 4`。若由 9 补写 3，或留白未补，结果均为 `none`。若 1 转给 2 后下一手直接由 3 签给 4，仅凭首尾相符也不能证明连续。

**证据边界。** 限两份文本共同适用的境内普通纸质汇票转让背书。交付、可转让性、票面签章形式、完整顺序和身份同一性均须另核。以同一套编号标识各方，输出与 `some 持票人编号` 相等才通过。空白、断链或记录不足均不据本模型证明，不等于无权。其他合法方式取得须依法举证。委托收款、质押、善意、签章真实性及实体权利归属另查。
