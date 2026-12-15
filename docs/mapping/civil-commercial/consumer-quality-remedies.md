## 买前知道瑕疵还能主张质量保证吗？收到商品七日后如何选择救济？

[《中华人民共和国消费者权益保护法》](https://www.samr.gov.cn/zfjcj/tzgg/art/2023/art_615af9ed6bcd4974bf853dd2e02bc663.html)（2013 年 10 月 25 日第二次修正，2014 年 3 月 15 日施行）第 23 条第 1、2 款及第 24 条。[Lean 模型](../../../CnLaw/Semantics/CivilCommercial/ConsumerProtection/QualityRemedies.lean)限定为消费者为生活消费购买并已收到的商品。按同一瑕疵和所争救济事项分别取证。

| 条款与场景 | 核验结论 | 证据 |
| --- | --- | --- |
| 第 23 条第 1 款，正常使用下购买前已知瑕疵 | 还要查该瑕疵是否违反法律强制性规定。违反时保证仍在，合法性未定时例外待核。未事先知道则该例外不能成立 | `ordinary_iff`、`known_violation`、`unresolved_legality` |
| 第 23 条第 2 款，另有明示 | 即使已知瑕疵符合前款例外，经营者通过广告、产品说明、实物样品或其他方式表明的质量仍须与实际相符 | `mismatch_iff`、`independent_assurance` |
| 第 24 条第 1 款，有国家规定或有效约定 | 依相应依据核对退货、更换、修理等义务。任一适用时排除默认规则，约定效力未明时不能径用七日规则。商品符合质量要求时四条路径均未触发 | `governing_basis`、`unproved_terms`、`no_quality_failure` |
| 同款，质量不符且两种依据均无 | 期限内可退货，第七日截止前无需另证法定解除条件。过期后符合解除条件可及时退货，不符可要求更换、修理等。解除条件待核则两项均待定 | `default_return_iff`、`seventh_day`、`after_deadline`、`rescission_fork` |
| 同款，末日顺延、材料不齐或日期矛盾 | 顺延至第八日则该日截止前仍在期内，缺少顺延资料时第八日待核，第六日已可确认。末日缺截止信息、行使早于收货、输入末日早于通常第七日均保留未定 | `extension_matters`、`cutoff_matters`、`invalid_dates` |
| 第 24 条第 2 款，退换修产生费用 | 实际依第一款进行退货、更换、修理的，经营者负担运输等必要费用。仅有救济资格不触发费用结论 | `cost_iff`、`eligibility_alone` |

### 事实和时间边界

- 第 23 条第 1 款检查质量、性能、用途和有效期限等应有属性，义务成立和实际缺失分开核对。第 24 条须独立查明不符合质量要求，不能仅凭保证义务或[第 23 条第 3 款举证责任](../../../CnLaw/Semantics/CivilCommercial/ConsumerProtection/Defect.lean)推断。服务及[第 25 条无理由退货](../../../CnLaw/Semantics/CivilCommercial/ConsumerProtection/OnlineReturns.lean)另查。
- 先核对适用的国家规定及当事人约定，冲突和效力有疑问则留待查明。适用[实施条例](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2024/art_0aea188276a44f0baf940ab95ee00e0a.html)（2024 年 7 月 1 日施行）第 18 条时，另查最低期限、安装完成、更换重算、修理期间扣除及退款金额。模型只处理适用普通收货起算的默认七日，不裁判法定解除条件、退货是否及时或个别费用的必要性。
- 依[《民法典》](https://www.stats.gov.cn/gk/tjfg/xgfxfg/202503/t20250312_1958939.html)第 200 至 204、1259 条的通常计日规则，收货次日起算，含第七日截止前。将公历日序、已按法定休假日校正的末日及是否超过适用截止时点送入[期间判断](../../../CnLaw/Semantics/CivilCommercial/GeneralProvisions/CivilTimeLimits.lean)。同日行使须确认收货在先。时间不明填 `none`，已查明没有顺延填收货日加七。
