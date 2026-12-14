## 普通公募基金恰募足两亿份，能否进入验资备案？

[模型](../../../CnLaw/Semantics/CivilCommercial/SecuritiesFunds/PublicOffering.lean)按[《证券投资基金法》2015 年修正本](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_f70635e95c74402c878c9f9a0a362c16.html)与[《公开募集证券投资基金运作管理办法》](https://www.csrc.gov.cn/csrc/c106256/c1653978/content.shtml)（[证监会令第 104 号](https://www.csrc.gov.cn/csrc/c101877/c1029566/content.shtml)，2014 年 8 月 8 日起施行）联核。`sources_live` 检查全国层 S018 的条文定位。[登记分片](../../../data/semantic_coverage/public-offering-thresholds.json)只列法律第 58–60 条。

法第 52 条第 4 项区分基金合同中两种份额数据。以募集期限届满时核实的准予注册数、实募份额、人民币金额和持有人人数为输入。每份分为 `extra + 1` 个最小单位，登记与实募精度相同。金额独立按分计。发起式基金依办法第 12 条第 2 款另行审核，模型不认定其资格或法律豁免。特别规则、数据存疑或口径未定时传入 `review`。这两类均输出 `verifyRegime`，见 `special_iff`。

| 条文 | 普通基金的核验规则 | Lean 证明 |
|---|---|---|
| 法第 58 条、办法第 12 条第 1 款 | 封闭式达到注册规模的 80%，开放式严格超过注册最低份额，持有人至少 200 人。再核不少于两亿份及人民币两亿元。最少单位数取相对门槛与绝对下限的较大者。 | `relative_iff`、`law58_iff`、`filing_iff`、`exact_boundary` |
| 法第 59 条 | 逐笔核验专户存放及募集结束前无人动用。可按批次合并检查，空清单通过也不证明实际收齐。 | `safeguard_violation_iff`、`safeguard_batches` |
| 法第 60 条第 2 款 | 第 58 条所列条件不满足时，管理人以固有财产承担募集债务与费用，届满后 30 日内向投资人返还实缴款加银行同期存款利息。利息为核定输入，债务增加不扣减返还。 | `failure_iff`、`liability_iff`、`no_netting` |

验资备案分支仅表示达到这组条件。第 58 条聘请验资机构、提交报告办理备案的两个十日期间分别从募集期限届满、收到验资报告起算。这里不计算日历期限，也不判断公告是否完成。依第 60 条第 1 款及办法第 13 条，交款成立与备案生效应分开核验，后者另需证监会书面确认。

**民商法待复核 · [#443](https://github.com/lean-cn-law/lean-cn-law/issues/443)**

- 办法第 12 条仍援引法第 59 条。[2012 年修订本](https://www.mofcom.gov.cn/zcfb/zgdwjjmywg/art/2013/art_5100a2f92cc142af911a85a2c94a758b.html)第 59 条对应募集条件，2015 年修正本同一主题见第 58 条。这里按内容衔接，保留原条号供复核。开放式登记最低两亿份，恰募两亿份、两亿元、200 人，即使专户合规也未超过最低份额。`citation_mismatch` 见证机械套用同号条的遗漏。
- 对照审计第 10 项，`equality_changes_result_iff` 和 `open_end_witness` 证明改成含本数仅在恰等登记最低数且所有绝对下限均满足时改变验资结论。若登记最低数低于两亿份，两种读法在满足绝对下限的输入上等价，见 `below_absolute_floor`。封闭式登记 2.5 亿份则两亿份恰达 80%。开放式登记最低两亿份，若允许百分之一份的精度，多募 0.01 份即可跨过相对门槛。
- 若开放式登记最低 199,999,999 份，实募两亿份、200 人、人民币两亿元差一分，仅缺办法的金额下限。第 60 条第 2 款是否连同办法的附加条件一并适用？`additional_iff`、`liability_scope_iff` 和 `liability_scope_witness` 刻画并见证两种读法的分歧。计算按第 58 条明列条件触发，单缺附加下限转入 `additionalFloorMissed`。`none` 表示此处未自动给出责任，仍须复核，不能据此认定免除责任或返还为零。
