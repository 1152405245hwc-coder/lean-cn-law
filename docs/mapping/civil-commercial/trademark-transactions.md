---

## 商标法 · 注册商标转让与使用许可

[2019年第四次修正本](https://www.cnipa.gov.cn/art/2019/7/30/art_95_28179.html)自2019年11月1日起施行。限适用该版的交易。[2026年修订本](https://www.cnipa.gov.cn/art/2026/6/26/art_95_206942.html)第87条规定自2027年1月1日起施行，不在本模型内。全国骨架 `cn_03_002`。[模型与引文](../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/TrademarkTransactions.lean)位于 `CnLaw.Semantics.TrademarkTransactions`。

| 条款 | 核对问题与边界 | 公开定理 |
| --- | --- | --- |
| 第42条第1、3款 | 双方签订协议并共同申请才齐备。即使手续齐备，只要容易导致混淆或有其他不良影响，仍应不予核准、书面通知申请人并说明理由。两项均否也不能保证核准。 | `formalities_iff`、`one_party_only`、`refusal_iff`、`complete_but_refused` |
| 第42条第2款 | 逐个核对同一注册人的另一商标。同种商品上的近似商标、类似商品上的相同或近似商标，任一组合成立即须一并转让。注册人不同则不入本款。 | `together_iff`、`similar_goods_same_mark`、`distinct_owner` |
| 第42条第4款 | 核准后看正式转让公告。公告前尚未到取得起点，公告当日即到。仅有核准，确定尚无公告与公告情况不明分别得否定、待核。 | `acquisition_iff`、`approval_alone`、`notice_day` |
| 第43条第2、3款 | 已经许可在商品上使用的，商品须同时标明被许可人名称和产地。已许可且未备案时，对善意第三人不得对抗。善意身份或备案情况待核时，不能仅凭另一条件成立作肯定结论。 | `labelling_iff`、`opposition_iff`、`unrecorded_pending`、`independent_checks` |

第42条第2款仅按明列用语核对。商品关系和标识关系须外部认定，不能把“相同”自动换算成“非近似”。[《商标法实施条例》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/zfjcs/art/2023/art_e2beefeebe194614ac6a1765d8e98fc8.html)第31条第2款将同一种或类似商品与相同或近似商标并列组合，另设限期改正及逾期未改正后果。因此，未命中本款明列组合不代表可以单独转让。条例第69条另规定许可备案期限和材料。

评价日与公告日按同一日历比较，尚无公告或日期未明时不传入比较值。后续权利存续、质量保证与监督、许可备案手续和合同效力另核。备案义务不因没有善意第三人而免除，排除对抗限制也不等于证明可以对抗。
