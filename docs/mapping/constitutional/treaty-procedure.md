---

## 缔结条约程序法 · 批准书与核准书的签署及对外手续

[《中华人民共和国缔结条约程序法》](https://www.mfa.gov.cn/wjb_673085/zfxxgk_674865/zcfg/fl/200403/t20040304_9276665.shtml)（1990年12月28日通过、公布并施行，`cn_02_020`）。
模块 `CnLaw.Semantics.Constitutional.TreatyProcedure.Instruments`。

在已选定适用款次的前提下，分别核对一份文书的签署和一次拟办手续。签署人、双多边属性、文书与对象的对应关系由外部核定。
`handling` 要求相应批准或核准已完成、由外交部办理且方式在该款列举内。
`signature` 单独核对签署及副署。任一核对通过均不能独立证明条约生效。

| 条款 | 文书与对外手续 | 公开定理 |
|---|---|---|
| 第七条第四款 | 条约和重要协定经批准后，双边与另一方互换批准书，多边向保存国或国际组织交存。主席签署且外交部长副署。 | `ratification_handling_iff`、`ratification_signature_iff`、`countersignature_boundary` |
| 第八条第二款 | 协定和其他具有条约性质的文件经核准后，双边可互换核准书或以外交照会相互通知业已核准，多边向有关保存国或国际组织交存。总理或外交部长可签署核准书。 | `approval_handling_iff`、`approval_signature_iff` |
| 两款对照 | 其他要素相符而完成状态或办理机关待核时保留待定。外交部长可单独签署核准书，不能代替主席签署批准书。单方发照会不足以成立相互通知。 | `pending_iff`、`signature_boundary`、`notes_boundary` |

合成回归仅检验上述列举。第十条的通知、生效条件及[《缔结条约管理办法》](https://xzfg.moj.gov.cn/law/download?LawID=1477&type=pdf)（国务院令第756号，2023年1月1日起施行）第二十八、二十九条的国内通知、声明及期限另行核对。
第八条第二款的 Lean 引文采用外交部文本“交存该核准书”。全国镜像（`lexifina/china-law@8cfb75cf`，`法律/缔结条约程序法/第008条.md`）与仓内 Norm（`N.Constitutional.S020` 的 `i_16`）均作“交存核准书”，少一个“该”字。独立 Norm 对照与法学复核尚待完成。

### 补登记原有研究

以下均来自 [PR #1716](https://github.com/lean-cn-law/lean-cn-law/pull/1716) 的 `CnLaw.Findings.NationalAudit.Constitutional`。
登记每条定理只取一个主条号，完整关联见下表。含 `patched` 的两项是假设修补，三项原有线索仍待复核。

| 线索与关联条款 | 原定理 |
|---|---|
| `bd55854f9038` 第2、5、6、8条，其他文件的谈判签署与委派 | `treaty_art5_art6_omits_other_treaty_nature_requiring_art8` |
| `26817f14d20f` 第2、8、9条，其他文件的备案或登记 | `treaty_art9_omits_other_treaty_nature_instrument`、`treaty_art9_patched_covers_other_treaty_nature` |
| `46e71bf5dfa6` 第3、7、11、12、19条，加入与接受的决定机关差异 | `treaty_art12_bypasses_npcsc_for_important_multilateral`、`treaty_art12_patched_matches_art11` |
