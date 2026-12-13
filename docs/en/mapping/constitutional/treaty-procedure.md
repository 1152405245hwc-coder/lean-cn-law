---

## Treaty procedure · Signing and handling instruments of ratification and approval

[PRC Law on the Procedure for the Conclusion of Treaties](https://www.mfa.gov.cn/wjb_673085/zfxxgk_674865/zcfg/fl/200403/t20040304_9276665.shtml) (adopted, promulgated and effective 28 December 1990, `cn_02_020`).
Module `CnLaw.Semantics.Constitutional.TreatyProcedure.Instruments`.

Given the applicable paragraph, check a proposed signature and an external procedure separately. The caller verifies the signer's identity, bilateral or multilateral character, instrument and recipient.
`handling` requires completed ratification or approval, action by the Ministry of Foreign Affairs and a listed method.
`signature` checks signing and countersigning. Neither result alone establishes entry into force.

| Provision | Instrument and procedure | Public theorems |
|---|---|---|
| Art. 7(4) | After ratification of treaties and important agreements, exchange instruments with the other party for bilateral instruments or deposit with the depositary State or international organization for multilateral ones. The President signs and the Foreign Minister countersigns. | `ratification_handling_iff`, `ratification_signature_iff`, `countersignature_boundary` |
| Art. 8(2) | After approval of agreements and other instruments of a treaty nature, exchange instruments or mutually notify approval by diplomatic notes in bilateral cases. Deposit with the relevant depositary State or international organization in multilateral cases. Either the Premier or the Foreign Minister may sign. | `approval_handling_iff`, `approval_signature_iff` |
| Both | Unknown completion or ministry involvement remains pending if other conditions hold. The Foreign Minister can sign an instrument of approval alone but cannot replace the President for ratification. One outgoing note does not establish mutual notification. | `pending_iff` |

Two anonymous `example` blocks check diplomatic notes and signer roles only against these lists. Separate checks are needed for Article 10 notification and entry into force, and for domestic notices, declarations and deadlines under Articles 28–29 of the [Measures for the Administration of the Conclusion of Treaties](https://xzfg.moj.gov.cn/law/download?LawID=1477&type=pdf) (State Council Order 756, effective 1 January 2023).
The Lean quotation for Article 8(2) follows the Ministry of Foreign Affairs text, “交存该核准书”. The national mirror (`lexifina/china-law@8cfb75cf`, `法律/缔结条约程序法/第008条.md`) and the repository’s Norm item `i_16` in `N.Constitutional.S020` both read “交存核准书”, omitting the character “该”. Independent Norm comparison and legal review remain pending.

### Earlier findings registered here

All entries below come from `CnLaw.Findings.NationalAudit.Constitutional` in [PR #1716](https://github.com/lean-cn-law/lean-cn-law/pull/1716).
Each theorem has one primary article in the registry. The table gives the wider references. Both `patched` results concern hypothetical amendments. The three leads remain under review.

| Lead and related articles | Original theorems |
|---|---|
| `bd55854f9038` Arts. 2, 5, 6, 8, negotiation, signature and representation for other instruments | `treaty_art5_art6_omits_other_treaty_nature_requiring_art8` |
| `26817f14d20f` Arts. 2, 8, 9, filing or registration of other instruments | `treaty_art9_omits_other_treaty_nature_instrument`, `treaty_art9_patched_covers_other_treaty_nature` |
| `46e71bf5dfa6` Arts. 3, 7, 11, 12, 19, decision makers for accession and acceptance | `treaty_art12_bypasses_npcsc_for_important_multilateral`, `treaty_art12_patched_matches_art11` |
