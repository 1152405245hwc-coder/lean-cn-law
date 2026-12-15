---

## Negotiable Instruments Law · Completing a blank endorsement and checking continuity

[PRC Negotiable Instruments Law](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=10593), amended and effective 2004-08-28 (`cn_03_009`), Arts. 30 and 31, read with [SPC provisions on negotiable instrument disputes](https://cicc.court.gov.cn/html/1/380/385/12842.html), amended 2020, effective 2021-01-01, Arts. 48 and 49. Module `CnLaw.Semantics.CivilCommercial.NegotiableInstruments.EndorsementChain`, theorem prefix `CnLaw.Semantics.NegotiableInstruments.EndorsementChain`.

| Provision | Testable boundary | Theorems |
| --- | --- | --- |
| Art. 30 and SPC Art. 48 | The endorser names the endorsee, or after delivery with that field blank, the holder enters their own name there. Withhold confirmation for another person's name or competing entries. | `name_iff`, `own_name`, `other_name`, `conflicting_records` |
| Art. 31 and SPC Art. 49 | The first endorser must be the named payee and the last endorsee the holder. Check both ends even for one endorsement. An empty chain supplies no proof on this route. | `empty_not_proof`, `single_iff`, `wrong_first`, `wrong_last` |
| Art. 31(2) | The final endorsee of a nonempty prefix must match the next signer. No number of later endorsements alone can cure an earlier break. | `append_one_iff`, `broken_prefix`, `mismatched_middle` |
| Arts. 30–31 and SPC Arts. 48–49 | A lawful self-entry is interchangeable with the original entry anywhere in the chain. If the first endorsement was delivered blank and the next named, the holder completing the first, the name entered and the next signer must agree. | `self_fill_anywhere`, `fill_between` |

**Counterexamples.** Payee 1 endorses to 2, who delivers to 3 with a blank endorsee field. Holder 3 enters their own name and endorses to 4. The result is `some 4`. If 9 enters the name of 3 or the field remains blank, the result is `none`. If 1 endorses to 2 and the next signer is 3 endorsing to 4, matching endpoints alone cannot establish continuity.

**Evidence.** Only transfer endorsements on ordinary domestic paper bills of exchange under both texts are considered. Verify delivery, transferability, signature formalities, complete sequence and identity separately. Use one identity scheme and compare the result to `some holderId`. A blank, a break or incomplete records cannot prove continuity here. Rights acquired by other lawful means remain subject to separate proof. Collection mandates, pledges, good faith, authenticity of signatures and ultimate entitlement are outside scope.
