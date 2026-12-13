---

## Hazardous Chemicals Safety Law · Safe-use licensing and liability for unlicensed use

[PRC Hazardous Chemicals Safety Law](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2026/art_4e160e51cc134696a183a5f531f097e5.html) (cn_06_030), adopted 2025-12-27, effective 2026-05-01 under Art. 127. Module `CnLaw.Semantics.Social.HazardousChemicals.SafeUse`, theorem prefix `CnLaw.Semantics.HazardousChemicals`. The text and punctuation of both paragraphs of Art. 48, Art. 100(2) and Art. 71(2)(4) on the State Administration for Market Regulation website match the pinned mirror `lexifina/china-law@8cfb75cf`.

| Provision | Rule and boundary | Public theorems |
| --- | --- | --- |
| Art. 48(1), standards under para. 2 | A chemical enterprise using a prescribed kind in production reaches the licensing threshold at equality. Hazardous chemical producers are excluded even above the threshold. | `duty_iff`, `producer_excluded` |
| Art. 48(1) | If the quantity, standard or comparability is unknown, only a confirmed exclusion defeats this duty. The user is outside the enterprise class, is an excluded producer, uses the chemical outside production or uses a non-prescribed kind. Otherwise the duty remains unresolved. | `missing_quantity`, `missing_exclusion_iff` |
| Art. 100(2) | Read the violation in light of Art. 48. Failure to obtain a required licence triggers both a correction order with a deadline and a fine by the emergency management authority. Failure to correct by the deadline additionally triggers suspension of production for rectification. | `initial_iff`, `suspension_iff` |
| Art. 100(2) | A proposed fine within the inclusive CNY 100,000–500,000 range establishes only compliance with the ordinary amount limits. | `outside_band_iff` |

The model checks one applicable standard within the law’s scope. Quantities use a common period and exact integer scale. With all other conditions satisfied and a synthetic threshold of 10, 9 falls short while 10 and 11 qualify. Both 10000000 and 50000000 fen are in range. Both 9999999 and 50000001 fen fall outside. Unknown licence status precludes affirming suspension even after failure to correct on time. Catalogue selection, aggregation, conversion, mitigation and discretion require separate review.

### Art. 71 backfill

[PR #1718](https://github.com/lean-cn-law/lean-cn-law/pull/1718) supplied `CnLaw.Findings.NationalAudit.Social.hazchem_art71_self_produced_transport_missing_doc`, registered once under Art. 71(2)(4). The earlier model assigns documents to purchases and imports or exports, leaving self-production for own use unmatched. Art. 58(1) references production licences among other documents. The final paragraph of Art. 71 refers to separate administrative rules. Whether such documents suffice for own use remains open. The proof cannot establish that a road transport pass is unavailable. The Art. 124 lead is unregistered.
