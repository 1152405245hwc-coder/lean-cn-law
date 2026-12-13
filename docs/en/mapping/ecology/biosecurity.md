---

## Biosecurity Law · Alien species and administrative sanctions

The [Biosecurity Law of the PRC](https://www.mee.gov.cn/ywgz/fgbz/fl/202612/t20261209_1189054.shtml) was adopted on 17 October 2020 and took effect on 15 April 2021. The [amending decision of 26 April 2024](https://www.forestry.gov.cn/c/www/xxyd/559916.jhtml) took effect upon promulgation. The quotations for Article 60(3) and both paragraphs of Article 81 match lexifina/china-law@8cfb75cf.
Module `CnLaw.Semantics.Ecology.Biosecurity.AlienSpecies`, theorem prefix `CnLaw.Semantics.Biosecurity`.

| Provision | Question and result | Theorems |
| --- | --- | --- |
| Art. 60(3) | For both organizations and individuals, the species must be alien, the act established and the relevant approval absent. Negating any element excludes this route. | `ban_iff`, `excluded_iff` |
| Art. 81(1) | Unauthorized introduction entails confiscation of the introduced species and a fine of CNY 50,000–250,000. An out-of-range proposal leaves confiscation unchanged. | `introduction` |
| Art. 81(2) | Unauthorized release or disposal entails an order to recapture or retrieve within a time limit and a fine of CNY 10,000–50,000. | `recovery_cases` |
| Art. 81(1)–(2) | The closed bands intersect only at CNY 50,000. With species and conduct established but approval unresolved, an in-band proposal remains unresolved and an out-of-band proposal fails. | `shared_fine_iff`, `approval_pending` |

Each act is assessed separately in fen. 4,999,999 fen falls below the introduction minimum and 5,000,001 fen exceeds the release and disposal maximum. The common amount implies neither identical measures nor a penalty inversion.
The model reads 擅自 as acting without the relevant approval. The scope and proof of approval await review. No invasive-species listing is required by the model. Permitting procedures, mitigation, jurisdiction and aggregation are outside scope. [Ecology and Environment Code](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2026/art_e81fe47c6817477da98d33f96fdd11a3.html) Article 1213 refers to this law, the Wildlife Protection Law and other legislation. Allocation of powers and concurrent application require separate review.

### Backfilled proofs

- Article 61(3) compared with (2), [#1718](https://github.com/lean-cn-law/lean-cn-law/pull/1718), `CnLaw.Findings.NationalAudit.Ecological.biosecurity_art61_para3_omits_assist_store_possess_use`. The earlier comparison concerns express terms alone. It establishes neither permission nor a legislative defect.
- Article 75(1), [#1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771), module `CnLaw.Semantics.Administrative.FixedFines.Ecology`, namespace `CnLaw.Semantics.FixedFine.Biosafety`. The ordinary fine is optional at CNY 20,000–200,000. Refusal to rectify or serious consequences trigger a mandatory CNY 200,000–2,000,000 fine. The only common positive amount is CNY 200,000. Registered proofs are `admissible_iff`, `edges1`, `edges2` and `common_positive_iff`.
