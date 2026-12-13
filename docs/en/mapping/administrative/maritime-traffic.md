---

## Maritime Traffic Safety Law · Port clearance, reporting and sanctions

[Maritime Traffic Safety Law of the PRC](https://www.js.msa.gov.cn/art/2021/9/9/art_842_842.html), revised 29 April 2021, effective 1 September 2021 (`cn_04_005`). All five paragraphs of Articles 46 and 104 match lexifina/china-law@8cfb75cf including punctuation. Outside this topic, the mirror has only a heading for Article 113 while the official text includes its body. No quotation or registration relies on Article 113.

Module `CnLaw.Semantics.Administrative.MaritimeTraffic.PortPassage`, theorem prefix `CnLaw.Semantics.MaritimeTraffic.PortPassage`. Vessel has the meaning in Article 117 of this Law. Each query concerns one movement. Facts may be established, negated or undetermined.

| Provision | Effect tested | Theorems |
| --- | --- | --- |
| Art. 46(1) | Vessels on international voyages entering or leaving a port of entry must apply for permission and submit to inspection. The maritime administration must grant or refuse permission within five working days of acceptance. Counts of 0, 4 and 5 are timely, 6 is late, and a missing count remains unresolved. | `application_iff`, `decision_iff` |
| Art. 46(2)–(3) | Foreign vessels temporarily entering waters closed to foreign traffic require permission under State Council rules. Domestic voyages trigger reporting to the maritime administration at either a port or an offshore loading or unloading station, on entry or exit. Reports cover voyage plans, seaworthiness, crewing, passenger and cargo information, among other matters. | `temporary_iff`, `report_iff` |
| Art. 104(1) | For serious unlicensed passage on an international voyage, revoke the certificates of competency of the master and responsible crew. Other responsible persons acting solely in that capacity fall outside this sanction. | `revoke_iff` |
| Art. 104(2) | Failure to report as required on a domestic voyage carries CNY 3,000–30,000 for the owner, operator or manager and CNY 500–5,000 for the master, responsible crew or other responsible persons. Lawful reporting excludes this provision. | `domesticFine_iff`, `fine_pending_iff` |
| Art. 104(1), backfill | [#1771](https://github.com/lean-cn-law/lean-cn-law/pull/1771) covers unlicensed international port passage. The respective bands are CNY 3,000–30,000 and 2,000–20,000 with overlap at CNY 3,000–20,000. | `admissible_iff`, `edges1`, `edges2`, `common_positive_iff` under `CnLaw.Semantics.FixedFine.VesselClearance` |

`reportPlaceMapping`, `revocationPartyMapping` and `domesticBandMapping` link the listed locations, revocation group and domestic fine bands by role to the text. Four sets of boundary tests remain as anonymous `example` proofs.

Ordinary fines are tested separately by role in integer fen. Both endpoints count, one fen beyond either fails and zero denotes omission. For domestic voyages the violation is assessed first. An unresolved violation leaves the result pending regardless of amount. An application does not establish permission. Flag does not determine voyage type.

Working days are counted externally. No calendar calculation or deemed approval is inferred. Review reporting compliance under applicable rules, including comparison with [Rules on Vessel Safety Supervision](https://xxgk.mot.gov.cn/jigou/fgs/202209/t20220928_3687057.html), Arts. 10–13 of the 2022 revision. Missing records alone do not prove non-reporting. Special vessels, emergencies, treaties, seriousness and individual relief require separate review. Independent Norm comparison and legal review remain pending. No legislative defect is asserted.
