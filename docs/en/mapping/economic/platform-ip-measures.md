---

## E-Commerce Law · IP notices, platform measures and wrongful notices

[PRC E-Commerce Law](https://www.mofcom.gov.cn/zhrmghgdzswf/fg/art/2018/art_cc9187dd95cd40158552d78a610e8c29.html), adopted 2018-08-31, effective 2019-01-01 (`cn_05_052`).
Module `CnLaw.Semantics.Economic.ECommerce.PlatformIP`, namespace `CnLaw.Semantics.ECommerce.PlatformIP`. Each inquiry concerns one platform, one merchant and the same conduct. Facts may be established, negated or undetermined.

| Provision | Conditions and testable boundary | Theorems |
| --- | --- | --- |
| Art. 42(2) | A lawful notice was received and measures were untimely. Joint liability for additional damage also requires infringement and attributable additional damage. Its absence leaves the duty to act intact. | `expansion_iff`, `no_expansion` |
| Art. 45 | Constructive knowledge, infringement and omission can establish this route even without notice. A late response is distinguished from ongoing omission at review time. | `knowledge_iff`, `without_notice`, `late_only` |
| Art. 84, opening clause | On the reading that either breach suffices, also check infringement and unlawful failure to act. An order to correct may apply without additional damage. Delay alone cannot establish the requisite administrative finding. | `order_iff`, `order_independent_of_growth`, `order_without_expansion` |
| Art. 42(3), second sentence | A malicious erroneous notice causing a merchant loss doubles an assessed base of 1 fen to 2 fen in total. Unestablished malice or an unknown or zero base yields no positive amount. | `doubled_iff`, `missing_or_zero`, `no_malice_proof`, `double_conserves_base` |

**Scope.** Evidence, time limits, necessary measures and timeliness are external findings. Failure to forward alone does not establish failure to act. Late action cannot erase earlier omissions. Article 45 checks only omission at review time. Fines under Article 84 are excluded. The routes do not authorize adding awards together.

**Related rules.** Points 2, 5 and 6 of [SPC Reply No. 9 of 2020](https://www.court.gov.cn/fabu/xiangqing/254921.html), effective 2020-09-14, address measures, good-faith relief and temporal scope. Points 6, 10 and 11 of the [SPC Guiding Opinions](https://www.court.gov.cn/fabu/xiangqing/254931.html) list factors relevant to malice, necessary measures and constructive knowledge. Check patent invalidation and similar circumstances first. Error alone cannot establish malice. No computed double award implies no conclusion on immunity. General liability, good-faith relief, counter-notice deadlines and assessment of damages require separate review.
