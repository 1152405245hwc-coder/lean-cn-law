## Tourism Law · admission prices and visitor limits

[PRC Tourism Law published by SAMR](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_55b4bbc9a30547a9912e7ed61ffa7e20.html) (second amendment effective 26 October 2018, `cn_05_045`). The [Lean model](../../../../CnLaw/Semantics/Economic/Tourism/ScenicEntry.lean) uses the theorem prefix `CnLaw.Semantics.ScenicEntry`.

| Provision | Conditions and limits | Public theorems |
| --- | --- | --- |
| Art. 43(1) | A scenic area built using public resources must hold a hearing when proposing an admission charge or price increase. Uncertain public-resource status leaves this duty unresolved even for a confirmed proposal. | `hearing_iff`, `proposal_pending` |
| Art. 44(1), final sentence | A scenic area must announce a ticket price increase six months in advance. Check notice even if the above hearing rule does not apply. Timeliness is determined externally under the relevant calendar without a fixed day conversion. | `announcement_iff`, `separate_duties` |
| Art. 44(2) | For tickets sold together across scenic areas or for different attractions within one area, test the price ceiling and the visitor’s right to choose individual tickets separately. Missing prices need not prevent a finding on denied choice. | `excess_iff`, `choice_iff`, `exact_and_next_fen`, `missing_prices` |
| Art. 45 | Only a visitor count strictly above the approved maximum on the same basis exceeds capacity. If that limit may be reached, check advance public notice and simultaneous reporting to the local people’s government separately. | `excess_criterion`, `missing_counts`, `warning_iff`, `at_capacity` |
| Art. 105(2), excess admissions only | Excess admissions trigger an order to correct by the competent scenic area authority. Serious cases also trigger suspension for rectification. The statute provides one to six months. The model does not select the duration. | `order_iff`, `one_over`, `missing_cap` |

Individual tickets priced at 2,000, 3,000 and 1,000 fen can be bundled at 6,000 fen without exceeding their sum, but denying separate purchases still infringes choice. Allowing individual purchases while charging 6,001 fen for the bundle exceeds the ceiling by one fen. A complete comparable quote covers at least two individual tickets and uses integer fen including zero. An incomplete quote is `none`.

If reaching capacity was foreseeable, advance public notice without the required report leaves a reporting breach even at exactly 100 visitors against a limit of 100. With 101 visitors and severity unresolved, correction follows while suspension remains open. Missing evidence is distinct from a zero count. Failure to publish a limit does not establish that it is zero.

The proposal, actual increase, bundle coverage, counting basis, risk and severity require separate findings. The model does not decide hearing compliance, general price display, visitor diversion or sanctions for other violations. One missing warning step does not by itself establish a sanction here. Staying within capacity does not establish general compliance. No legislative defect is inferred.
