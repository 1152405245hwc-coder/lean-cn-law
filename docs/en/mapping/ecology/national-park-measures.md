---

## National Park Law · Protective measures and fines for ecological damage

[National Park Law of the PRC, published by the National Forestry and Grassland Administration](https://www.forestry.gov.cn/c/www/gklcfl/642172.jhtml) (`cn_07_026`, adopted 12 September 2025, effective 1 January 2026 under Art. 63).
Module `CnLaw.Semantics.Ecology.NationalPark.ProtectiveMeasures`, theorem prefix `CnLaw.Semantics.NationalPark.ProtectiveMeasures`.

| Provision | Conditions and results | Public theorems |
| --- | --- | --- |
| Art. 30 ¶¶1–2 | An activity in the park falls within the applicable scope of Arts. 27–28. Formalities and consultation by the competent authority have separate triggers. Even without required formalities or construction, the actor must take necessary protective measures. | `procedure_iff`, `protection_without_procedure` |
| Art. 58 with Arts. 30 and 60 | Failure to take necessary measures triggers a correction order. If that failure causes ecological damage, restoration within a time limit or other remedial action is ordered. Causation can remain unresolved while correction is due. Damage alone cannot trigger this article if the measures were taken. | `orders_iff`, `correction_pending_iff`, `damage_alone_insufficient` |
| Art. 58 first clause | For an established breach without resulting ecological damage, the authority may omit the fine or impose a positive fine up to CNY 100,000. | `optional_iff` |
| Art. 58 second clause with Art. 16 | If the breach caused ecological damage, a fine is mandatory. The core protection zone carries CNY 100,000–500,000 and the general control zone CNY 50,000–200,000. Only CNY 100,000 fits both the ordinary discretionary band and the core damage band. | `core_iff`, `general_iff`, `no_omission_after_damage`, `shared_boundary` |
| Art. 58 with zone unresolved | A single in-park location belongs to one of two zones. CNY 100,000–200,000 fits both damage bands. Below CNY 50,000 or above CNY 500,000 neither applies. Other amounts depend on the zone. A common amount still requires proof of the breach and causation. | `uncertainty_spec`, `damage_with_zone_pending` |

Amounts are integer fen with inclusive endpoints. Zero represents omission. At 9,999,999 or 20,000,001 fen, only one damage band accepts the amount. Agreement across bands settles only the range check. Zoning and the exercise of discretion remain separate.

The second clause of Art. 58 is read as continuing the breach in the first. Orders are shown separately. Under Art. 60 the park administration imposes sanctions according to applicable rules. Eligibility of the activity, necessary measures, causation and zoning are external findings. Cross-zone conduct, individual relief, cumulation and activities outside the permitted scope under Arts. 55–56 are excluded. Independent source comparison and legal review remain pending.
