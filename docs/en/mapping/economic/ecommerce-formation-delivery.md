## E-Commerce Law · Order-based formation and time of delivery

The [E-Commerce Law of the PRC](https://www.samr.gov.cn/wljys/gzzd/art/2023/art_3e75434c954b4cb9bd14867dacff26d1.html) (`cn_05_052`) was adopted on 2018-08-31 and took effect on 2019-01-01.
The module and namespace are `CnLaw.Semantics.Economic.ECommerce.FormationDelivery`.

Evaluate one transaction within the scope of the Act. Article 49 separates the invalidity of a particular term from the default basis for formation. Under Article 51 first determine the delivery method in accordance with any effective agreement, select the corresponding default time and apply any controlling timing agreement. Timestamps use a common clock. An output of `none` leaves the exact time unresolved and does not establish non-delivery.

| Provision | Conditions and contrasting cases | Public theorems |
| --- | --- | --- |
| Art. 49(2) | An operator's standard term or equivalent provision denying formation after a consumer pays is invalid in that respect. The test addresses the content without requiring actual payment. Without that denial this particular ban does not apply. | `invalid_iff`, `no_denial` |
| Art. 49(1)–(2) | In the absence of a controlling alternative, the listing must qualify as an offer, the user must select the goods or services and submission must succeed. The prohibited content cannot displace this rule. Its invalidity cannot cure failed submission. | `without_alternative`, `prohibited_cannot_override`, `invalid_but_submission_failed` |
| Art. 49(1) | An effective alternative displaces the default. If unresolved consumer status determines whether that alternative applies, the default route remains unresolved. | `other_agreement_controls`, `consumer_unverified` |
| Art. 51(1), first sentence | For goods delivered by courier, a dispatch record alone is insufficient. Confirmed recipient signature at 12 gives time 12. | `express_iff` |
| Art. 51(1), second sentence | A service voucher shows 10 but performance occurs at 12. Use 12, as for a voucher with no time. A matching time confirms reliance on the voucher. Unknown performance time leaves the discrepancy exception open. | `stamp_controls_iff`, `service_time_known`, `mismatch_and_missing`, `actual_pending` |
| Art. 51(2) | Online delivery enters the other party's designated system at 10 and is first retrievable and identifiable at 12. Use 12. If retrievability at 10 is unknown, a positive finding at 12 cannot fix the earliest time. | `first_joint`, `missing_one`, `first_after_prefix`, `earlier_possible` |
| Art. 51(3) | An effective agreement fixing delivery at 15 prevails over receipt at 12. If the agreement controls but its time is unresolved, do not fall back to 12. If applicability is uncertain, both paths must establish the same time to confirm it. | `agreement_vs_receipt`, `no_fallback`, `agreement_pending_iff` |

Article 49 assumes at most one severable candidate term. Offer status, covered means, consumer status, interpretation and other validity conditions are external findings. Failure of the default route leaves formation under an alternative agreement open. Capacity, confirmation instruments and other grounds for formation are outside the model.

Attribution of a signature and receipt by another person require separate findings. The service branch assumes one generated electronic or physical voucher. A missing voucher timestamp means verified omission. A missing actual time means unknown. Provisional reliance on a voucher remains an evidentiary question. The online trace must include all relevant changes from transmission in strictly increasing time order, with gaps recorded explicitly as unknown. Both conditions are checked anew at each event.

Compare [Civil Code of the PRC](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html) Articles 491(2) and 512. The E-Commerce Law adds the specific consumer protection in Article 49(2) and uses delivery time for services in Article 51. The Civil Code is a cross-reference only. Its scope and current general rules require independent assessment beyond the older statutory references in Article 47.
