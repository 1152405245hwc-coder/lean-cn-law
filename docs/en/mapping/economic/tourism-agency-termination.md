---

## Tourism Law · Agency termination, refunds and a tourist’s liability

The [second amendment of the Tourism Law of the PRC](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_55b4bbc9a30547a9912e7ed61ffa7e20.html) took effect on 26 October 2018. National entry `cn_05_045` links to the [model and quotations](../../../../CnLaw/Semantics/Economic/Tourism/AgencyTermination.lean) in `CnLaw.Semantics.Tourism.AgencyTermination`.

The model examines one tourist in a verified package tour. Each fact may be established, negated or undetermined. Elements of each ground under Article 66(1) must concern the same conduct or condition. The assessment of ignored warnings and inability to stop the conduct in item 4 is supplied as a whole. Item 5 needs a separate statutory basis. Only the interference prohibition in Article 14 is tested.

| Provision | Scenario and boundary | Public theorems |
| --- | --- | --- |
| Arts. 14 and 66(1)(4) | Interfering with another person’s tour during tourism activities or dispute resolution violates the prohibition. When testing item 4 in isolation, assume the other grounds including unlawful or immoral conduct have been excluded. Serious impact on other tourists’ interests and the response to intervention still require evidence. | `interference_iff`, `interference_vs_ground_four` |
| Art. 66(1) | Illness must pose potential danger to other tourists’ health and safety. Agreeing to hand a dangerous item over to the authorities defeats item 2. Unlawful conduct or an activity contrary to public morals suffices for item 3. Any one established ground permits termination. Exclusion requires all five grounds to fail. If none is proved and another statutory ground remains open, the result stays pending. | `grounds_iff`, `no_ground_iff`, `open_ground_pending` |
| Art. 66(2) | Permission alone does not trigger settlement. Following termination on these grounds, the organizing agency refunds 1 fen from 10,000 fen received and 9,999 fen of necessary expenses. Expenses at or above receipts leave zero. Unknown expenses yield no amount. | `termination_required`, `refund_iff`, `unknown_amount`, `no_balance_iff` |
| Art. 66(2) | Loss to the agency is assessed separately. Changing the loss finding alone leaves the refund intact. | `agency_loss_iff`, `loss_does_not_reduce_refund` |
| Art. 72 | Harm to the lawful interests of an agency, performance assistant, tourism worker or another tourist during tourism activities or dispute resolution can trigger compensation. Harm to an assistant during dispute resolution can qualify even without termination. | `compensation_iff`, `dispute_without_termination` |

The basis for termination, necessary expenses, affected parties and attribution of harm require independent findings. The balance plus the lesser of expenses and receipts equals receipts in fen. For `none`, consult the termination status to distinguish an unresolved claim from an inapplicable rule. A result of `some 0` records a known zero balance. The model leaves excess costs, set-off, defences, quantification and concurrent claims open. Tourist-initiated termination, force majeure and return travel assistance are outside scope.
