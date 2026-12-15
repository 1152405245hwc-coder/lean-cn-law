# Disposition of trust property, trustee removal and co-beneficiaries

The [Trust Law of the People’s Republic of China](https://www.shanghai.gov.cn/nw4198/20200813/0001-4198_206.html) was adopted on 28 April 2001 and took effect on 1 October 2001. This model covers Articles 22, 23 and 49(2). The module is `CnLaw.Semantics.CivilCommercial.Trust.DispositionRemedies`. The theorem prefix is `CnLaw.Semantics.Trust.DispositionRemedies`.

For one trust, trustee and incident, Article 22(1) distinguishes three remedies. The settlor may seek restoration or compensation from the trustee and may ask a court to revoke a corresponding disposition. Each transferee’s duty to return the property or compensate is assessed separately without requiring a prior revocation order. Actual knowledge at acceptance matters. Constructive knowledge alone or learning later is insufficient. The model leaves court outcomes, performance, amounts and concurrent recoveries open.

| Provision | Facts | Result | Theorem |
| --- | --- | --- | --- |
| 22(1) | Mismanagement caused loss without a disposition | A claim against the trustee has grounds, but there is no disposition to revoke | `loss_without_disposition` |
| 22(1) | Disposition contrary to the trust purpose, knowledge at acceptance uncertain | Grounds against the trustee and for revocation are established. Transferee liability remains uncertain | `knowledge_at_acceptance` |
| 22(2) | Actual and constructive notice yield final days 100 and 70, with no timely exercise | Day 71 is past the earlier deadline | `earlier_notice` |
| 22(2) | Only constructive notice, no exercise | The right remains exercisable before the cutoff on the final day and expires by the following day | `final_day` |
| 23 | Gross negligence in management without loss or disposition | Grounds for removal exist. Article 22(1) supplies no loss-based claim | `gross_without_loss` |
| 49(2) | One co-beneficiary applies following a disposition contrary to purpose | Extension to all depends on the revocation order. An unverified order leaves the result open | `one_applicant` |

Evaluate the statutory description of breach of management duties and mishandling of trust affairs as one external finding. Verify causation of loss to the trust property separately. Assess gross negligence in managing, using or disposing of trust property independently. The settlor may remove the trustee under the trust instrument or seek removal in court. Verify the instrument, procedure and actual outcome separately.

Article 22(2) tests extinction of an existing right of the settlor to apply for revocation. Assess when the settlor knew or should have known of the grounds separately. Distinguish absent notice from missing evidence. Supply the legally adjusted final days of the respective one-year periods on a common ordinal scale. A year has no fixed 365-day encoding here. Verify exercise by the earliest applicable deadline separately. Other remedies and the start of any beneficiary period remain outside this test.

Article 49(1) lets beneficiaries exercise rights under Articles 20–23 and seek a ruling if they disagree with the settlor. Article 49(2) concerns a revocation order for that disposition upon one co-beneficiary’s application. No joint application is required. The model does not extend a ruling on disagreement or damages to all beneficiaries. Article 12 concerns a creditor’s challenge to the trust itself and lies outside scope.
