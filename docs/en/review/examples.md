# What can a proof tell us?

Choose a question in the [review index](https://lean-cn-law.com/en/review.html). Compare the text with the assumptions behind the calculation.

## Can one fen change the result?

Under [Company Law, Article 252](https://www.ncsti.gov.cn/zcfg/flfg/202401/t20240102_146197.html) (2023 revision, effective 1 July 2024), the ordinary fine, if imposed, starts at CNY 50,000. The aggravated range is 5% to 15% of the relevant contribution amount.

Before rounding, 15% of CNY 333,333.33 is CNY 49,999.9995. One fen more raises that ceiling to CNY 50,000.001. The search reads the numeric record and locates this transition. Lean checks both cases and proves exactly when the aggravated maximum falls below the ordinary minimum for any nonnegative base in fen. The comparison assumes each tier separately. The amount alone cannot establish aggravation. Review discretion and rounding practices separately. [Community comment](https://github.com/lean-cn-law/lean-cn-law/issues/443#issuecomment-7644015698)

## Does this worker count toward the dispatch cap?

Read [Labor Contract Law, Article 66(3)](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_0abfdd261c03417b949df19d869add8d.html) (2012 amendment, effective 1 July 2013) alongside [Interim Provisions on Labor Dispatch, Articles 4, 25 and 27](https://rsj.sh.gov.cn/trlzyhshbzbgz_17256/20240813/t0035_1427021.html) (effective 1 March 2014).

After the transition, suppose an ordinary unit has nine direct workers, one dispatched worker and one other worker. Genuine outsourcing gives 1/10, exactly at the cap. Confirmed dispatch gives 2/11, above it. Unresolved scope and an Article 25 exemption produce distinct outcomes.

## Does an extension count as a second contract?

Assume [Article 14(2)(3) of the same Labor Contract Law](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_0abfdd261c03417b949df19d869add8d.html) and [Article 10(1) of the second judicial interpretation on labour disputes](https://www.court.gov.cn/fabu/xiangqing/472691.html) (effective 1 September 2025) apply. Start with one counted contract and one negotiated extension. At expiry, 11 and 12 completed months give different results. The extension must also expire. Other requirements for an open-ended contract remain separate.

## How to contribute

Choose a pair in the [pilot](https://lean-cn-law.com/en/pilot.html), compare the parties, conduct and timing, and record the sources that affect the outcome. Export your notes to resume later. Share redacted feedback in the [relevant discussion thread](https://github.com/lean-cn-law/lean-cn-law/issues/1599) with the provision and record ID.

These checks test existing models without changing their legal classifications. [Search](../../../scripts/review_examples.py) · [Lean checks](../../../CnLaw/Generated/BoundaryWitnesses.lean)
