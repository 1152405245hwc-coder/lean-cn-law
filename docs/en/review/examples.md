# What Can a Mathematical Proof Tell Us? Three Worked Legal Review Examples

> Open [Review Provisions by Question (`review.html`)](https://lean-cn-law.com/en/review.html) or the [Defect Review Center](https://lean-cn-law.com/en/defects/index.html), pick a statute you know well, and compare the official text against the assumptions behind the calculation. **Even when every arithmetic step is airtight, changing a single legal precondition or interpretive reading can flip the conclusion**—which is exactly where doctrinal legal review makes the difference.

These three worked examples illustrate what Lean 4 proves with certainty and what must remain a matter of legal judgment.

---

## 1. Can a single fen separate two statutory penalty ranges?

**Provisions**: [Company Law, Article 252](https://www.ncsti.gov.cn/zcfg/flfg/202401/t20240102_146197.html) (2023 revision, effective 1 July 2024)

Article 252 sets two tiers of fines for false, undelivered or late capital contributions by promoters or shareholders: an ordinary fine (when imposed) starting at CNY 50,000, and an aggravated fine set at 5% to 15% of the relevant contribution amount.

Evaluating the statutory percentages exactly before any rounding:
- On a base amount of **CNY 333,333.33**, the aggravated ceiling (15%) is **CNY 49,999.9995**—still below the CNY 50,000 floor of the ordinary tier.
- Add just **one fen** (CNY 333,333.34), and the aggravated ceiling rises to **CNY 50,000.001**, crossing the ordinary floor.

Our boundary script locates this exact one-fen transition from the extracted numeric record, and Lean 4 proves both concrete cases alongside the universal iff theorem characterizing every nonnegative base in fen where the aggravated ceiling stays strictly below the ordinary floor (`fen < 33333334`).

**What requires legal review**: This comparison evaluates each tier independently; the monetary amount alone does not establish whether conduct qualifies as "aggravated circumstances." Reviewers should consider guidelines for the exercise of discretion in imposing administrative fines and practical rounding rules ([Community comment #443](https://github.com/lean-cn-law/lean-cn-law/issues/443#issuecomment-7644015698)).

---

## 2. Does this worker count toward the 10% labor-dispatch cap?

**Provisions**: [Labor Contract Law, Article 66(3)](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_0abfdd261c03417b949df19d869add8d.html) (2012 amendment, effective 1 July 2013) and [Interim Provisions on Labor Dispatch, Articles 4, 25, and 27](https://rsj.sh.gov.cn/trlzyhshbzbgz_17256/20240813/t0035_1427021.html) (effective 1 March 2014)

Suppose the statutory transition period has passed and an ordinary enterprise employs 9 direct workers, 1 dispatched worker, and 1 additional worker whose classification is contested:
- If that worker is genuinely outsourced, the dispatch ratio is `1 / 10` (10%)—right at the statutory cap.
- If the arrangement is outsourcing in name only and is treated as labor dispatch under Article 27, the ratio becomes `2 / 11` (about 18.2%)—above the cap.

Crucially, the formal model never infers factual classification from the ratio itself: unresolved scope remains flagged for human review, and statutory exemptions under Article 25 (such as resident representative offices of foreign enterprises) are handled as a distinct branch.

---

## 3. Does a negotiated one-year extension count as a second fixed-term contract?

**Provisions**: [Labor Contract Law, Article 14(2)(3)](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_0abfdd261c03417b949df19d869add8d.html) (2012 amendment) and [Supreme People's Court Second Judicial Interpretation on Labor Disputes, Article 10(1)](https://www.court.gov.cn/fabu/xiangqing/472691.html) (Fa Shi [2025] No. 12, effective 1 September 2025)

Where both provisions apply, start with one counted fixed-term contract followed by one negotiated extension:
- Once the extension expires, **11 completed months** and **12 completed months** yield opposite outcomes on the two-contract threshold.
- Even if cumulative extensions reach 12 months, the count condition is still not satisfied under this clause until the extension has actually expired.

Whether an employer ultimately owes an open-ended contract still depends on the remaining statutory conditions outside the count check.

---

## Try reviewing a few yourself

Open the [Three-Question Review Pilot (`pilot.html`)](https://lean-cn-law.com/en/pilot.html), pick a pair or question, compare the parties, conduct, and timing in the official text, and note which statutory clauses control the outcome—even flagging a missing exception is immediately helpful. You can export your notes locally to resume later, or share redacted feedback with the statute name, article, and record ID in the [community review thread](https://github.com/lean-cn-law/lean-cn-law/issues/1599).

> These worked examples test existing formal models without altering any prior legal classification.  
> Source & verification: [Boundary search script](../../../scripts/review_examples.py) · [Lean 4 witnesses](../../../CnLaw/Generated/BoundaryWitnesses.lean) · [Chinese maintenance guide](../../review/README.md)
