# Numeric Threshold Regression Across Adjacent State Council Regulations

[Row-by-row results](../../reports/admin_version_regression.md) · [Data](../../results/admin_regs/version_regression.json) · [中文](../admin-version-regression.md)

When administrative regulations are amended, the legal text often shifts only a handful of numbers—such as fine ranges, agency response deadlines, or filing thresholds—yet those numeric edits determine which real-world cases cross from regulated to exempt or vice versa. Across 716 State Council regulation directories in our pinned historical mirror (1,301 archived text editions and 585 adjacent pairs), this pipeline locates numeric threshold shifts, solves for the least differing input and affected interval with Z3, and certifies every interval in Lean 4.

## Case study: merger notification thresholds (2018 vs. 2024)

Article 3 of the *State Council Provisions on Notification Thresholds for Concentrations of Undertakings* provides two filing routes. Under both routes, at least two participating undertakings must each exceed the individual domestic turnover threshold. In addition, either their combined worldwide turnover or their combined domestic turnover, calculated across all participating undertakings, must strictly exceed the corresponding threshold. The table below summarizes both editions using verified turnover from the preceding accounting year (in RMB 100 million):

|Edition|Worldwide total exceeds|Or domestic total exceeds|At least two participants each exceed (domestic)|
|---|---:|---:|---:|
|[18 September 2018](https://xzfg.moj.gov.cn/mobile/law/detail?LawID=282)|100|20|4|
|[22 January 2024](https://www.samr.gov.cn/fldes/jyzjzsbxbz/art/2024/art_eb4235b9a196486c8df15c7a61d51744.html)|120|40|8|

Consider a boundary transaction in which two undertakings each record RMB 6 billion in worldwide turnover and RMB 2 billion in domestic turnover. Under the 2018 edition, both filing routes are satisfied; under the 2024 edition, their combined totals sit squarely at RMB 12 billion worldwide and RMB 4 billion domestic—matching the threshold line without exceeding it. One additional fen earned outside China takes the worldwide total above the 2024 threshold. One additional fen earned in China increases both totals and triggers both routes.

The standalone [Lean 4 merger-notification model](../../CnLaw/Semantics/Economic/MarketRegulation/MergerNotification.lean) proves for an arbitrary list of participants that every case meeting the 2024 numeric criteria also meets the 2018 criteria, and gives a complete equivalence characterizing the exact set of transactions that exit mandatory Article 3 filing. Participant identity, deduplication, accounting periods, and sector-specific calculation rules must be established externally before invoking the model; unverified data, fewer than two participants, or any participant whose domestic turnover exceeds worldwide turnover return `none`. Under Article 4 of the 2024 edition, the State Council’s anti-monopoly enforcement authority may require notification below those thresholds where evidence shows that the concentration has or may have the effect of eliminating or restricting competition. This power falls outside the Article 3 numeric test.

## Historical text discrepancies awaiting source review

Scanning adjacent editions also surfaced two historical anomalies where official government portals publish different figures for the same pre-revision text:

|Provision|Ministry of Justice historical page|Other government publication|Why review is needed|
|---|---|---|---|
|Tobacco Monopoly Law Implementation Regulations, Article 60 as issued on 3 July 1997 (before the 2013 revision)|[50% minimum and 10% maximum](https://xzfg.moj.gov.cn/front/law/detail?LawID=1185&Query=)|[Beijing municipal portal, 5% minimum and 10% maximum](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/199707/t19970703_780539.html)|Under the first pair of bounds, no fine satisfies both endpoints for any positive purchase base.|
|Ship Registration Regulations, Article 50(3) as issued on 2 June 1994, effective 1 January 1995 (before the 2014 revision)|[RMB 2 billion maximum](https://xzfg.moj.gov.cn/front/law/detail?LawID=1329)|[Ministry of Commerce portal, RMB 200,000 maximum](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=38517)|The two published ceilings differ by a factor of 10,000.|

Existing web mirrors confirm that official sources disagree on these figures, but cannot by themselves distinguish an early drafting error from a later digitization typo. Both items must be checked against the signed State Council orders, contemporaneous *State Council Gazettes*, and official errata before making any claim of a legislative defect or statutory repair, and neither is counted in the verified deep-finding ledger.

## Scope, caveats, and reproduction

The regression pipeline runs in four deterministic stages:

1. **Pinned historical corpus**: Reads article and full-text files for every text commit recorded in the [version lock](../../corpus/catalog/admin_regulations_lock.json) and pairs consecutive editions within each directory, skipping terminal repeal events as well as tables of contents, prefaces, and attachments. The lock's `in_force` dates serve solely as edition labels.
2. **Exact-context alignment**: Splits text on Chinese full stops, semicolons, and line breaks, then strips only the numerals inside recognized numeric comparisons. Two fragments align automatically only when the remaining text matches character-for-character and occurs exactly once on each side (article renumbering is permitted). One-sided and ambiguous fragments are counted separately rather than force-matched; rewritten conditions, splits, mergers, or unsupported syntax may fall outside automatic matching.
3. **Z3 boundary solving**: Minimizes the nonnegative integer input on which the old and new atomic comparisons diverge—using fen for currency, stated whole units for durations, and whole percentage points for percentages—while separately checking reversed adjacent inclusive bounds over the reals. A single shifted endpoint does not by itself establish a change in an entire penalty schedule or legal outcome.
4. **Lean 4 certification**: The [general kernel proof](../../CnLaw/Kernel/ThresholdChange.lean) and [generated certificate](../../CnLaw/Generated/AdminVersionRegression.lean) verify the minimal witness, truth-value flip, and exact difference interval for all 27 retained rows, and cross-check the four merger-notification constants against the independent combined model. Textual provenance, segmentation, and legal interpretation still require human verification.

Run the following commands from the repository root (a bare `--no-checkout` clone of the mirror is sufficient; its working tree is never touched):

```sh
python -m pip install -r scripts/search-requirements.txt
python scripts/admin_version_regression.py --check
git clone --no-checkout https://github.com/lexifina/china-law.git /path/to/china-law
python scripts/admin_version_regression.py --mirror /path/to/china-law --check
lake build CnLaw.Generated.AdminVersionRegression
```

Offline `--check` replays retained fragments, Z3 witnesses, edition-pair coverage, and generated outputs, though it cannot detect omissions absent from the saved JSON. Passing `--mirror /path/to/china-law --check` reconstructs all three artifacts directly from pinned Git trees and verifies exact byte identity; use `--mirror /path/to/china-law --write` after updating the generator. Zero-based JSON indices `pair`, `atom`, and `offset` denote the edition-pair index, the comparison index within the fragment, and the decoded Unicode character offset within the source file.
