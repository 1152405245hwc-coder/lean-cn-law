## Merger notification thresholds across two editions

Article 3(1), items 1 and 2, of the State Council Provisions on Notification Thresholds for Concentrations of Undertakings. Compare the [18 September 2018](https://xzfg.moj.gov.cn/mobile/law/detail?LawID=282) and [22 January 2024](https://www.samr.gov.cn/fldes/jyzjzsbxbz/art/2024/art_eb4235b9a196486c8df15c7a61d51744.html) texts.

- `CnLaw.Semantics.MergerNotification` counts distinct participants using verified turnover from the preceding accounting year. `rejected_iff` characterizes invalid inputs, `one_participant_insufficient` checks the common count requirement and `boundary_iff` checks equality and one-fen changes at the two aggregate thresholds.
- `raising_thresholds`, `no_new_trigger` and `exits_iff` prove monotonicity, inclusion and the exact exit conditions. `CnLaw.AdminVersionRegression.v2018_matches` and `v2024_matches` link the parameters to the mirror certificate. The power to require notification under Article 4 of the 2024 edition requires separate review.
