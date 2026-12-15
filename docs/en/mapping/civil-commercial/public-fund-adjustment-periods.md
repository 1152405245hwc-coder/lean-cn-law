---

## CSRC Measures on the Operation of Publicly Offered Securities Investment Funds · Build-up period and adjustment of passive breaches

Articles 34 and 35 of [CSRC Order No. 104](https://www.csrc.gov.cn/csrc/c106256/c1653978/content.shtml). Part of the statute track [#2161](https://github.com/lean-cn-law/lean-cn-law/issues/2161), following the investment-limit module in #2166. The [model](../../../../CnLaw/Semantics/CivilCommercial/SecuritiesFunds/AdjustmentPeriods.lean) is `CnLaw.Semantics.SecuritiesFunds.AdjustmentPeriods`. Dates are day indices. The caller supplies the six-month boundary from the calendar and the trading-day calendar; months are not converted to a fixed number of days.

| Provision | Test and boundaries | Public theorems |
| --- | --- | --- |
| Article 34 | Within six months of the contract taking effect, the investment scope and strategy must follow the fund contract, while ratios may not yet do so. After that period the ratios must also comply. A breach of scope or strategy fails regardless of the phase. | `buildUp_scope_or_strategy`, `buildUp_ratio_pending_iff`, `buildUp_after_iff`, `buildUp_after_ratio_fails`, `buildUp_boundary_changes` |
| Article 35 | A breach caused by factors outside the manager's control must be adjusted within ten trading days. After ten trading days the output is overdue; the tenth trading day is still within the window. | `adjust_external_window_iff`, `adjust_external_overdue_iff`, `adjust_ten_day_boundary`, `tradingDaysSince_weekdays` |
| Article 35 | The adjustment window does not apply to a breach caused by the manager's own actions, which returns `activeBreach`. An unknown cause or a special case prescribed by the CSRC returns `review`. | `adjust_manager_action`, `adjust_unknown_cause`, `adjust_compliant_iff` |

Whether the six-month boundary day is still "within six months" is treated as inclusive and left for review. Trading days are counted after the breach day, which itself is not counted; a different reading of the starting point can be handled through the input. The article imposes a duty to adjust and the model does not infer a penalty for a passive breach within the window. Article 56(ix) on failure to adjust is outside this module.
