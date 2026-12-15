import CnLaw.Kernel.Schedule
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Economic.Taxation.IncomeTax
import CnLaw.Semantics.Economic.MarketRegulation.ExportControlFineJump
import CnLaw.Semantics.Economic.FinancialRegulation.CommercialBankFines
import CnLaw.Semantics.Social.LaborContract.Basic
import CnLaw.Semantics.Social.LaborContract.Editions
import CnLaw.Semantics.Administrative.Highway.HighwayFine

/-!
# CnLaw.Semantics.StatutorySchedule

Cross-department semantic adoption bridge proving exact mathematical alignment between the
law-agnostic `CnLaw.Kernel.Schedule` kernel and five verified statutory modules across three
PRC legal departments (without modifying any existing module's public signatures):

1. **Economic Law — PRC Individual Income Tax Law (2018 Amend., eff. 2019-01-01) Art. 3(1) &
   Schedule 1 (`IncomeTax`)**:
   - Proves verbatim universal equivalence between `comprehensiveTaxSchedule` (7-bracket
     `ProgressiveSchedule`) and both `IncomeTax.comprehensiveTaxBracketSumFen` and
     `IncomeTax.comprehensiveTaxQuickFen`, automatically verifying all 7 statutory quick-deduction
     constants (`[0, 252_000, 1_692_000, 3_192_000, 5_292_000, 8_592_000, 18_192_000]`) and
     deriving global zero-cliff net monotonicity directly from `ProgressiveSchedule.netAfterQuick_monotone`;
   - Bridges `IncomeTax.bonusSeparateTaxFen` (`财税〔2018〕164号`, extended by MOF/STA Announcement
     2023 No. 30) to `QuickSchedule`, proving verbatim universal equality and deriving all 6
     adjacent-fen net-income cliffs (`3.6万 / 14.4万 / 30万 / 42万 / 66万 / 96万`) from the kernel's
     under-deduction cliff criterion (`HasAdjacentCliff`).
2. **Economic Law — PRC Export Control Law (eff. 2020-12-01) Art. 33 (`ExportControlFineJump`)**:
   - Proves verbatim universal equivalence with `FixedToMultipleFine` (`T = 50,000,000` fen,
     `[50M, 500M]` vs. `[5x, 10x]`), deriving from kernel theorems that `maxFine` is continuous
     at `50M` (single-fen step `≤ 10`), `minFine` jumps by `200,000,000` fen at `49,999,999 →
     50,000,000`, and `patchedMinFineFen` (`T' = 10,000,000`) satisfies exact continuous stitching
     with single-fen step `≤ 5`.
3. **Economic Law — PRC Commercial Bank Law (2015 Amend., eff. 2015-10-01) Arts. 73(2) & 79
   (`CommercialBankFines`)**:
   - Proves verbatim universal equivalence with `FixedToMultipleFine` (`T = 5,000,000` fen,
     `[5M, 50M]` vs. `[1x, 5x]`), deriving continuous floor monotonicity and the exact
     ceiling-inversion band (`a < 5,000,000 ≤ b < 10,000,000`) directly from
     `FixedToMultipleFine.evalMax_inversion_band_iff`.
4. **Social Law — PRC Labor Contract Law (2012 Amend., eff. 2013-07-01) Art. 47(1)–(2)
   (`LaborContract`)**:
   - Proves verbatim universal equivalence between `severanceFen`, `severancePatchedFen`,
     `severancePatchedTotalCapFen` and `CoupledDualCap` (`baseCap := 3 * avg`, `factorCap := 24`,
     `scaleDen := 2`), deriving both the universal cliff at `3 * avg → 3 * avg + 1` (for all
     `avg > 0` and tenure `> 12` years) and global two-variable monotonicity of both statutory
     patches directly from kernel theorems.
5. **Administrative Law — PRC Highway Law (2017 Amend., eff. 2017-11-05) Art. 74
   (`HighwayFine`)**:
   - Proves verbatim universal equivalence between `HighwayFine.ceilingFen` and
     `FixedToMultipleFine.evalMax` (`T = 1`, fixed ceiling `2,000,000` fen vs. `3x` illegal gain),
     deriving the exact ceiling-inversion band `1 ≤ g ≤ 666,666` directly from
     `FixedToMultipleFine.evalMax_inversion_band_iff`, plus complementary interval-partition
     verification (`complementary_tiers_unique_match`).
-/

namespace CnLaw.Semantics.StatutorySchedule

open CnLaw CnLaw.LawSource CnLaw.LegalModel CnLaw.Schedule
open CnLaw.Semantics.IncomeTax
open CnLaw.Semantics.ExportControlFineJump
open CnLaw.Semantics.CommercialBankFines
open CnLaw.Semantics.LaborContract
open CnLaw.Semantics.Social.LaborContract.Editions
open CnLaw.Semantics.HighwayFine

/-! ## 1. PRC Individual Income Tax Law (2018) Art. 3(1) & Schedule 1 + Annual Bonus Bridge -/

/-- 7-bracket progressive comprehensive income tax schedule (rates in percent, amounts in fen). -/
@[legal_model] def comprehensiveTaxSchedule : ProgressiveSchedule :=
  { den := 100
    steps :=
      [ { upper := 3_600_000,  rateNum := 3 }
      , { upper := 14_400_000, rateNum := 10 }
      , { upper := 30_000_000, rateNum := 20 }
      , { upper := 42_000_000, rateNum := 25 }
      , { upper := 66_000_000, rateNum := 30 }
      , { upper := 96_000_000, rateNum := 35 } ]
    topRateNum := 45 }

@[legal_model] def comprehensiveTaxScheduleModel : LegalModel ProgressiveSchedule :=
  ⟨{ source := ⟨⟨.registered "cn_05_002", "2019-01-01", (.ordinary 3), "1.1"⟩,
       "（一）综合所得，适用百分之三至百分之四十五的超额累进税率（税率表附后）；"⟩
     methods := [.literal]
     conclusion := "综合所得适用 7 级超额累进税率表（3% 至 45%，分档上限 3.6万/14.4万/30万/42万/66万/96万元），速算扣除数与分段累加严格等价且税后净得无断崖。"
     scopeNote := "核验税率表一及速算扣除等价性与税后单调性，不涵盖应纳税所得额的前置减除认定。"
     assumptions := ["输入为以分计的全年综合所得应纳税所得额，分档上限按税率表一换算为分。"]
     externalFacts := ["纳税年度综合所得应纳税所得额。"] },
   comprehensiveTaxSchedule⟩

theorem comprehensiveTaxSchedule_wellFormed :
    comprehensiveTaxSchedule.valid = true ∧
    comprehensiveTaxSchedule.ratesBounded = true ∧
    comprehensiveTaxSchedule.exactBoundaries = true := by
  decide

/-- The kernel automatically derives all 7 statutory quick-deduction constants (in fen). -/
theorem comprehensiveTaxSchedule_derived_quick_rows :
    comprehensiveTaxSchedule.deriveQuickRows.map (·.quickDeduction) =
      [0, 252_000, 1_692_000, 3_192_000, 5_292_000, 8_592_000, 18_192_000] := by
  decide

/-- Verbatim universal equality between `comprehensiveTaxSchedule.quickEval` and
`IncomeTax.comprehensiveTaxQuickFen` for every `x : Nat`. -/
theorem comprehensiveTaxSchedule_quickEval_eq_incomeTax (x : Nat) :
    comprehensiveTaxSchedule.quickEval x = IncomeTax.comprehensiveTaxQuickFen x := by
  unfold comprehensiveTaxSchedule ProgressiveSchedule.quickEval quickEvalAux headRate
    IncomeTax.comprehensiveTaxQuickFen
  dsimp only
  repeat' split <;> rfl

/-- Verbatim universal equality between `comprehensiveTaxSchedule.marginalSum` and
`IncomeTax.comprehensiveTaxBracketSumFen` for every `x : Nat`. -/
theorem comprehensiveTaxSchedule_marginalSum_eq_incomeTax (x : Nat) :
    comprehensiveTaxSchedule.marginalSum x = IncomeTax.comprehensiveTaxBracketSumFen x := by
  rw [← comprehensiveTaxSchedule.quickEval_eq_marginalSum
    comprehensiveTaxSchedule_wellFormed.1 comprehensiveTaxSchedule_wellFormed.2.2 x]
  rw [comprehensiveTaxSchedule_quickEval_eq_incomeTax x]
  exact IncomeTax.comprehensive_quick_eq_bracket_sum x

/-- Direct derivation of global zero-cliff net monotonicity for PRC comprehensive income tax
from the universal kernel theorem `ProgressiveSchedule.netAfterQuick_monotone`. -/
theorem comprehensiveTaxSchedule_net_monotone {x y : Nat} (hxy : x ≤ y) :
    comprehensiveTaxSchedule.netAfterQuick x ≤ comprehensiveTaxSchedule.netAfterQuick y ∧
    IncomeTax.comprehensiveNetFen x ≤ IncomeTax.comprehensiveNetFen y := by
  have h := comprehensiveTaxSchedule.netAfterQuick_monotone
    comprehensiveTaxSchedule_wellFormed.1
    comprehensiveTaxSchedule_wellFormed.2.1
    comprehensiveTaxSchedule_wellFormed.2.2 hxy
  refine ⟨h, ?_⟩
  simpa [ProgressiveSchedule.netAfterQuick, IncomeTax.comprehensiveNetFen,
    comprehensiveTaxSchedule_quickEval_eq_incomeTax] using h

/-- Annual one-time bonus separate-taxation schedule (`财税〔2018〕164号`, extended by
MOF/STA Announcement 2023 No. 30 through 2027-12-31): uses `bonus ÷ 12` to pick the monthly rate
while deducting only 1 month of quick deduction (`21_000` .. `1_516_000` fen). -/
@[legal_model] def annualBonusSeparateSchedule : QuickSchedule :=
  { den := 100
    tiers :=
      [ { upper := 3_600_000,  rateNum := 3,  quickDeduction := 0 }
      , { upper := 14_400_000, rateNum := 10, quickDeduction := 21_000 }
      , { upper := 30_000_000, rateNum := 20, quickDeduction := 141_000 }
      , { upper := 42_000_000, rateNum := 25, quickDeduction := 266_000 }
      , { upper := 66_000_000, rateNum := 30, quickDeduction := 441_000 }
      , { upper := 96_000_000, rateNum := 35, quickDeduction := 716_000 } ]
    topRateNum := 45
    topQuickDeduction := 1_516_000 }

@[legal_model] def annualBonusSeparateScheduleModel : LegalModel QuickSchedule :=
  ⟨{ source := ⟨⟨.pending "caishui_2018_164" "财政部 税务总局关于个人所得税法修改后有关优惠政策衔接问题的通知",
       "2018-12-27", (.ordinary 1), "1"⟩,
       "居民个人取得全年一次性奖金，符合《国家税务总局关于调整个人取得全年一次性奖金等计算征收个人所得税方法问题的通知》（国税发〔2005〕9号）规定的，在2021年12月31日前，不并入当年综合所得，以全年一次性奖金收入除以12个月得到的数额，按照本通知所附按月换算后的综合所得税率表（以下简称月度税率表），确定适用税率和速算扣除数，单独计算纳税。"⟩
     methods := [.literal]
     conclusion := "全年一次性奖金单独计税按除以 12 确定月度税率但仅减除 1 个月速算扣除数，导致六个分档临界点全部出现税后净得倒挂断崖。"
     scopeNote := "仅建模单独计税速算公式及临界点断崖结构，不处理并入综合所得的纳税选择或优惠期限届满后政策变动（2023年第30号公告延续至2027-12-31）。"
     assumptions := ["输入为以分计的符合单独计税资格的全年一次性奖金金额。"]
     externalFacts := ["奖金是否符合国税发〔2005〕9号界定及纳税人选择单独计税。"] },
   annualBonusSeparateSchedule⟩

/-- Verbatim universal equality between `annualBonusSeparateSchedule.eval` and
`IncomeTax.bonusSeparateTaxFen`. -/
theorem annualBonusSeparateSchedule_eq_incomeTax (bonusFen : Nat) :
    annualBonusSeparateSchedule.eval bonusFen = IncomeTax.bonusSeparateTaxFen bonusFen := by
  unfold annualBonusSeparateSchedule QuickSchedule.eval QuickSchedule.evalAux
    IncomeTax.bonusSeparateTaxFen
  dsimp only
  repeat' split <;> rfl

/-- All six statutory boundary cliffs of annual one-time bonus separate taxation expressed
directly via the kernel's `HasAdjacentCliff` predicate (at +1 fen across each cutoff).
(Bridge re-derivation of an already-registered `IncomeTax` finding; 不作为独立新条目入库。) -/
theorem annualBonusSeparateSchedule_all_six_adjacent_cliffs :
    HasAdjacentCliff annualBonusSeparateSchedule.net 3_600_000 ∧
    HasAdjacentCliff annualBonusSeparateSchedule.net 14_400_000 ∧
    HasAdjacentCliff annualBonusSeparateSchedule.net 30_000_000 ∧
    HasAdjacentCliff annualBonusSeparateSchedule.net 42_000_000 ∧
    HasAdjacentCliff annualBonusSeparateSchedule.net 66_000_000 ∧
    HasAdjacentCliff annualBonusSeparateSchedule.net 96_000_000 := by
  unfold HasAdjacentCliff
  decide

/-! ## 2. PRC Export Control Law (2020) Art. 33 (`ExportControlFineJump`) Bridge -/

/-- Two-regime fixed-to-multiple fine schedule for Export Control Law Art. 33:
`< 500,000 yuan`: `[500,000, 5,000,000]` yuan; `≥ 500,000 yuan`: `[5x, 10x]` turnover. -/
@[legal_model] def exportControlArt33Fine : FixedToMultipleFine :=
  { threshold := 50_000_000
    thresholdInclusive := true
    fixedMin := 50_000_000
    fixedMax := 500_000_000
    multMinNum := 5
    multMaxNum := 10
    multDen := 1 }

/-- Continuous-threshold patch for Export Control Law Art. 33 **minimum** fine only
(`T' = 100,000 yuan`); the statutory maximum fine remains unchanged (`exportControlArt33Fine.evalMax`). -/
@[legal_model] def exportControlArt33PatchedMinFine (turnoverFen : Nat) : Nat :=
  ({ exportControlArt33Fine with threshold := 10_000_000 } : FixedToMultipleFine).evalMin turnoverFen

@[legal_model] def exportControlArt33FineModel : LegalModel FixedToMultipleFine :=
  ⟨{ source := ⟨⟨.registered "cn_05_059", "2020-12-01", (.ordinary 33), "1"⟩,
       "出口经营者未取得相关管制物项的出口经营资格从事有关管制物项出口的，给予警告，责令停止违法行为，没收违法所得，违法经营额五十万元以上的，并处违法经营额五倍以上十倍以下罚款；没有违法经营额或者违法经营额不足五十万元的，并处五十万元以上五百万元以下罚款。"⟩
     methods := [.literal]
     conclusion := "第 33 条罚款上限在 50 万元端点连续衔接，而罚款下限在 50 万元端点由 50 万元骤跳至 250 万元（单分跳升 200 万元）；仅将下限分界改至 10 万元并维持原 50 万元上限规则可使下限连续衔接且恒不高于原上限。"
     scopeNote := "仅建模第 33 条定额-倍数罚款幅度与临界点跳变及下限连续补丁，不建模警告、没收违法所得或第 34–37 条。"
     assumptions := ["金额以分计，五十万元以上含本数。"]
     externalFacts := ["未取得出口经营资格及违法经营额核定。"] },
   exportControlArt33Fine⟩

@[legal_model] def exportControlArt33PatchedMinFineModel : LegalModel (Nat → Nat) :=
  ⟨{ source := exportControlArt33FineModel.reading.source
     methods := [.literal]
     conclusion := "仅将第 33 条最低罚款定额档分界线调整为 10 万元（50 万元 ÷ 5）并保持原 50 万元最高罚款规则不变后，最低罚款满足核验内核连续衔接条件（单步增量恒不超过 5 分），且对任意违法经营额均不超过原法定罚款上限。"
     scopeNote := "仅暴露最低罚款一侧的修法补丁对照函数；最高罚款仍由 `exportControlArt33Fine.evalMax` 刻画。" },
   exportControlArt33PatchedMinFine⟩

/-- Verbatim universal equivalence with `ExportControlFineJump.minFineFen`, `maxFineFen`,
and `patchedMinFineFen`. -/
theorem exportControlArt33_agrees_with_kernel (turnoverFen : Nat) :
    exportControlArt33Fine.evalMin turnoverFen = ExportControlFineJump.minFineFen turnoverFen ∧
    exportControlArt33Fine.evalMax turnoverFen = ExportControlFineJump.maxFineFen turnoverFen ∧
    exportControlArt33PatchedMinFine turnoverFen = ExportControlFineJump.patchedMinFineFen turnoverFen := by
  unfold exportControlArt33PatchedMinFine exportControlArt33Fine
    FixedToMultipleFine.evalMin FixedToMultipleFine.evalMax FixedToMultipleFine.cutoff
    ExportControlFineJump.minFineFen ExportControlFineJump.maxFineFen
    ExportControlFineJump.patchedMinFineFen
  simp

/-- Derived directly from `FixedToMultipleFine`:
1. Fine band is non-empty for every turnover;
2. Maximum fine is continuous across `50,000,000` fen (single-fen step `≤ 10`);
3. Minimum fine jumps by `200,000,000` fen at `49,999,999 → 50,000,000`;
4. Patched minimum fine is continuous across all `Nat` (single-fen step `≤ 5`) and never exceeds the
   original statutory maximum fine `exportControlArt33Fine.evalMax`.
(Bridge re-derivation of an already-registered `ExportControlFineJump` finding; 不作为独立新条目入库。) -/
theorem exportControlArt33_properties_from_kernel (x : Nat) :
    exportControlArt33Fine.evalMin x ≤ exportControlArt33Fine.evalMax x ∧
    exportControlArt33Fine.evalMax x ≤ exportControlArt33Fine.evalMax (x + 1) ∧
    exportControlArt33Fine.evalMax (x + 1) ≤ exportControlArt33Fine.evalMax x + 10 ∧
    exportControlArt33Fine.evalMin 50_000_000 - exportControlArt33Fine.evalMin 49_999_999 = 200_000_000 ∧
    exportControlArt33PatchedMinFine x ≤ exportControlArt33PatchedMinFine (x + 1) ∧
    exportControlArt33PatchedMinFine (x + 1) ≤ exportControlArt33PatchedMinFine x + 5 ∧
    exportControlArt33PatchedMinFine x ≤ exportControlArt33Fine.evalMax x := by
  have hnonempty := exportControlArt33Fine.evalRange_nonempty (by decide) (by decide) x
  have hmax := exportControlArt33Fine.evalMax_step_bounded_of_continuous rfl (by decide) x
  have hjump := exportControlArt33Fine.evalMin_jump_at_cutoff (by decide)
  have hpatch :=
    ({ exportControlArt33Fine with threshold := 10_000_000 } : FixedToMultipleFine).evalMin_step_bounded_of_continuous
      rfl (by decide) x
  have hpatch_le_max : exportControlArt33PatchedMinFine x ≤ exportControlArt33Fine.evalMax x := by
    unfold exportControlArt33PatchedMinFine exportControlArt33Fine
      FixedToMultipleFine.evalMin FixedToMultipleFine.evalMax FixedToMultipleFine.cutoff
    simp only [↓reduceIte, Nat.div_one]
    split <;> split <;> omega
  exact ⟨hnonempty, hmax.1, hmax.2, by simpa [exportControlArt33Fine, FixedToMultipleFine.cutoff] using hjump,
    hpatch.1, hpatch.2, hpatch_le_max⟩

/-! ## 3. PRC Commercial Bank Law (2015) Arts. 73(2) & 79 (`CommercialBankFines`) Bridge -/

/-- Two-regime fixed-to-multiple fine schedule for Commercial Bank Law Arts. 73(2) & 79:
`< 50,000 yuan`: `[50,000, 500,000]` yuan; `≥ 50,000 yuan`: `[1x, 5x]` illegal gain. -/
@[legal_model] def commercialBankArt73Fine : FixedToMultipleFine :=
  { threshold := 5_000_000
    thresholdInclusive := true
    fixedMin := 5_000_000
    fixedMax := 50_000_000
    multMinNum := 1
    multMaxNum := 5
    multDen := 1 }

@[legal_model] def commercialBankArt73FineModel : LegalModel FixedToMultipleFine :=
  ⟨{ source := ⟨⟨.registered "cn_03_008", "2015-10-01", (.ordinary 73), "2"⟩,
       "有前款规定情形的，由国务院银行业监督管理机构责令改正，有违法所得的，没收违法所得，违法所得五万元以上的，并处违法所得一倍以上五倍以下罚款；没有违法所得或者违法所得不足五万元的，处五万元以上五十万元以下罚款。"⟩
     methods := [.literal]
     conclusion := "商业银行法第 73 条第 2 款（及第 79 条相同幅度）的罚款下限在 5 万元端点连续衔接，而罚款上限在违法所得 5 万元至不足 10 万元区间内严格低于无/低违法所得档的 50 万元上限（上限倒挂）。"
     scopeNote := "仅建模通常法定罚款幅度与倒挂区间，不建模没收违法所得、民事赔偿或第 74 条五十万元门槛。"
     assumptions := ["金额以分计，五万元以上含本数，零表示没有违法所得。"]
     externalFacts := ["构成第 73 条或第 79 条违法情形及违法所得金额核定。"] },
   commercialBankArt73Fine⟩

/-- Verbatim universal equivalence between `commercialBankArt73Fine.evalRange` and
`CommercialBankFines.fineRange`. -/
theorem commercialBankArt73_agrees_with_kernel (gain : Nat) :
    commercialBankArt73Fine.evalRange gain = CommercialBankFines.fineRange gain := by
  unfold commercialBankArt73Fine FixedToMultipleFine.evalRange FixedToMultipleFine.evalMin
    FixedToMultipleFine.evalMax FixedToMultipleFine.cutoff CommercialBankFines.fineRange
  by_cases h : gain < 5_000_000 <;> simp [h]

/-- Exact ceiling-inversion band derived directly from `FixedToMultipleFine.evalMax_inversion_band_iff`,
together with continuous floor monotonicity (`evalMin_step_bounded_of_continuous`).
(Bridge re-derivation of an already-registered `CommercialBankFines` finding; 不作为独立新条目入库。) -/
theorem commercialBankArt73_ceiling_inversion_and_floor_continuous {a b : Nat} (hab : a ≤ b) :
    (commercialBankArt73Fine.evalMax b < commercialBankArt73Fine.evalMax a ↔
      a < 5_000_000 ∧ 5_000_000 ≤ b ∧ b < 10_000_000) ∧
    commercialBankArt73Fine.evalMin a ≤ commercialBankArt73Fine.evalMin b := by
  constructor
  · rw [commercialBankArt73Fine.evalMax_inversion_band_iff hab]
    simp only [commercialBankArt73Fine, FixedToMultipleFine.cutoff, ↓reduceIte, Nat.div_one]
    omega
  · exact (commercialBankArt73Fine.evalMin_monotone_iff (by decide)).mpr (by decide) a b hab

/-! ## 4. PRC Labor Contract Law (2012) Art. 47(1)–(2) (`LaborContract`) Bridge -/

/-- Threshold-coupled dual-cap specification for Labor Contract Law Art. 47(2):
`baseCap := 3 * localAvgWageFen`, `factorCap := 24` half-months (`12` years), `scaleDen := 2`. -/
@[legal_model] def laborArt47DualCap (localAvgWageFen : Nat) : CoupledDualCap :=
  { baseCap := 3 * localAvgWageFen
    factorCap := 24
    scaleDen := 2 }

@[legal_model] def laborArt47DualCapModel : LegalModel (Nat → CoupledDualCap) :=
  ⟨{ source := LawSource.SourceText.fromFamily laborContractFamily .amended2012 (.ordinary 47) "2"
       "劳动者月工资高于用人单位所在直辖市、设区的市级人民政府公布的本地区上年度职工月平均工资三倍的，向其支付经济补偿的标准按职工月平均工资三倍的数额支付，向其支付经济补偿的年限最高不超过十二年。"
     methods := [.literal]
     supporting :=
       [⟨LawSource.SourceText.fromFamily laborContractFamily .amended2012 (.ordinary 47) "1"
          "经济补偿按劳动者在本单位工作的年限，每满一年支付一个月工资的标准向劳动者支付。六个月以上不满一年的，按一年计算；不满六个月的，向劳动者支付半个月工资的经济补偿。",
         .relatedProvision, "第 47 条第 1 款界定按半月数计付年限与月工资乘积基准。"⟩]
     conclusion := "劳动合同法第 47 条第 2 款构成典型的双封顶耦合触发结构：当月工资跨越三倍社平工资 1 分时同时截断计付基数与 12 年上限，导致超过 12 年工龄劳动者的经济补偿严格骤降；解除双封顶耦合或改设连续总额上限均可全局消除断崖。"
     scopeNote := "仅建模第 47 条第 1–2 款经济补偿算式与两种修法补丁的单调性结构，不涉及第 97 条施行前分段衔接。"
     assumptions := ["工资与社平工资均以分计，工龄以 countedHalfMonths 折算为半月数。"]
     externalFacts := ["解除或终止前十二个月平均工资、当地上年度职工月平均工资及本单位工作年限。"] },
   laborArt47DualCap⟩

/-- Verbatim universal equivalence between `CoupledDualCap` (`evalCoupled`, `evalUncoupled`,
`evalTotalCap`) and `LaborContract` (`severanceFen`, `severancePatchedFen`,
`severancePatchedTotalCapFen`). -/
theorem laborArt47_agrees_with_kernel (t : Tenure) (wageFen localAvgWageFen : Nat) :
    (laborArt47DualCap localAvgWageFen).evalCoupled (countedHalfMonths t) wageFen =
      LaborContract.severanceFen t wageFen localAvgWageFen ∧
    (laborArt47DualCap localAvgWageFen).evalUncoupled (countedHalfMonths t) wageFen =
      LaborContract.severancePatchedFen t wageFen localAvgWageFen ∧
    (laborArt47DualCap localAvgWageFen).evalTotalCap (countedHalfMonths t) wageFen =
      LaborContract.severancePatchedTotalCapFen t wageFen localAvgWageFen := by
  refine ⟨rfl, rfl, ?_⟩
  unfold laborArt47DualCap CoupledDualCap.evalTotalCap CoupledDualCap.evalUncoupled
    LaborContract.severancePatchedTotalCapFen LaborContract.severancePatchedFen
  have hcap : 24 * (3 * localAvgWageFen) / 2 = 36 * localAvgWageFen := by omega
  rw [hcap]

/-- Universal Art. 47(2) cliff at `3 * avg → 3 * avg + 1` (for all `avg > 0` and tenure `> 12`
years) derived directly from `CoupledDualCap.evalCoupled_cliff_at_cap`, together with global
monotonicity of both uncoupled and total-cap patches.
(Bridge re-derivation of an already-registered `LaborContract` finding; 不作为独立新条目入库。) -/
theorem laborArt47_cliff_and_patches_from_kernel
    (t : Tenure) (avg : Nat) (havg : 0 < avg) (ht : 25 ≤ countedHalfMonths t) :
    HasAdjacentCliff ((laborArt47DualCap avg).evalCoupled (countedHalfMonths t)) (3 * avg) ∧
    (∀ w1 w2, w1 ≤ w2 →
      (laborArt47DualCap avg).evalUncoupled (countedHalfMonths t) w1 ≤
        (laborArt47DualCap avg).evalUncoupled (countedHalfMonths t) w2) ∧
    (∀ w1 w2, w1 ≤ w2 →
      (laborArt47DualCap avg).evalTotalCap (countedHalfMonths t) w1 ≤
        (laborArt47DualCap avg).evalTotalCap (countedHalfMonths t) w2) := by
  refine ⟨?_, ?_, ?_⟩
  · have hdrop : 2 ≤ (countedHalfMonths t - 24) * (3 * avg) := by
      have h1 : 1 ≤ countedHalfMonths t - 24 := by omega
      have h2 : 3 ≤ 3 * avg := by omega
      have h3 : 1 * 3 ≤ (countedHalfMonths t - 24) * (3 * avg) := Nat.mul_le_mul h1 h2
      omega
    exact (laborArt47DualCap avg).evalCoupled_cliff_at_cap
      (show 0 < (laborArt47DualCap avg).scaleDen by simp [laborArt47DualCap])
      (show (laborArt47DualCap avg).factorCap < countedHalfMonths t by simp [laborArt47DualCap]; omega)
      (by simpa [laborArt47DualCap] using hdrop)
  · intro w1 w2 hw
    exact (laborArt47DualCap avg).evalUncoupled_monotone_base (countedHalfMonths t) hw
  · intro w1 w2 hw
    exact ((laborArt47DualCap avg).evalTotalCap_monotone_and_bounded (Nat.le_refl (countedHalfMonths t)) hw).1

/-! ## 5. PRC Highway Law (2017) Art. 74 (`HighwayFine`) Bridge & Tier Partition Check -/

/-- Two-regime fixed-to-multiple fine ceiling for Highway Law Art. 74:
no illegal gain (`gain = 0`, i.e., `< 1`): up to `20,000` yuan (`2,000,000` fen);
positive illegal gain (`gain ≥ 1`): up to `3x` illegal gain. -/
@[legal_model] def highwayArt74Fine : FixedToMultipleFine :=
  { threshold := 1
    thresholdInclusive := true
    fixedMin := 0
    fixedMax := 2_000_000
    multMinNum := 0
    multMaxNum := 3
    multDen := 1 }

/-- Complementary two-tier partition of illegal gain (`{0}` vs. `[1, ∞)`) for Highway Law Art. 74. -/
@[legal_model] def highwayArt74Tiers : List IntervalTier :=
  [ { lo := 0, loInclusive := true, hi := some 0, hiInclusive := true }
  , { lo := 0, loInclusive := false, hi := none, hiInclusive := false } ]

@[legal_model] def highwayArt74FineModel : LegalModel FixedToMultipleFine :=
  ⟨{ source := ⟨⟨.registered "cn_05_026", "2017-11-05", (.ordinary 74), "1"⟩,
       "违反法律或者国务院有关规定，擅自在公路上设卡、收费的，由交通主管部门责令停止违法行为，没收违法所得，可以处违法所得三倍以下的罚款，没有违法所得的，可以处二万元以下的罚款；对负有直接责任的主管人员和其他直接责任人员，依法给予行政处分。"⟩
     methods := [.literal]
     conclusion := "公路法第 74 条的罚款上限在违法所得由 0 元升至 1 分至 6,666.66 元区间内严格低于无违法所得时的 2 万元上限（存在上限倒挂），但两档区间互补穷尽无真空无重叠。"
     scopeNote := "仅建模罚款上限分档及倒挂区间，不建模没收违法所得或行政处分。"
     assumptions := ["金额以分计，0 表示没有违法所得。"]
     externalFacts := ["擅自在公路上设卡收费之认定及违法所得金额。"] },
   highwayArt74Fine⟩

@[legal_model] def highwayArt74TiersModel : LegalModel (List IntervalTier) :=
  ⟨{ source := highwayArt74FineModel.reading.source
     methods := [.literal]
     conclusion := "第 74 条“没有违法所得”（= 0）与“有违法所得”（> 0）构成全非负整数域上的互补唯一划分。"
     scopeNote := "仅验证分档区间的互补穷尽性。" },
   highwayArt74Tiers⟩

@[legal_model] def highwayArt74TiersMapping : LegalModel.EnumerationMapping highwayArt74TiersModel :=
  { entries :=
      [ ("没有违法所得", [{ lo := 0, loInclusive := true, hi := some 0, hiInclusive := true }])
      , ("违法所得三倍以下", [{ lo := 0, loInclusive := false, hi := none, hiInclusive := false }]) ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- Verbatim universal equality between `highwayArt74Fine.evalMax` and `HighwayFine.ceilingFen`. -/
theorem highwayArt74_agrees_with_kernel (gainFen : Nat) :
    highwayArt74Fine.evalMax gainFen = HighwayFine.ceilingFen gainFen := by
  unfold highwayArt74Fine FixedToMultipleFine.evalMax FixedToMultipleFine.cutoff
    HighwayFine.ceilingFen
  by_cases h : gainFen = 0
  · simp [h]
  · have hnot : ¬ gainFen < 1 := by omega
    simp [h, hnot]

/-- Exact ceiling-inversion band `1 ≤ g ≤ 666_666` derived directly from
`FixedToMultipleFine.evalMax_inversion_band_iff`, plus unique tier membership across all `Nat`.
(Bridge re-derivation of an already-registered `HighwayFine` finding; 不作为独立新条目入库。) -/
theorem highwayArt74_inversion_and_partition_from_kernel (g : Nat) :
    (HighwayFine.ceilingFen g < HighwayFine.ceilingFen 0 ↔ 1 ≤ g ∧ g ≤ 666_666) ∧
    (highwayArt74Tiers.filter (fun t => t.contains g)).length = 1 := by
  constructor
  · rw [← highwayArt74_agrees_with_kernel g, ← highwayArt74_agrees_with_kernel 0]
    rw [highwayArt74Fine.evalMax_inversion_band_iff (Nat.zero_le g)]
    simp only [highwayArt74Fine, FixedToMultipleFine.cutoff, ↓reduceIte, Nat.div_one]
    omega
  · exact complementary_tiers_unique_match highwayArt74Tiers (by decide) g

end CnLaw.Semantics.StatutorySchedule
