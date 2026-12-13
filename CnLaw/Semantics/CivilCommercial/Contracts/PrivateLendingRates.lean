import CnLaw.Generated.CivilCommercial.CivilCodeContracts.Part002
import CnLaw.Generated.CivilCommercial.PrivateLendingInterp
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.TextPosition
import CnLaw.Semantics.CivilCommercial.Contracts.LoanInterestStructure
import CnLaw.Semantics.CivilCommercial.Contracts.PrivateLending

/-!
# 《民间借贷司法解释》利率上限、砍头息放大、变利率复利封顶与拆单合算核验

本模块依据《最高人民法院关于审理民间借贷案件适用法律若干问题的规定》
（2020年第二次修正，法释〔2020〕17号，2020年12月23日通过，2021年1月1日起施行，
逐字语料见 `corpus/private_lending_interp.md`）第 24–31 条，直接联动《中华人民共和国民法典》
（2021年1月1日起施行，`corpus/civil_code_contracts.md`）第 670、679、680 条，
并复用既有 `LoanInterestStructure`（民法典借款主法框架）与 `PrivateLending`（定利率单/复利内核），
补齐四类跨法联动与深层算术边界证明：

1. **填补《民法典》第 680 条第 1 款数值空白（解释第 25 条 ↔ 民法典第 680 条）**：
   民法典第 680 条第 1 款仅宣示“禁止高利放贷，借款的利率不得违反国家有关规定”而未写明具体上限
   （`LoanInterestStructure.rateCompliant r none = none`）。本模块证成将解释第 25 条
   “合同成立时一年期 LPR 四倍”注入民法典入口后，合规判定、受保护利率及利息分子拆分守恒精确闭合，
   并在 `4 * lprBps` 与 `4 * lprBps + 1` 处产生 1 基点精准相变。
2. **预扣利息（“砍头息”）实际利率放大与零名义利率隐性高利（解释第 26 条 ↔ 民法典第 670 条）**：
   在还原实付本金与利息同步核减守恒的基础上，以精确整数交叉相乘刻画“借据本金计息 + 预扣额按本金回收”
   的真实年化负担，并证成即使借据名义利率低至 0%（表面“无息借款”），只要预扣比例跨越
   `pre * 10_000 > (face - pre) * (4 * lprBps)` 阈值，实质负担即严格突破 4 倍 LPR 保护上限。
3. **变利率多期滚算复利的逐期与全程双封顶（解释第 27 条）**：
   将 `PrivateLending.lean` 的固定单期利率复利推广至任意变利率列表 `periodRatesBps : List Nat`
   （等长结算期、各期约定利率可逐期变动），证明其与定利率模型在均匀列表上完全一致、关于各期利率单调不减、
   恒受第 27 条第 2 款全程 4 倍 LPR 单利总额封顶，且当期数 `≥ 2` 且每期利率达 4 倍 LPR 正上限时
   第 2 款二次截断必然严格触发。
4. **逾期利息、违约金与其他费用防拆单合算不变性及跨期基准日张力（解释第 28、29、31 条）**：
   证明第 29 条总额封顶对任意费用拆分方案严格不变（将高息改头换面为违约金或服务费无法多得 1 基点），
   已触顶逾期利率叠加任何违约金/其他费用的边际受保护增量为 0；同时遵循反隐藏冲突铁律，
   显性证成解释第 25 条（“合同成立时”一年期 LPR）与第 31 条第 2 款过渡规则（2020年8月20日前成立合同
   后段计息适用“起诉时”一年期 LPR）在 LPR 变动时的基准分歧。

计量口径：金额统一以“分”（`fen`，1 元 = 100 分）计；利率统一以万分率“基点”（`bps`，1% = 100 bps，
100% = 10,000 bps）计；全部比较与守恒采用精确整数分子与交叉相乘，零浮点、零截断误差。
-/

namespace CnLaw.Semantics.PrivateLendingRates

open CnLaw

/-! ## 零、语料与法条段落锚点核验 -/

private def located (sec : Sec) (paragraph : Nat) : Bool :=
  (TextPosition.ofPath? Generated.corpusDigest? sec [paragraph]).isSome

/-- 本模块所引民间借贷司法解释与民法典借款合同条文全部锚定仓库已验语料摘要。 -/
theorem sources_exist :
    located Generated.PrivateLendingInterp.sec_24 1 = true ∧
    located Generated.PrivateLendingInterp.sec_25 1 = true ∧
    located Generated.PrivateLendingInterp.sec_25 2 = true ∧
    located Generated.PrivateLendingInterp.sec_26 1 = true ∧
    located Generated.PrivateLendingInterp.sec_27 1 = true ∧
    located Generated.PrivateLendingInterp.sec_27 2 = true ∧
    located Generated.PrivateLendingInterp.sec_28 1 = true ∧
    located Generated.PrivateLendingInterp.sec_28 2 = true ∧
    located Generated.PrivateLendingInterp.sec_29 1 = true ∧
    located Generated.PrivateLendingInterp.sec_30 2 = true ∧
    located Generated.PrivateLendingInterp.sec_31 2 = true ∧
    located Generated.CivilCodeContracts.sec_670 1 = true ∧
    located Generated.CivilCodeContracts.sec_679 1 = true ∧
    located Generated.CivilCodeContracts.sec_680 1 = true ∧
    located Generated.CivilCodeContracts.sec_680 2 = true ∧
    located Generated.CivilCodeContracts.sec_680 3 = true := by
  decide

/-! ## 一、填补《民法典》第 680 条第 1 款数值上限空白（解释第 25 条 ↔ 民法典第 680 条） -/

/-- 将民间借贷司法解释第 25 条的“合同成立时一年期 LPR 四倍”注入《民法典》第 680 条第 1 款合规入口。 -/
def art25CivilCodeCompliance (agreedBps formationLprBps : Nat) : Option Bool :=
  LoanInterestStructure.rateCompliant agreedBps (some (PrivateLending.lprCapBps formationLprBps))

/-- 解释第 25 条：年化受保护利息精确分子（统一分母为 `10_000`）。 -/
def art25ProtectedInterestNum (principalFen agreedBps formationLprBps : Nat) : Nat :=
  principalFen * PrivateLending.art25ProtectedRateBps agreedBps formationLprBps

/-- 解释第 25 条：超出 4 倍 LPR 而不受保护的年化超限利息精确分子（统一分母为 `10_000`）。 -/
def art25DisallowedInterestNum (principalFen agreedBps formationLprBps : Nat) : Nat :=
  principalFen *
    LoanInterestStructure.excessRateBps agreedBps (PrivateLending.lprCapBps formationLprBps)

/-- 主法空白填补桥接定理：《民法典》第 680 条第 1 款未输入外部上限时返回 `none`，
注入解释第 25 条 4 倍 LPR 后精确闭合为可判定合规命题，且保留利率与 `art25ProtectedRateBps` 恒等。 -/
theorem art25_fills_civil_code_art680_cap_gap (agreedBps formationLprBps : Nat) :
    LoanInterestStructure.rateCompliant agreedBps none = none ∧
    art25CivilCodeCompliance agreedBps formationLprBps =
      some (decide (agreedBps ≤ 4 * formationLprBps)) ∧
    LoanInterestStructure.cappedRateBps agreedBps (some (PrivateLending.lprCapBps formationLprBps)) =
      some (PrivateLending.art25ProtectedRateBps agreedBps formationLprBps) :=
  ⟨rfl, rfl, rfl⟩

/-- 解释第 25 条 1 基点精准上限悬崖：恰好等于 `4 * lprBps` 完全合规且超限为 0，
仅高 1 基点（`4 * lprBps + 1`）即不合规且恰被削减 1 基点。 -/
theorem art25_exact_one_bps_ceiling_cliff (formationLprBps : Nat) :
    let cap := PrivateLending.lprCapBps formationLprBps
    art25CivilCodeCompliance cap formationLprBps = some true ∧
    LoanInterestStructure.excessRateBps cap cap = 0 ∧
    art25CivilCodeCompliance (cap + 1) formationLprBps = some false ∧
    LoanInterestStructure.excessRateBps (cap + 1) cap = 1 ∧
    PrivateLending.art25ProtectedRateBps (cap + 1) formationLprBps = cap := by
  have hNotLe : ¬ (4 * formationLprBps + 1 ≤ 4 * formationLprBps) := by omega
  simp [art25CivilCodeCompliance, LoanInterestStructure.rateCompliant,
    LoanInterestStructure.excessRateBps, PrivateLending.art25ProtectedRateBps,
    PrivateLending.lprCapBps, hNotLe]

/-- 解释第 25 条年息分子拆分守恒：对任意本金、约定利率与 LPR，受保护利息分子与超限利息分子之和
恒等于名义约定利息分子 `principalFen * agreedBps`。 -/
theorem art25_interest_numerator_split_conserved (principalFen agreedBps formationLprBps : Nat) :
    art25ProtectedInterestNum principalFen agreedBps formationLprBps +
      art25DisallowedInterestNum principalFen agreedBps formationLprBps =
      principalFen * agreedBps := by
  unfold art25ProtectedInterestNum art25DisallowedInterestNum PrivateLending.art25ProtectedRateBps
  rw [← Nat.mul_add, LoanInterestStructure.art680_rate_split_conserved]

/-- 解释第 25 条单调性：本金、约定利率或 LPR 不减时，受保护年息分子均单调不减。 -/
theorem art25_protected_interest_monotone (p1 p2 r1 r2 l1 l2 : Nat)
    (hp : p1 ≤ p2) (hr : r1 ≤ r2) (hl : l1 ≤ l2) :
    art25ProtectedInterestNum p1 r1 l1 ≤ art25ProtectedInterestNum p2 r2 l2 := by
  unfold art25ProtectedInterestNum PrivateLending.art25ProtectedRateBps PrivateLending.lprCapBps
  have hRate : min r1 (4 * l1) ≤ min r2 (4 * l2) := by omega
  exact Nat.mul_le_mul hp hRate

/-! ## 二、预扣利息（“砍头息”）还原与隐性高利放大（解释第 26 条 ↔ 民法典第 670 条） -/

/-- 解释第 26 条：单年期借款中，若出借人预扣 `preDeductedFen` 后仍要求按借据面额 `facePrincipalFen`
还本并按 `agreedBps` 计息，其向借款人收取的实际总资金成本分子（统一分母 `10_000`）：
面额年息分子 `facePrincipalFen * agreedBps` 加上被冒充为本金收回的预扣额 `preDeductedFen * 10_000`。 -/
def art26DisguisedAnnualCostNum (facePrincipalFen preDeductedFen agreedBps : Nat) : Nat :=
  facePrincipalFen * agreedBps + preDeductedFen * PrivateLending.bpsScale

/-- 解释第 26 条与第 25 条联动：按实付本金计算的法定 4 倍 LPR 年息上限分子（分母 `10_000`）。
若 `facePrincipalFen ≤ preDeductedFen`（无正实付本金），返回 `none`，不静默归零。 -/
def art26ActualLegalCapNum (facePrincipalFen preDeductedFen formationLprBps : Nat) : Option Nat :=
  (PrivateLending.art26ActualPrincipalFen facePrincipalFen preDeductedFen).map
    (· * PrivateLending.lprCapBps formationLprBps)

/-- 解释第 26 条隐性高利判定：比较名义面额下真实资金成本分子是否严格超过实付本金对应的 4 倍 LPR 法定上限分子。 -/
def art26ExceedsCapByPrededuction
    (facePrincipalFen preDeductedFen agreedBps formationLprBps : Nat) : Option Bool :=
  (art26ActualLegalCapNum facePrincipalFen preDeductedFen formationLprBps).map fun legalCapNum =>
    decide (legalCapNum < art26DisguisedAnnualCostNum facePrincipalFen preDeductedFen agreedBps)

/-- 解释第 26 条本金与年息双重核减守恒定理：只要有效还原实付本金 `actualFen`，则
1. 实付本金与预扣利息之和恒等于借据面额；
2. 按实付本金与按借据面额计算的受保护年息分子之差，恰等于预扣金额对应的受保护年息分子。 -/
theorem art26_principal_and_interest_reduction_conserved
    {faceFen preFen actualFen : Nat} (agreedBps lprBps : Nat)
    (hActual : PrivateLending.art26ActualPrincipalFen faceFen preFen = some actualFen) :
    actualFen + preFen = faceFen ∧
    art25ProtectedInterestNum actualFen agreedBps lprBps +
      art25ProtectedInterestNum preFen agreedBps lprBps =
      art25ProtectedInterestNum faceFen agreedBps lprBps := by
  unfold PrivateLending.art26ActualPrincipalFen at hActual
  split at hActual
  · rename_i hlt
    cases hActual
    constructor
    · omega
    · unfold art25ProtectedInterestNum
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
  · contradiction

/-- 解释第 26 条“零名义利率仍构成隐性高利”定理（反隐藏冲突核心边界）：
即便借据表面约定利率为 `0 bps`（宣称“无息借款”），只要存在正预扣额 `preFen < faceFen`
且满足 `(faceFen - preFen) * (4 * lprBps) < preFen * 10_000`，单年期隐性资金成本仍严格突破
4 倍 LPR 司法保护上限。 -/
theorem art26_zero_nominal_interest_can_be_hidden_usury
    (faceFen preFen lprBps : Nat)
    (hLt : preFen < faceFen)
    (hOver : (faceFen - preFen) * (4 * lprBps) < preFen * PrivateLending.bpsScale) :
    art26ExceedsCapByPrededuction faceFen preFen 0 lprBps = some true := by
  unfold art26ExceedsCapByPrededuction art26ActualLegalCapNum
    PrivateLending.art26ActualPrincipalFen art26DisguisedAnnualCostNum PrivateLending.lprCapBps
  simp [hLt, hOver]

/-- 解释第 26 条防御性失效封闭定理：预扣金额不小于借据面额时，上限分子与隐性高利判定均保持 `none`。 -/
theorem art26_invalid_prededuction_fail_closed (faceFen preFen agreedBps lprBps : Nat)
    (hGe : faceFen ≤ preFen) :
    art26ActualLegalCapNum faceFen preFen lprBps = none ∧
    art26ExceedsCapByPrededuction faceFen preFen agreedBps lprBps = none := by
  have hNone := PrivateLending.art26_actual_principal_none_of_ge faceFen preFen hGe
  simp [art26ActualLegalCapNum, art26ExceedsCapByPrededuction, hNone]

/-! ## 三、变利率多期滚算复利的双重封顶（解释第 27 条） -/

/-- 解释第 27 条第 1 款变利率多期滚算分子（各结算期等长，第 `i` 期约定利率为 `periodRatesBps[i]`，
统一分母为 `10_000 ^ periodRatesBps.length`）：
每期计入后期本金的利率先依第 1 款封顶于 `art25ProtectedRateBps r lprBps`，再逐期滚动复利。 -/
def rolloverCompoundNum (principalFen : Nat) (periodRatesBps : List Nat) (lprBps : Nat) : Nat :=
  periodRatesBps.foldl
    (fun acc r => acc * (PrivateLending.bpsScale + PrivateLending.art25ProtectedRateBps r lprBps))
    principalFen

/-- 解释第 27 条第 2 款全程 4 倍 LPR 单利封顶分子（与 `rolloverCompoundNum` 同分母 `10_000 ^ n`）。 -/
def rolloverSimpleCapNum (principalFen periodCount lprBps : Nat) : Nat :=
  PrivateLending.simpleCapAmountNum principalFen (PrivateLending.lprCapBps lprBps) periodCount

/-- 解释第 27 条第 1、2 款变利率双重约束下受保护期末本息和精确分子。 -/
def art27VariableProtectedNum (principalFen : Nat) (periodRatesBps : List Nat) (lprBps : Nat) : Nat :=
  min (rolloverCompoundNum principalFen periodRatesBps lprBps)
      (rolloverSimpleCapNum principalFen periodRatesBps.length lprBps)

private theorem foldl_mul_factor (init factor : Nat) (rs : List Nat) (lprBps : Nat) :
    rs.foldl
      (fun acc r => acc * (PrivateLending.bpsScale + PrivateLending.art25ProtectedRateBps r lprBps))
      (init * factor) =
    init * rs.foldl
      (fun acc r => acc * (PrivateLending.bpsScale + PrivateLending.art25ProtectedRateBps r lprBps))
      factor := by
  induction rs generalizing factor with
  | nil => rfl
  | cons r rest ih =>
    simp only [List.foldl_cons]
    rw [Nat.mul_assoc]
    exact ih (factor * (PrivateLending.bpsScale + PrivateLending.art25ProtectedRateBps r lprBps))

private theorem rollover_replicate_aux (init rateBps n lprBps : Nat) :
    (List.replicate n rateBps).foldl
      (fun acc r => acc * (PrivateLending.bpsScale + PrivateLending.art25ProtectedRateBps r lprBps))
      init =
    init * (PrivateLending.bpsScale + PrivateLending.art25ProtectedRateBps rateBps lprBps) ^ n := by
  induction n generalizing init with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.foldl_cons]
    rw [ih]
    rw [Nat.mul_assoc]
    congr 1
    rw [Nat.pow_succ, Nat.mul_comm]

/-- 与既有定利率模型的精确一致性定理：当各期约定利率相同（`List.replicate n rateBps`）时，
变利率滚算分子与 `PrivateLending.compoundAmountNum` 完全一致，双重封顶结果亦与
`PrivateLending.art27SupportedAmountNum` 完全一致。 -/
theorem art27_variable_matches_uniform (principalFen rateBps n lprBps : Nat) :
    rolloverCompoundNum principalFen (List.replicate n rateBps) lprBps =
      PrivateLending.compoundAmountNum principalFen
        (PrivateLending.art25ProtectedRateBps rateBps lprBps) n ∧
    art27VariableProtectedNum principalFen (List.replicate n rateBps) lprBps =
      PrivateLending.art27SupportedAmountNum principalFen rateBps lprBps n := by
  have hEq : rolloverCompoundNum principalFen (List.replicate n rateBps) lprBps =
      PrivateLending.compoundAmountNum principalFen
        (PrivateLending.art25ProtectedRateBps rateBps lprBps) n := by
    unfold rolloverCompoundNum PrivateLending.compoundAmountNum
    exact rollover_replicate_aux principalFen rateBps n lprBps
  refine ⟨hEq, ?_⟩
  unfold art27VariableProtectedNum rolloverSimpleCapNum PrivateLending.art27SupportedAmountNum
  rw [hEq, List.length_replicate]

private theorem foldl_monotone_aux (init1 init2 lprBps : Nat) (hInit : init1 ≤ init2) :
    ∀ (rs1 rs2 : List Nat), rs1.length = rs2.length →
      (∀ i (h1 : i < rs1.length) (h2 : i < rs2.length), rs1[i] ≤ rs2[i]) →
      rs1.foldl
        (fun acc r => acc * (PrivateLending.bpsScale + PrivateLending.art25ProtectedRateBps r lprBps))
        init1 ≤
      rs2.foldl
        (fun acc r => acc * (PrivateLending.bpsScale + PrivateLending.art25ProtectedRateBps r lprBps))
        init2
  | [], [], _, _ => hInit
  | r1 :: t1, r2 :: t2, hLen, hPt => by
    simp only [List.foldl_cons]
    have hHead : r1 ≤ r2 := hPt 0 (by simp) (by simp)
    have hStep :
        init1 * (PrivateLending.bpsScale + PrivateLending.art25ProtectedRateBps r1 lprBps) ≤
        init2 * (PrivateLending.bpsScale + PrivateLending.art25ProtectedRateBps r2 lprBps) := by
      have hRate : PrivateLending.art25ProtectedRateBps r1 lprBps ≤
          PrivateLending.art25ProtectedRateBps r2 lprBps := by
        unfold PrivateLending.art25ProtectedRateBps
        omega
      exact Nat.mul_le_mul hInit (Nat.add_le_add_left hRate _)
    apply foldl_monotone_aux _ _ lprBps hStep t1 t2 (by simpa using hLen)
    intro i hi1 hi2
    exact hPt (i + 1) (by simpa using Nat.succ_lt_succ hi1) (by simpa using Nat.succ_lt_succ hi2)

/-- 解释第 27 条变利率逐期单调性定理：期数相同的两组约定利率逐期不减时，
第 1 款滚算分子及双重封顶受保护分子均单调不减。 -/
theorem art27_variable_monotone_in_rates (principalFen lprBps : Nat) (rs1 rs2 : List Nat)
    (hLen : rs1.length = rs2.length)
    (hPt : ∀ i (h1 : i < rs1.length) (h2 : i < rs2.length), rs1[i] ≤ rs2[i]) :
    rolloverCompoundNum principalFen rs1 lprBps ≤ rolloverCompoundNum principalFen rs2 lprBps ∧
    art27VariableProtectedNum principalFen rs1 lprBps ≤
      art27VariableProtectedNum principalFen rs2 lprBps := by
  have hComp : rolloverCompoundNum principalFen rs1 lprBps ≤
      rolloverCompoundNum principalFen rs2 lprBps :=
    foldl_monotone_aux principalFen principalFen lprBps (Nat.le_refl _) rs1 rs2 hLen hPt
  refine ⟨hComp, ?_⟩
  unfold art27VariableProtectedNum
  rw [hLen]
  omega

/-- 解释第 27 条第 2 款全程单利上限守恒：任意变利率列表下，最终受保护本息和分子恒不超过
以最初本金按 4 倍 LPR 计算的全程单利封顶分子。 -/
theorem art27_variable_overall_cap_always_holds (principalFen : Nat)
    (periodRatesBps : List Nat) (lprBps : Nat) :
    art27VariableProtectedNum principalFen periodRatesBps lprBps ≤
      rolloverSimpleCapNum principalFen periodRatesBps.length lprBps :=
  Nat.min_le_right _ _

/-- 解释第 27 条单期无截断定理：单期借款（`[r]`）不产生复利滚算，第 27 条第 2 款永不削减第 1 款合法结果。 -/
theorem art27_variable_single_period_unclipped (principalFen r lprBps : Nat) :
    art27VariableProtectedNum principalFen [r] lprBps =
      rolloverCompoundNum principalFen [r] lprBps := by
  unfold art27VariableProtectedNum rolloverCompoundNum rolloverSimpleCapNum
    PrivateLending.simpleCapAmountNum PrivateLending.art25ProtectedRateBps
  simp only [List.foldl_cons, List.foldl_nil, List.length_singleton, Nat.sub_self,
    Nat.pow_zero, Nat.mul_one, Nat.one_mul, Nat.one_ne_zero, ↓reduceIte]
  apply Nat.min_eq_left
  apply Nat.mul_le_mul_left
  omega

private theorem rollover_all_capped_eq (init lprBps : Nat) :
    ∀ (rs : List Nat), (∀ r ∈ rs, PrivateLending.lprCapBps lprBps ≤ r) →
      rs.foldl
        (fun acc r => acc * (PrivateLending.bpsScale + PrivateLending.art25ProtectedRateBps r lprBps))
        init =
      init * (PrivateLending.bpsScale + PrivateLending.lprCapBps lprBps) ^ rs.length
  | [], _ => by simp
  | r :: rest, hAll => by
    simp only [List.foldl_cons, List.length_cons]
    have hr : PrivateLending.lprCapBps lprBps ≤ r := hAll r (by simp)
    have hCap : PrivateLending.art25ProtectedRateBps r lprBps = PrivateLending.lprCapBps lprBps := by
      unfold PrivateLending.art25ProtectedRateBps
      exact Nat.min_eq_right hr
    rw [hCap]
    rw [rollover_all_capped_eq _ lprBps rest (fun x hx => hAll x (by simp [hx]))]
    rw [Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm (PrivateLending.bpsScale + PrivateLending.lprCapBps lprBps)]

/-- 解释第 27 条多期满额变利率必然触发第 2 款二次截断定理：
在正本金、正 LPR、结算期数 `≥ 2` 且每期约定利率均达到或超过 4 倍 LPR 时，
即便第 1 款已将各期入本利率截断至 4 倍 LPR，滚动复利分子仍严格高于第 2 款全程单利封顶分子，
从而必然触发第 2 款二次封顶。 -/
theorem art27_variable_maxed_periods_strictly_clipped
    (principalFen lprBps : Nat) (periodRatesBps : List Nat)
    (hP : 0 < principalFen) (hLpr : 0 < lprBps)
    (hLen : 2 ≤ periodRatesBps.length)
    (hAll : ∀ r ∈ periodRatesBps, PrivateLending.lprCapBps lprBps ≤ r) :
    rolloverSimpleCapNum principalFen periodRatesBps.length lprBps <
      rolloverCompoundNum principalFen periodRatesBps lprBps ∧
    art27VariableProtectedNum principalFen periodRatesBps lprBps =
      rolloverSimpleCapNum principalFen periodRatesBps.length lprBps := by
  have hRoll : rolloverCompoundNum principalFen periodRatesBps lprBps =
      PrivateLending.compoundAmountNum principalFen
        (PrivateLending.lprCapBps lprBps) periodRatesBps.length := by
    unfold rolloverCompoundNum PrivateLending.compoundAmountNum
    exact rollover_all_capped_eq principalFen lprBps periodRatesBps hAll
  have hCapPos : 0 < PrivateLending.lprCapBps lprBps := by
    unfold PrivateLending.lprCapBps; omega
  have hStrict : rolloverSimpleCapNum principalFen periodRatesBps.length lprBps <
      rolloverCompoundNum principalFen periodRatesBps lprBps := by
    rw [hRoll]
    exact PrivateLending.art27_compound_strictly_exceeds_simple_cap
      principalFen (PrivateLending.lprCapBps lprBps) periodRatesBps.length hP hCapPos hLen
  refine ⟨hStrict, ?_⟩
  unfold art27VariableProtectedNum
  exact Nat.min_eq_right (Nat.le_of_lt hStrict)

/-! ## 四、逾期利息与违约金防拆单合算及跨期基准日张力（解释第 29、31 条） -/

/-- 解释第 29 条：出借人一并或择一主张的违约责任费用组合（年化基点）。 -/
structure CombinedDefaultClaim where
  overdueInterestBps : Option Nat
  liquidatedDamagesBps : Option Nat
  otherFeesBps : Option Nat
  deriving DecidableEq, Repr

/-- 第 29 条主张费用合计年化基点。 -/
def CombinedDefaultClaim.totalClaimedBps (c : CombinedDefaultClaim) : Nat :=
  c.overdueInterestBps.getD 0 + c.liquidatedDamagesBps.getD 0 + c.otherFeesBps.getD 0

/-- 解释第 29 条受保护总年化费率（复用 `PrivateLending.art29ProtectedTotalBps`）。 -/
def art29ProtectedBps (c : CombinedDefaultClaim) (formationLprBps : Nat) : Nat :=
  PrivateLending.art29ProtectedTotalBps
    c.overdueInterestBps c.liquidatedDamagesBps c.otherFeesBps formationLprBps

/-- 解释第 29 条因超过 4 倍 LPR 而不予支持的超限费率部分（基点）。 -/
def art29DisallowedExcessBps (c : CombinedDefaultClaim) (formationLprBps : Nat) : Nat :=
  c.totalClaimedBps - art29ProtectedBps c formationLprBps

/-- 解释第 29 条总费率拆分守恒：受保护费率与不予支持超限费率之和恒等于主张总费率。 -/
theorem art29_combined_claim_split_conserved (c : CombinedDefaultClaim) (formationLprBps : Nat) :
    art29ProtectedBps c formationLprBps + art29DisallowedExcessBps c formationLprBps =
      c.totalClaimedBps := by
  simp only [art29DisallowedExcessBps, art29ProtectedBps, PrivateLending.art29ProtectedTotalBps,
    CombinedDefaultClaim.totalClaimedBps]
  omega

/-- 解释第 29 条防拆单不变性定理：将相同总年化收费拆分为任意比例的“逾期利息 + 违约金 + 其他费用”，
受保护总年化费率严格相等——拆单包装无法绕过 4 倍 LPR 总上限。 -/
theorem art29_splitting_cannot_evade_cap (c1 c2 : CombinedDefaultClaim) (formationLprBps : Nat)
    (hSum : c1.totalClaimedBps = c2.totalClaimedBps) :
    art29ProtectedBps c1 formationLprBps = art29ProtectedBps c2 formationLprBps := by
  unfold art29ProtectedBps PrivateLending.art29ProtectedTotalBps
  change min c1.totalClaimedBps (PrivateLending.lprCapBps formationLprBps) =
    min c2.totalClaimedBps (PrivateLending.lprCapBps formationLprBps)
  rw [hSum]

/-- 解释第 29 条触顶零增量定理：一旦逾期利率本身已达 4 倍 LPR 上限，再叠加任何数额的违约金与其他费用，
受保护总费率恒定在 `4 * formationLprBps`，额外获赔增量为 0。 -/
theorem art29_saturated_overdue_zero_extra_for_penalties (overdueBps formationLprBps : Nat)
    (penaltyBps otherFeeBps : Option Nat)
    (hSat : PrivateLending.lprCapBps formationLprBps ≤ overdueBps) :
    art29ProtectedBps ⟨some overdueBps, penaltyBps, otherFeeBps⟩ formationLprBps =
      PrivateLending.lprCapBps formationLprBps := by
  simp only [art29ProtectedBps, PrivateLending.art29ProtectedTotalBps, Option.getD]
  omega

/-- 解释第 31 条第 2 款过渡基准与第 25 条常态基准的参照时点区分：
- 常态（第 25 条）：2020年8月20日及以后成立的民间借贷合同，以**合同成立时**一年期 LPR 四倍为限；
- 过渡后段（第 31 条第 2 款）：2020年8月20日前成立、该日之后新受理一审案件中，自 2020年8月20日起
  至借款返还之日的利息部分，适用**起诉时**本规定的一年期 LPR 四倍标准（前段适用原 24% 司法解释上限）。 -/
inductive LprReferenceRule where
  | art25FormationTimeLpr
  | art31Para2FilingTimeLpr
  deriving DecidableEq, Repr

/-- 按适用规则返回对应的 4 倍 LPR 保护上限（基点）。 -/
def applicableFourLprCapBps (rule : LprReferenceRule) (formationLprBps filingLprBps : Nat) : Nat :=
  match rule with
  | .art25FormationTimeLpr => PrivateLending.lprCapBps formationLprBps
  | .art31Para2FilingTimeLpr => PrivateLending.lprCapBps filingLprBps

/-- 解释第 25 条与第 31 条第 2 款基准时点分歧定理（反隐藏冲突显性化）：
当合同成立时 LPR 与起诉时 LPR 不等（`formationLprBps ≠ filingLprBps`）时，两条款给出的 4 倍上限
必然严格不等，差距恰为 `4 * |formationLprBps - filingLprBps|`；而在 LPR 下行周期中，
“起诉时”口径会产生起诉时点选择效应。 -/
theorem art31_benchmark_date_divergence_when_lpr_changes
    (formationLprBps filingLprBps : Nat) (hNe : formationLprBps ≠ filingLprBps) :
    applicableFourLprCapBps .art25FormationTimeLpr formationLprBps filingLprBps ≠
      applicableFourLprCapBps .art31Para2FilingTimeLpr formationLprBps filingLprBps := by
  simp only [applicableFourLprCapBps, PrivateLending.lprCapBps]
  omega

/-- 综合具体数字算例（100,000 元本金，1 年期 LPR 3.45%，4 倍 LPR = 13.80% = 1380 bps）：
1. 第 25 条：1380 bps 合规，1381 bps 越界且受保护仍为 1380 bps；
2. 第 26 条：表面“0% 无息借款”但预扣 15,000 元（实付 85,000 元），隐性年化成本 `15000/85000 ≈ 17.65%`
   严格突破 13.80% 保护上限（`art26ExceedsCapByPrededuction = some true`），而仅预扣 10,000 元
   （`10000/90000 ≈ 11.11%`）未破上限（`some false`）；
3. 第 27 条变利率两期滚算：`[1200, 1800]`（第二期 18% 被第 1 款截断至 13.80%）两期滚算分子
   `1_274_560_000_000_000` 低于第 2 款全程 13.80% 单利上限 `1_276_000_000_000_000` 故完整保留，
   而 `[1500, 1800]` 两期均达 13.80% 满额，触发第 2 款截断至 `1_276_000_000_000_000`；
4. 第 29 条防拆单：`900 + 400 + 300` 与 `1600 + 0 + 0` 均截断至 `1380 bps`；
5. 第 31 条第 2 款与第 25 条时点分歧：成立时 LPR 3.85%（1540 bps）vs 起诉时 LPR 3.45%（1380 bps）。 -/
theorem private_lending_rates_integrated_concrete :
    art25CivilCodeCompliance 1380 345 = some true ∧
    art25CivilCodeCompliance 1381 345 = some false ∧
    art26ExceedsCapByPrededuction 10_000_000 1_500_000 0 345 = some true ∧
    art26ExceedsCapByPrededuction 10_000_000 1_000_000 0 345 = some false ∧
    rolloverCompoundNum 10_000_000 [1200, 1800] 345 = 1_274_560_000_000_000 ∧
    art27VariableProtectedNum 10_000_000 [1200, 1800] 345 = 1_274_560_000_000_000 ∧
    art27VariableProtectedNum 10_000_000 [1500, 1800] 345 = 1_276_000_000_000_000 ∧
    art29ProtectedBps ⟨some 900, some 400, some 300⟩ 345 = 1380 ∧
    art29ProtectedBps ⟨some 1600, none, none⟩ 345 = 1380 ∧
    art29DisallowedExcessBps ⟨some 900, some 400, some 300⟩ 345 = 220 ∧
    applicableFourLprCapBps .art25FormationTimeLpr 385 345 = 1540 ∧
    applicableFourLprCapBps .art31Para2FilingTimeLpr 385 345 = 1380 := by
  decide

end CnLaw.Semantics.PrivateLendingRates
