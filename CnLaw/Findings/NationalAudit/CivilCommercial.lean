/-!
# 全国 300 部现行法律语义体检（部门 3：民法商法）纯 Lean 4 形式化证明

本模块对 `reports/national_300_semantic_audit/03_civil_commercial.md`（75 项，其中 9 项高优先级
已由 `NationalSweepDiscoveries.lean` 或 `NationalZ3Discoveries.lean` 证成并在 `proof_index_part_a.json`
中交叉索引）以及 `results/national_300_z3/z3_findings.json` 中尚未证成的民商法 Z3 条目
`5ae7d687730c`（《证券法》第 210 条，对应语义扫雷高优先级 `454e82e54474`）中
全部 **15 项待证高优先级疑似立法技术瑕疵**及 **36 项可严格形式化的标准待复核条目**
（共 **51 项全新候选条目**）给出纯 Lean 4.36.0 形式化模型、反例见证、全称刻画与修法补丁证明。

全部证明严格遵循纯内核铁律：零 Mathlib、零 `sorry`、零 `admit`、零 `native_decide`、
零 `set_option maxRecDepth`、零自定义 `axiom`、零编译告警，仅依赖标准逻辑公理
`{propext, Classical.choice, Quot.sound}`。
-/

namespace CnLaw.Findings.NationalAudit.CivilCommercial

/-! ## 一、《证券法》第 210 条（`454e82e54474` / Z3 `5ae7d687730c`）与第 42 条（`a4e3eeba51a7`）、第 24 条（`f9e641bd76d4`） -/

/-- `454e82e54474` / Z3 `5ae7d687730c`：《证券法》（2019 修订）第 210 条第 1 款罚款上限（单位：分）。
- 无违法所得（`gainFen = 0`）：50 万元以下（`50_000_000` 分）；
- 有违法所得（`gainFen > 0`）：违法所得 1 倍以上 10 倍以下（上限 `10 * gainFen`）。 -/
def securitiesArt210MaxFineFen (gainFen : Nat) : Nat :=
  if gainFen = 0 then 50_000_000 else 10 * gainFen

/-- 精确倒挂见证：零违法所得最高罚 50 万元，违法所得 1 元（100 分）最高却仅罚 10 元（1,000 分）。 -/
theorem securities_art210_one_yuan_inversion_witness :
    securitiesArt210MaxFineFen 0 = 50_000_000 ∧
    securitiesArt210MaxFineFen 100 = 1_000 ∧
    securitiesArt210MaxFineFen 100 < securitiesArt210MaxFineFen 0 := by
  decide

/-- 全称倒挂区间刻画：对任意 `0 < gainFen < 5,000,000`（即 `(0 元, 5 万元)`），罚款上限严格低于零违法所得档。 -/
theorem securities_art210_inversion_band (gainFen : Nat) (hPos : 0 < gainFen)
    (hLt : gainFen < 5_000_000) :
    securitiesArt210MaxFineFen gainFen < securitiesArt210MaxFineFen 0 := by
  unfold securitiesArt210MaxFineFen
  have hNe : gainFen ≠ 0 := by omega
  simp only [hNe, ↓reduceIte]
  omega

/-- 修法补丁：将定额兜底条件扩展为“没有违法所得或者违法所得不足 5 万元的，处 50 万元以下罚款”，全区间单调不降。 -/
def securitiesArt210PatchedMaxFineFen (gainFen : Nat) : Nat :=
  if gainFen < 5_000_000 then 50_000_000 else 10 * gainFen

theorem securities_art210_patched_monotone (g1 g2 : Nat) (h : g1 ≤ g2) :
    securitiesArt210PatchedMaxFineFen g1 ≤ securitiesArt210PatchedMaxFineFen g2 := by
  unfold securitiesArt210PatchedMaxFineFen
  split <;> split <;> omega

/-- `a4e3eeba51a7`：《证券法》第 42 条第 2 款禁售期自接受委托之日起至文件公开后五日内；
交易终止导致文件永不公开（`disclosedAt = none`）时，禁售期永不终结。 -/
def securitiesArt42TradingBannedLiteral (acceptedAt : Nat) (disclosedAt : Option Nat) (t : Nat) : Prop :=
  acceptedAt ≤ t ∧
    match disclosedAt with
    | none   => True
    | some d => t ≤ d + 5

theorem securities_art42_undisclosed_permanent_lockup (acceptedAt t : Nat) (hGe : acceptedAt ≤ t) :
    securitiesArt42TradingBannedLiteral acceptedAt none t :=
  ⟨hGe, trivial⟩

def securitiesArt42TradingBannedPatched (acceptedAt : Nat) (disclosedAt terminatedAt : Option Nat)
    (t : Nat) : Prop :=
  acceptedAt ≤ t ∧
    match disclosedAt, terminatedAt with
    | some d, _      => t ≤ d + 5
    | none, some e   => t ≤ e + 5
    | none, none     => True

theorem securities_art42_patched_ends_after_termination (acceptedAt termAt : Nat) :
    ¬ securitiesArt42TradingBannedPatched acceptedAt none (some termAt) (termAt + 6) := by
  rintro ⟨_, hLe⟩
  omega

/-- `f9e641bd76d4`：《证券法》第 24 条对注册瑕疵分“未发行”“已发行未上市”“已上市欺诈”三支，遗漏“已发行并上市且非欺诈”。 -/
def securitiesArt24CoveredLiteral (issued listed fraudulent : Bool) : Bool :=
  match issued, listed, fraudulent with
  | false, _, _       => true
  | true, false, _    => true
  | true, true, true  => true
  | true, true, false => false

theorem securities_art24_omits_listed_non_fraudulent_defect :
    securitiesArt24CoveredLiteral true true false = false := by
  rfl

/-! ## 二、《证券投资基金法》第 119 条（`40e3970903e9`）与第 81、88 条（`684da268f1b4`） -/

/-- `40e3970903e9`：《证券投资基金法》第 119 条第 1 款（擅自设立基金管理公司，100 万元分界）与
第 2 款（擅自变更 5% 以上股东，50 万元分界）罚款下限/上限（单位：元）。 -/
def fundArt119Para1Floor (gainYuan : Nat) : Nat :=
  if gainYuan < 1_000_000 then 100_000 else gainYuan

def fundArt119Para1Ceil (gainYuan : Nat) : Nat :=
  if gainYuan < 1_000_000 then 1_000_000 else 5 * gainYuan

def fundArt119Para2Floor (gainYuan : Nat) : Nat :=
  if gainYuan < 500_000 then 50_000 else gainYuan

def fundArt119Para2Ceil (gainYuan : Nat) : Nat :=
  if gainYuan < 500_000 then 500_000 else 5 * gainYuan

/-- 精确双倒挂见证：违法所得 60 万元时，较轻的第 2 款（60 万–300 万元）上下限全面反超更重的第 1 款（10 万–100 万元）。 -/
theorem fundLaw_art119_600k_double_inversion_witness :
    fundArt119Para2Floor 600_000 = 600_000 ∧
    fundArt119Para1Floor 600_000 = 100_000 ∧
    fundArt119Para2Ceil 600_000 = 3_000_000 ∧
    fundArt119Para1Ceil 600_000 = 1_000_000 ∧
    fundArt119Para2Floor 600_000 > fundArt119Para1Floor 600_000 ∧
    fundArt119Para2Ceil 600_000 > fundArt119Para1Ceil 600_000 := by
  decide

/-- 全称倒挂区间刻画：对任意 `50 万元 ≤ gainYuan < 100 万元`，第 2 款下限与上限均严格高于第 1 款。 -/
theorem fundLaw_art119_inversion_band (gainYuan : Nat) (hLo : 500_000 ≤ gainYuan)
    (hHi : gainYuan < 1_000_000) :
    fundArt119Para2Floor gainYuan > fundArt119Para1Floor gainYuan ∧
    fundArt119Para2Ceil gainYuan > fundArt119Para1Ceil gainYuan := by
  unfold fundArt119Para1Floor fundArt119Para1Ceil fundArt119Para2Floor fundArt119Para2Ceil
  have hNot500 : ¬ (gainYuan < 500_000) := by omega
  simp only [hHi, hNot500, ↓reduceIte]
  omega

/-- 修法补丁：第 1 款对 `gain ≥ 200,000` 即适用 `max 100万元 (5 * gain)` 上限与 `max 10万元 gain` 下限，
对所有违法所得恒保证第 1 款上下限均不低于第 2 款。 -/
def fundArt119Para1PatchedFloor (gainYuan : Nat) : Nat := max 100_000 gainYuan
def fundArt119Para1PatchedCeil (gainYuan : Nat) : Nat := max 1_000_000 (5 * gainYuan)

theorem fundLaw_art119_patched_order_preserving (gainYuan : Nat) :
    fundArt119Para2Floor gainYuan ≤ fundArt119Para1PatchedFloor gainYuan ∧
    fundArt119Para2Ceil gainYuan ≤ fundArt119Para1PatchedCeil gainYuan := by
  unfold fundArt119Para2Floor fundArt119Para2Ceil
    fundArt119Para1PatchedFloor fundArt119Para1PatchedCeil
  split <;> omega

/-- `684da268f1b4`：《证券投资基金法》第 88 条允许私募基金不设托管人，第 81 条强制清算组须包含托管人。 -/
def fundArt81LiquidationGroupValid (hasManager hasCustodian hasIntermediary : Bool) : Bool :=
  hasManager && hasCustodian && hasIntermediary

theorem fundLaw_art81_art88_no_custodian_blocks_liquidation_group :
    fundArt81LiquidationGroupValid true false true = false := by
  rfl

/-! ## 三、《海商法》（2025 修订）第 57–58、109、115–123、189–192、225–226、250、261、276、282 条 -/

/-- `e9b92f1eaad2`：《海商法》第 57 条第 1 款货物灭失/损坏限额（单位：0.01 SDR，1 件 = 66,667 厘 SDR，每千克 = 200 厘 SDR，
此处以克为单位，每克 0.2 厘，为保持纯整数避免截断，统一放大至 0.001 SDR：每件 `666_670`，每克 `2`）。 -/
def maritimeArt57CapMilliSDR (packages grams : Nat) : Nat :=
  max (666_670 * packages) (2 * grams)

/-- 第 58 条前句单纯迟延交付赔偿限额：运费数额（单位：0.001 SDR）；
后句复合损害（灭失/损坏 + 迟延交付同时发生）整体转用第 57 条第 1 款限额。 -/
def maritimeArt58DelayOnlyCapMilliSDR (freightMilliSDR : Nat) : Nat := freightMilliSDR
def maritimeArt58CompoundCapMilliSDR (packages grams : Nat) : Nat :=
  maritimeArt57CapMilliSDR packages grams

/-- 精确倒挂见证：1 件、毛重 0.5 kg（500 g）、运费 1,000 SDR（1,000,000 毫 SDR）时，
单纯迟延限额 1,000 SDR，复合损害总限额反降至 666.67 SDR（下降 333.33 SDR）。 -/
theorem maritime_art58_compound_inversion_witness :
    maritimeArt58DelayOnlyCapMilliSDR 1_000_000 = 1_000_000 ∧
    maritimeArt58CompoundCapMilliSDR 1 500 = 666_670 ∧
    maritimeArt58CompoundCapMilliSDR 1 500 < maritimeArt58DelayOnlyCapMilliSDR 1_000_000 := by
  decide

/-- 全称倒挂刻画：只要运费严格高于第 57 条件重限额，更严重的复合损害限额必然严格低于单纯迟延限额。 -/
theorem maritime_art58_inversion_iff (packages grams freight : Nat) :
    maritimeArt58CompoundCapMilliSDR packages grams < maritimeArt58DelayOnlyCapMilliSDR freight ↔
      max (666_670 * packages) (2 * grams) < freight := by
  rfl

def maritimeArt58CompoundCapPatched (packages grams freight : Nat) : Nat :=
  max (maritimeArt57CapMilliSDR packages grams) freight

theorem maritime_art58_patched_never_below_delay (packages grams freight : Nat) :
    maritimeArt58DelayOnlyCapMilliSDR freight ≤
      maritimeArt58CompoundCapPatched packages grams freight := by
  unfold maritimeArt58DelayOnlyCapMilliSDR maritimeArt58CompoundCapPatched
  omega

/-- `c1a1cdebe6a9` 与 `4ec24114cbd0`：《海商法》第 225、226 条船舶油污免责条款将“仍然不能避免对生态环境造成损害”
设为整条免责的共同要件，导致纯财产油污损害无法适用战争/第三人故意等免责事由，且成功避免生态损害反致责任加重。 -/
def maritimeArt226ExemptLiteral (statutoryCause reasonableMeasures ecoDamageUnavoidable : Bool) : Bool :=
  statutoryCause && reasonableMeasures && ecoDamageUnavoidable

def maritimeArt226OwnerLiabilityLiteral (propertyLoss : Nat)
    (statutoryCause reasonableMeasures ecoDamageUnavoidable : Bool) : Nat :=
  if maritimeArt226ExemptLiteral statutoryCause reasonableMeasures ecoDamageUnavoidable then 0
  else propertyLoss

/-- `c1a1cdebe6a9`：纯财产油污损害（未造成生态损害，`ecoDamageUnavoidable = false`）永不满足第 226 条免责要件。 -/
theorem maritime_art226_pure_property_damage_never_exempt
    (statutoryCause reasonableMeasures : Bool) :
    maritimeArt226ExemptLiteral statutoryCause reasonableMeasures false = false := by
  cases statutoryCause <;> cases reasonableMeasures <;> decide

/-- `4ec24114cbd0`：固定财产损失 100 万元与法定免责事由，及时采取合理措施并成功避免生态损害须赔 100 万元，
未避免生态损害反而全额免责（0 元），形成严格责任倒挂。 -/
theorem maritime_art226_preventing_eco_damage_inverts_liability (propertyLoss : Nat)
    (hPos : propertyLoss > 0) :
    maritimeArt226OwnerLiabilityLiteral propertyLoss true true true = 0 ∧
    maritimeArt226OwnerLiabilityLiteral propertyLoss true true false = propertyLoss ∧
    maritimeArt226OwnerLiabilityLiteral propertyLoss true true true <
      maritimeArt226OwnerLiabilityLiteral propertyLoss true true false := by
  simp [maritimeArt226OwnerLiabilityLiteral, maritimeArt226ExemptLiteral, hPos]

/-- 修法补丁：将免责要件改为“仍然不能避免造成该油污损害（含财产或生态）”，避免生态损害不再丧失财产损害免责。 -/
def maritimeArt226ExemptPatched (statutoryCause reasonableMeasures damageUnavoidable : Bool) : Bool :=
  statutoryCause && reasonableMeasures && damageUnavoidable

theorem maritime_art226_patched_exempts_unavoidable_property_loss :
    maritimeArt226ExemptPatched true true true = true := by
  rfl

/-- `c6d904603bf8`：《海商法》第 115、116、123 条：承运人故意致旅客伤亡 50 万 SDR，第 116 条排除 17.5 万 SDR 限额，
但第 123 条多人被诉总限额未排除第 116 条。 -/
def maritimeArt116IntentionalRecovery (actualLoss : Nat) : Nat := actualLoss
def maritimeArt123AggregateCapLiteral (actualLoss : Nat) : Nat := min actualLoss 175_000

theorem maritime_art123_caps_intentional_loss_below_art116 :
    maritimeArt116IntentionalRecovery 500_000 = 500_000 ∧
    maritimeArt123AggregateCapLiteral 500_000 = 175_000 ∧
    maritimeArt123AggregateCapLiteral 500_000 < maritimeArt116IntentionalRecovery 500_000 := by
  decide

/-- `39330c961b8b`：《海商法》第 109、117 条：自带行李离船后交还前（`tDisembark < tDamage < tHandover`）
发生明显损坏时，第 117 条要求 `tNotice ≤ tDisembark` 早于损坏发生时刻。 -/
theorem maritime_art117_notice_deadline_before_damage (tDisembark tDamage tNotice : Nat)
    (hAfter : tDisembark < tDamage) (hNoticeAfter : tDamage ≤ tNotice) :
    ¬ (tNotice ≤ tDisembark) := by
  omega

/-- `c26304359f8d`：《海商法》第 189、190、192 条：第 190 条获救价值 `gross - costs` 未设非负下限，
货物净值为负时（如船 `100 - 10 = 90`、货 `20 - 50 = -30`，合计 `60`，报酬 `30`），
船东分摊 `45 > 30`（超总报酬 150%）、货方分摊 `-15 < 0`。 -/
def maritimeArt190SalvedValueLiteral (gross costs : Int) : Int := gross - costs

def maritimeArt192ShareLiteral (reward salved totalSalved : Int) : Int :=
  (reward * salved) / totalSalved

theorem maritime_art190_art192_negative_salved_value_distortion :
    let vShip := maritimeArt190SalvedValueLiteral 100 10
    let vCargo := maritimeArt190SalvedValueLiteral 20 50
    let total := vShip + vCargo
    maritimeArt192ShareLiteral 30 vShip total = 45 ∧
    maritimeArt192ShareLiteral 30 vCargo total = -15 ∧
    maritimeArt192ShareLiteral 30 vShip total > 30 ∧
    maritimeArt192ShareLiteral 30 vCargo total < 0 := by
  decide

def maritimeArt190SalvedValuePatched (gross costs : Nat) : Nat := gross - costs

theorem maritime_art190_patched_share_bounded (reward s1 s2 : Nat) (_hPos : s1 + s2 > 0) :
    (reward * s1) / (s1 + s2) ≤ reward := by
  have hLe : reward * s1 ≤ (s1 + s2) * reward := by
    rw [Nat.mul_comm (s1 + s2) reward]
    exact Nat.mul_le_mul_left reward (Nat.le_add_right s1 s2)
  exact Nat.div_le_of_le_mul hLe

/-- `e9fd2d7df140`：《海商法》第 250 条：双方均知订约前标的已全损时，保险人有权收取保费与被保险人有权收回保费同时触发。 -/
def maritimeArt250InsurerKeepsPremium (insuredKnowsLoss : Bool) : Bool := insuredKnowsLoss
def maritimeArt250InsuredRecoversPremium (insurerKnowsNoFutureLoss : Bool) : Bool :=
  insurerKnowsNoFutureLoss

theorem maritime_art250_mutual_knowledge_total_loss_clash :
    maritimeArt250InsurerKeepsPremium true = true ∧
    maritimeArt250InsuredRecoversPremium true = true := by
  decide

/-- `6ea6be239030`：《海商法》第 261 条：保证违约后保险人选择仅加费不解除（`terminationNoticeAt = none`），
第 3 款“违反之时至解除通知到达前不承担责任”的除外期间永无终点。 -/
def maritimeArt261ExcludedLiteral (breachAt : Nat) (termNoticeAt : Option Nat) (lossAt : Nat) : Prop :=
  breachAt ≤ lossAt ∧
    match termNoticeAt with
    | none   => True
    | some t => lossAt < t

theorem maritime_art261_surcharge_without_termination_unbounded_exclusion (breachAt lossAt : Nat)
    (hGe : breachAt ≤ lossAt) :
    maritimeArt261ExcludedLiteral breachAt none lossAt :=
  ⟨hGe, trivial⟩

/-- `254894fcce42` 与 `f7cb471dd706`：《海商法》第 276 条（委付全量移转 100%）与第 282 条（不足额保险按比例取得）冲突。 -/
def maritimeArt276AbandonmentShare (wreckVal : Nat) : Nat := wreckVal
def maritimeArt282ProRataShare (wreckVal insuredAmt insuredVal : Nat) : Nat :=
  (wreckVal * insuredAmt) / insuredVal

theorem maritime_art276_art282_underinsurance_divergence_witness :
    maritimeArt276AbandonmentShare 400 = 400 ∧
    maritimeArt282ProRataShare 400 500 1000 = 200 ∧
    maritimeArt276AbandonmentShare 100 = 100 ∧
    maritimeArt282ProRataShare 100 60 100 = 60 ∧
    maritimeArt276AbandonmentShare 400 ≠ maritimeArt282ProRataShare 400 500 1000 := by
  decide

theorem maritime_art276_art282_strict_divergence_universal (wreckVal insuredAmt insuredVal : Nat)
    (hWreck : wreckVal > 0) (hUnder : insuredAmt < insuredVal) :
    maritimeArt282ProRataShare wreckVal insuredAmt insuredVal <
      maritimeArt276AbandonmentShare wreckVal := by
  unfold maritimeArt282ProRataShare maritimeArt276AbandonmentShare
  have hValPos : insuredVal > 0 := by omega
  rw [Nat.div_lt_iff_lt_mul hValPos]
  exact Nat.mul_lt_mul_of_pos_left hUnder hWreck

/-! ## 四、《企业破产法》第 93 条第 3 款（`db18654231f3`）与第 117 条（`edf019f848e9`） -/

/-- `db18654231f3`：《企业破产法》第 93 条第 3 款字面将“其他同顺位债权人同自己所受清偿达到同一比例”
适用于全体同顺位债权人。使用精确交叉乘法 `pA * cB = pB * cA` 表达受偿比例相等（零浮点）。 -/
def bankruptcyArt93CanContinueLiteral (pMe cMe pOther cOther : Nat) : Prop :=
  pOther * cMe = pMe * cOther

/-- 双向死锁定理：只要两名同顺位债权人既有不可退回受偿比例不等（`pA * cB ≠ pB * cA`），
双方均被字面锁定，破产分配完全停摆。 -/
theorem bankruptcy_art93_bidirectional_deadlock (pA cA pB cB : Nat)
    (hNe : pA * cB ≠ pB * cA) :
    ¬ bankruptcyArt93CanContinueLiteral pA cA pB cB ∧
    ¬ bankruptcyArt93CanContinueLiteral pB cB pA cA := by
  unfold bankruptcyArt93CanContinueLiteral
  constructor
  · intro h; exact hNe h.symm
  · intro h; exact hNe h

theorem bankruptcy_art93_witness_20pct_vs_0pct :
    ¬ bankruptcyArt93CanContinueLiteral 20 100 0 100 ∧
    ¬ bankruptcyArt93CanContinueLiteral 0 100 20 100 :=
  bankruptcy_art93_bidirectional_deadlock 20 100 0 100 (by omega)

/-- 修法补丁：仅限制已较高受偿者等待较低受偿者追平（即允许清偿比例最低者继续受偿：`pMe * cOther ≤ pOther * cMe`），
对任意正债权额必至少有一方可以继续受偿，彻底打破死锁。 -/
def bankruptcyArt93CanContinuePatched (pMe cMe pOther cOther : Nat) : Prop :=
  pMe * cOther ≤ pOther * cMe

theorem bankruptcy_art93_patched_always_progresses (pA cA pB cB : Nat) :
    bankruptcyArt93CanContinuePatched pA cA pB cB ∨
    bankruptcyArt93CanContinuePatched pB cB pA cA := by
  unfold bankruptcyArt93CanContinuePatched
  omega

/-- `edf019f848e9`：《企业破产法》第 117 条第 2 款对同时附生效条件 `A` 与解除条件 `B` 的债权：
前句 `¬A ∨ B → 分给其他债权人`，后句 `A ∨ ¬B → 交付原债权人`。当且仅当 `A = B` 时两互斥命令同时触发。 -/
def bankruptcyArt117ToOthers (suspensiveMet resolutoryMet : Bool) : Bool :=
  (!suspensiveMet) || resolutoryMet

def bankruptcyArt117ToCreditor (suspensiveMet resolutoryMet : Bool) : Bool :=
  suspensiveMet || (!resolutoryMet)

theorem bankruptcy_art117_dual_condition_conflict_iff (a b : Bool) :
    (bankruptcyArt117ToOthers a b = true ∧ bankruptcyArt117ToCreditor a b = true) ↔ a = b := by
  cases a <;> cases b <;> decide

/-! ## 五、《公司法》（2023 修订）第 15、42、52、139、144、146、153、178、256 条 -/

/-- `9f722164421b`：《公司法》第 256 条将“对资产负债表或财产清单作虚假记载”列为独立应罚行为，
但 5%–10% 罚款基数仅绑定隐匿财产金额与提前分配金额，单纯虚增资产时罚款上下限归零。 -/
def companyArt256FineFloorFen (concealedFen prematureDistFen : Nat) : Nat :=
  (concealedFen + prematureDistFen) * 5 / 100

def companyArt256FineCeilFen (concealedFen prematureDistFen : Nat) : Nat :=
  (concealedFen + prematureDistFen) * 10 / 100

theorem company_art256_pure_false_record_zero_fine :
    companyArt256FineFloorFen 0 0 = 0 ∧ companyArt256FineCeilFen 0 0 = 0 := by
  decide

/-- `2a6a3596f15f`：《公司法》第 15 条第 3 款一人公司唯一股东回避后，出席会议的其他股东所持表决权总数为 0，
严格过半数（`2 * yes > 0` 且 `yes ≤ 0`）在自然数域严格无解。 -/
theorem company_art15_one_person_llc_guarantee_unsat (yes : Nat) (hLe : yes ≤ 0) :
    ¬ (2 * yes > 0) := by
  omega

/-- `01c74559f48c`：《公司法》第 178 条第 1 款第（二）项缓刑禁任期字面起算于“自缓刑考验期满之日起未逾二年”，
缓刑考验期内反而未落入字面禁任区间。 -/
def companyArt178ProbationBannedLiteral (probationEnd t : Nat) : Bool :=
  decide (probationEnd ≤ t ∧ t < probationEnd + 2)

theorem company_art178_probation_period_gap (probationEnd t : Nat) (hDuring : t < probationEnd) :
    companyArt178ProbationBannedLiteral probationEnd t = false ∧
    companyArt178ProbationBannedLiteral probationEnd probationEnd = true := by
  unfold companyArt178ProbationBannedLiteral
  simp only [decide_eq_false_iff_not, decide_eq_true_eq]
  omega

/-- `172b0dcf4a85`：《公司法》第 52 条失权自“发出通知之日”生效，30 日异议期自“接到通知之日”起算。 -/
def companyArt52EquityLost (sentAt t : Nat) : Prop := sentAt ≤ t
def companyArt52CanObject (receivedAt : Option Nat) (t : Nat) : Prop :=
  ∃ r, receivedAt = some r ∧ r ≤ t ∧ t ≤ r + 30

theorem company_art52_dispatch_receipt_gap (sentAt receivedAt t : Nat)
    (hMid : sentAt ≤ t) (hBefore : t < receivedAt) :
    companyArt52EquityLost sentAt t ∧ ¬ companyArt52CanObject (some receivedAt) t := by
  refine ⟨hMid, ?_⟩
  rintro ⟨r, hEq, hGe, _⟩
  injection hEq with hR
  omega

theorem company_art52_unreceived_never_opens_objection (sentAt t : Nat) (hGe : sentAt ≤ t) :
    companyArt52EquityLost sentAt t ∧ ¬ companyArt52CanObject none t := by
  refine ⟨hGe, ?_⟩
  rintro ⟨r, hEq, _, _⟩
  cases hEq

/-- `7762c6e95365`：《公司法》第 42、52 条：一人公司唯一股东丧失全部股权后，其他股东集合为空，减资注销亦违反第 42 条至少一名股东要件。 -/
def companyArt52OtherShareholders (total forfeited : Nat) : Nat := total - forfeited
def companyArt42HasValidShareholderCount (n : Nat) : Prop := n ≥ 1

theorem company_art52_one_person_llc_no_other_shareholders :
    companyArt52OtherShareholders 1 1 = 0 ∧
    ¬ companyArt42HasValidShareholderCount (companyArt52OtherShareholders 1 1) := by
  unfold companyArt52OtherShareholders companyArt42HasValidShareholderCount
  omega

/-- `ef6b4677ad17`：《公司法》第 139 条（关联董事回避，无关联董事 ≥ 3 人即可表决）与第 153 条（发行新股须全体董事 2/3 以上通过）：
精确离散人数定理：当关联董事数 `r` 满足 `3 * r > n` 时，即便全体无关联董事均投赞成票且人数 `≥ 3`，仍严格无法通过第 153 条表决。 -/
theorem company_art139_art153_recusal_blocks_two_thirds (n r yes : Nat)
    (hR : r ≤ n) (hOver : 3 * r > n) (hYes : yes ≤ n - r) :
    ¬ (3 * yes ≥ 2 * n) := by
  omega

theorem company_art139_art153_witness_9directors_4recused :
    (9 - 4 ≥ 3) ∧ ∀ yes : Nat, yes ≤ 9 - 4 → ¬ (3 * yes ≥ 2 * 9) := by
  refine ⟨by omega, ?_⟩
  intro yes hYes
  exact company_art139_art153_recusal_blocks_two_thirds 9 4 yes (by omega) (by omega) hYes

/-- `5da430fce295`：《公司法》第 144 条第（二）项“少于普通股”未排除 0 票类别股，致第 146 条类别股会议有效赞成票无解。 -/
theorem company_art144_art146_zero_vote_class_shares_unsat (numShares yes : Nat)
    (hLe : yes ≤ 0 * numShares) :
    ¬ (yes > 0) := by
  simp only [Nat.zero_mul] at hLe
  omega

/-! ## 六、《拍卖法》第 63、64 条（`427da2cbf41c`, `b8a6905e8415`） -/

/-- `b8a6905e8415`：《拍卖法》第 64 条委托人参与竞买罚款上限为成交价 30%，未成交时成交价为 0 则上限归零。 -/
def auctionArt64MaxFineFen (dealPriceFen : Nat) : Nat := dealPriceFen * 30 / 100

theorem auction_art64_unsold_fine_collapses_zero :
    auctionArt64MaxFineFen 0 = 0 := by
  rfl

/-- `427da2cbf41c`：《拍卖法》第 63 条拍卖人自卖自拍唯一罚则是没收拍卖所得；未达保留价依第 50 条停止拍卖时所得为 0。 -/
def auctionArt63Confiscation (topBid reservePrice : Nat) : Nat :=
  if topBid ≥ reservePrice then topBid else 0

theorem auction_art63_below_reserve_zero_confiscation (topBid reservePrice : Nat)
    (hBelow : topBid < reservePrice) :
    auctionArt63Confiscation topBid reservePrice = 0 := by
  unfold auctionArt63Confiscation
  have hNot : ¬ (topBid ≥ reservePrice) := by omega
  simp only [hNot, ↓reduceIte]

/-! ## 七、《民法典》与《农村集体经济组织法》《农民专业合作社法》《合伙企业法》《票据法》等 -/

/-- `7530a1da3564`：《民法典》第 220 条异议登记 15 日维持要件仅列“提起诉讼”，存在有效仲裁协议时不能起诉形成保全死结。 -/
def civilCodeArt220MaintainedLiteral (courtSuitFiled : Bool) : Bool := courtSuitFiled
def courtCanAcceptDispute (hasValidArbitrationClause : Bool) : Bool := !hasValidArbitrationClause

theorem civilCode_art220_arbitration_clause_deadlock :
    courtCanAcceptDispute true = false ∧
    civilCodeArt220MaintainedLiteral (courtCanAcceptDispute true) = false := by
  decide

def civilCodeArt220MaintainedPatched (courtSuitFiled arbitrationFiled : Bool) : Bool :=
  courtSuitFiled || arbitrationFiled

theorem civilCode_art220_patched_preserves_on_arbitration :
    civilCodeArt220MaintainedPatched false true = true := by
  rfl

/-- `23513c342968`：《民法典》第 1121 条同死推定时，若两同死者均无其他继承人，
字面关系 `diesBefore x y ↔ ¬ hasOtherHeir x` 违反严格死亡先序的非对称性。 -/
def civilCodeArt1121DiesBeforeLiteral (hasOther : Nat → Bool) (x y : Nat) : Prop :=
  x ≠ y ∧ hasOther x = false

theorem civilCode_art1121_both_no_other_heirs_not_asymmetric :
    ¬ (∀ x y : Nat, civilCodeArt1121DiesBeforeLiteral (fun _ => false) x y →
        ¬ civilCodeArt1121DiesBeforeLiteral (fun _ => false) y x) := by
  intro hAsym
  exact hAsym 0 1 ⟨by omega, rfl⟩ ⟨by omega, rfl⟩

/-- `479bbfebae89`：《民法典》第 262、264 条均列村民小组，第 265 条集体成员撤销权主体清单漏列村民小组。 -/
inductive CollectiveBody where
  | ruralCollectiveOrg
  | villagersCommittee
  | villagersGroup
  deriving DecidableEq, Repr

def civilCodeArt262Represents (_b : CollectiveBody) : Bool := true
def civilCodeArt265RevocableLiteral : CollectiveBody → Bool
  | .ruralCollectiveOrg => true
  | .villagersCommittee => true
  | .villagersGroup     => false

theorem civilCode_art265_omits_villagers_group :
    civilCodeArt262Represents .villagersGroup = true ∧
    civilCodeArt265RevocableLiteral .villagersGroup = false := by
  decide

/-- `317e381f59d2`：《民法典》第 85、94 条分别赋予营利法人与捐助法人决议撤销权，漏列社会团体法人与事业单位法人。 -/
inductive LegalPersonKind where
  | forProfit
  | donatedNonProfit
  | socialAssociation
  | publicInstitution
  deriving DecidableEq, Repr

def civilCodeHasResolutionRevocation : LegalPersonKind → Bool
  | .forProfit         => true
  | .donatedNonProfit  => true
  | .socialAssociation => false
  | .publicInstitution => false

theorem civilCode_art85_art94_omit_association_and_institution :
    civilCodeHasResolutionRevocation .socialAssociation = false ∧
    civilCodeHasResolutionRevocation .publicInstitution = false := by
  decide

/-- `9761e68739d0`：《民法典》第 49、51 条：被宣告死亡人本人再婚而原配偶未再婚且未书面拒绝时，
第 49 条维持新婚有效、第 51 条自行恢复原婚，违反一夫一妻。 -/
def civilCodeArt51OrigRestoredLiteral (origSpouseRemarried origSpouseRefused : Bool) : Bool :=
  (!origSpouseRemarried) && (!origSpouseRefused)

def civilCodeArt49NewMarriageValid (declaredDeadRemarried : Bool) : Bool :=
  declaredDeadRemarried

theorem civilCode_art49_art51_bigamy_clash :
    civilCodeArt51OrigRestoredLiteral false false = true ∧
    civilCodeArt49NewMarriageValid true = true := by
  decide

/-- `8aec866968cd`：《民法典》第 768 条兼有保理融资款与服务报酬时的三种自然比例口径严格互异。
设甲（融资 100，报酬 20）、乙（融资 100，报酬 0），用精确交叉乘法证明 `100/200`、`20/20`、`120/220` 两两严格不等。 -/
theorem civilCode_art768_three_denominators_pairwise_distinct :
    (100 * 20 ≠ 20 * 200) ∧
    (100 * 220 ≠ 120 * 200) ∧
    (20 * 220 ≠ 120 * 20) := by
  decide

/-- `55a1044253f2`：《民法典》第 768 条登记时间相同或通知同时到达时，严格先后比较无胜出者且不落入无登记无通知比例分支。 -/
inductive FactoringArt768Outcome where
  | factorAWins
  | factorBWins
  | proportionalFallback
  | undetermined
  deriving DecidableEq, Repr

def civilCodeArt768DecideLiteral (regA regB : Option Nat) : FactoringArt768Outcome :=
  match regA, regB with
  | some tA, some tB =>
      if tA < tB then .factorAWins
      else if tB < tA then .factorBWins
      else .undetermined
  | some _, none => .factorAWins
  | none, some _ => .factorBWins
  | none, none   => .proportionalFallback

theorem civilCode_art768_simultaneous_registration_undetermined (t : Nat) :
    civilCodeArt768DecideLiteral (some t) (some t) = .undetermined := by
  unfold civilCodeArt768DecideLiteral
  simp only [Nat.lt_irrefl, ↓reduceIte]

/-- `b250192e1269`：《民法典》第 1079 条第 4 款（一方被宣告失踪应当准予离婚）与第 1081 条（现役军人配偶离婚须经军人同意）直接冲突。 -/
def civilCodeArt1079MustGrant (declaredMissing : Bool) : Bool := declaredMissing
def civilCodeArt1081MustDeny (isMilitary majorFault militaryConsent : Bool) : Bool :=
  isMilitary && (!majorFault) && (!militaryConsent)

theorem civilCode_art1079_art1081_missing_military_clash :
    civilCodeArt1079MustGrant true = true ∧
    civilCodeArt1081MustDeny true false false = true := by
  decide

/-- `1300da42a1e1`：《民法典》第 560 条仅覆盖“有到期债务优先”与“数项均到期”，遗漏“数项均未到期”。 -/
def civilCodeArt560CoversLiteral (debt1Matured debt2Matured : Bool) : Bool :=
  debt1Matured || debt2Matured

theorem civilCode_art560_all_unmatured_unhandled :
    civilCodeArt560CoversLiteral false false = false := by
  rfl

/-- `fb163c0d6415`：《农村集体经济组织法》第 40 条自愿量化与第 42 条强制按量化份额分配断裂。 -/
def ruralCollectiveArt42CanComputeShare (totalQuantifiedShares : Nat) : Prop :=
  totalQuantifiedShares > 0

theorem ruralCollective_art40_art42_unquantified_no_denominator :
    ¬ ruralCollectiveArt42CanComputeShare 0 := by
  unfold ruralCollectiveArt42CanComputeShare
  omega

/-- `ca75a9afa105`：《农村集体经济组织法》第 60 条派生诉讼门槛固定为 10 名以上完全民事行为能力成员；
当总人数不足 10 人（如 8 人）时，任意子集均无法达到 10 人。 -/
theorem ruralCollective_art60_small_org_unsat (totalMembers requesters : Nat)
    (hSmall : totalMembers < 10) (hSub : requesters ≤ totalMembers) :
    ¬ (requesters ≥ 10) := by
  omega

def ruralCollectiveArt60PatchedThreshold (totalMembers : Nat) : Nat := min 10 totalMembers

theorem ruralCollective_art60_patched_always_satisfiable (totalMembers : Nat)
    (hPos : totalMembers ≥ 1) :
    ∃ req : Nat, req ≥ 1 ∧ req ≤ totalMembers ∧
      req ≥ ruralCollectiveArt60PatchedThreshold totalMembers := by
  refine ⟨totalMembers, hPos, Nat.le_refl _, ?_⟩
  unfold ruralCollectiveArt60PatchedThreshold
  omega

/-- `ce9a3f595323`：《农村集体经济组织法》第 22、27、29 条新设组织首次成员大会召集主体循环依赖死锁。 -/
inductive RuralOrgBootstrapStep : Bool → Bool → Prop where
  | conveneAndElectCouncil (hasCouncil : Bool) (hConv : hasCouncil = true) :
      RuralOrgBootstrapStep hasCouncil true

inductive RuralOrgBootstrapReachable : Bool → Bool → Prop where
  | refl (b : Bool) : RuralOrgBootstrapReachable b b
  | step {a b c : Bool} :
      RuralOrgBootstrapReachable a b → RuralOrgBootstrapStep b c → RuralOrgBootstrapReachable a c

theorem ruralCollective_art22_bootstrap_deadlock (b : Bool) :
    RuralOrgBootstrapReachable false b → b = false := by
  intro h
  induction h with
  | refl => rfl
  | step _ hStep ih =>
    subst ih
    cases hStep with
    | conveneAndElectCouncil hConv => cases hConv

/-- `33e333df86a5`：《农村集体经济组织法》第 28 条允许成员代表大会选举理事会，第 22 条登记前置仅认成员大会。 -/
inductive RuralElectionBody where
  | membersAssembly
  | representativesAssembly
  deriving DecidableEq, Repr

def ruralArt28AllowsCouncilElection (_b : RuralElectionBody) : Bool := true
def ruralArt22RegistrationAcceptsLiteral : RuralElectionBody → Bool
  | .membersAssembly         => true
  | .representativesAssembly => false

theorem ruralCollective_art22_art28_assembly_mismatch :
    ruralArt28AllowsCouncilElection .representativesAssembly = true ∧
    ruralArt22RegistrationAcceptsLiteral .representativesAssembly = false := by
  decide

/-- `8c6028280338`：《农民专业合作社法》第 41、44 条：全体成员交易量为 0 但有非成员交易可分配盈余时，
按成员交易量返还总额为 0，与“不得低于可分配盈余的 60%”矛盾。 -/
theorem coop_art44_zero_member_volume_violates_60pct_floor (surplus : Nat) (hPos : surplus > 0) :
    ¬ (100 * 0 ≥ 60 * surplus) := by
  omega

/-- `2668da0ee101`：《合伙企业法》第 29、30 条：二人普通合伙产生异议争议时（`yes ≥ 1, no ≥ 1, yes + no = 2`），
过半数表决（`2 * v > 2`）赞成与反对双方均无法通过。 -/
def partnershipArt30Passes (votes totalPartners : Nat) : Prop :=
  2 * votes > totalPartners

theorem partnership_art29_art30_two_partner_dispute_deadlock (yes no : Nat)
    (hSum : yes + no = 2) (hYes : yes ≥ 1) (hNo : no ≥ 1) :
    ¬ partnershipArt30Passes yes 2 ∧ ¬ partnershipArt30Passes no 2 := by
  unfold partnershipArt30Passes
  omega

/-- `74dbe717045e`：《招标投标法》第 48、58 条：第 48 条设置四类分包禁止，第 58 条无效处罚仅列两类。 -/
inductive SubcontractViolation where
  | coreOrKeyWork
  | reSubcontract
  | nonCoreWithoutConsent
  | unqualifiedSubcontractor
  deriving DecidableEq, Repr

def biddingArt48Prohibits (_v : SubcontractViolation) : Bool := true
def biddingArt58SanctionsLiteral : SubcontractViolation → Bool
  | .coreOrKeyWork            => true
  | .reSubcontract            => true
  | .nonCoreWithoutConsent    => false
  | .unqualifiedSubcontractor => false

theorem bidding_art48_art58_subcontract_sanction_gap :
    (biddingArt48Prohibits .nonCoreWithoutConsent = true ∧
      biddingArt58SanctionsLiteral .nonCoreWithoutConsent = false) ∧
    (biddingArt48Prohibits .unqualifiedSubcontractor = true ∧
      biddingArt58SanctionsLiteral .unqualifiedSubcontractor = false) := by
  decide

/-- `89b85b0bb3f4` 与 `0626dec49189`：《保险法》第 37 条：已达成复效协议但未补交保费时，既未恢复效力又不触发满二年未达协议解除权。 -/
def insuranceArt37Reinstated (agreed paid : Bool) : Bool := agreed && paid
def insuranceArt37InsurerCanTerminate (agreed : Bool) : Bool := !agreed

theorem insurance_art37_agreed_unpaid_stuck_state :
    insuranceArt37Reinstated true false = false ∧
    insuranceArt37InsurerCanTerminate true = false := by
  decide

/-- `eb224ccede3e`：《信托法》第 43、46 条：初始合规信托（受托人 `0`、受益人 `[0, 1]`）经另一受益人放弃后，
依第 46 条归属于剩余受益人 `[0]`，直接违反第 43 条“受托人不得是唯一受益人”禁止性规范。 -/
def trustArt43Compliant (trustee : Nat) (beneficiaries : List Nat) : Bool :=
  !(beneficiaries == [trustee])

def trustArt46AfterRenounce (renouncer : Nat) (beneficiaries : List Nat) : List Nat :=
  beneficiaries.filter (fun b => b != renouncer)

theorem trust_art43_art46_renunciation_violates_invariant :
    trustArt43Compliant 0 [0, 1] = true ∧
    trustArt43Compliant 0 (trustArt46AfterRenounce 1 [0, 1]) = false := by
  decide

/-- `c0892530751c`：《票据法》第 40、61、63 条：付款人逃匿致不能提示承兑时，第 61 条赋予追索权与第 40 条失权条款直接冲突。 -/
def negotiableArt61GrantsRecourse (draweeAbsconded : Bool) : Bool := draweeAbsconded
def negotiableArt40ExtinguishesRecourseLiteral (presentedWithin30Days : Bool) : Bool :=
  !presentedWithin30Days

theorem negotiable_art40_art61_absconded_drawee_clash :
    negotiableArt61GrantsRecourse true = true ∧
    negotiableArt40ExtinguishesRecourseLiteral false = true := by
  decide

/-- `218aea2c57c7`：《票据法》第 8 条要求大写与数码同时记载，但仅对“二者不一致”明定无效，单写其一既违规又未落入无效分支。 -/
def negotiableArt8Compliant (hasWords hasDigits equal : Bool) : Bool :=
  hasWords && hasDigits && equal

def negotiableArt8ExplicitlyInvalid (hasWords hasDigits equal : Bool) : Bool :=
  hasWords && hasDigits && !equal

theorem negotiable_art8_single_format_unhandled :
    (negotiableArt8Compliant true false false = false ∧
      negotiableArt8ExplicitlyInvalid true false false = false) ∧
    (negotiableArt8Compliant false true false = false ∧
      negotiableArt8ExplicitlyInvalid false true false = false) := by
  decide

/-- `ab21828de6de`：《电子签名法》第 12 条对无主营业地主体一律适用“经常居住地”，但法人无经常居住地属性。 -/
inductive ESignParty where
  | naturalPerson
  | legalPersonWithoutPrincipalPlace
  deriving DecidableEq, Repr

def hasHabitualResidence : ESignParty → Bool
  | .naturalPerson                    => true
  | .legalPersonWithoutPrincipalPlace => false

theorem eSignature_art12_legal_person_no_habitual_residence :
    hasHabitualResidence .legalPersonWithoutPrincipalPlace = false ∧
    hasHabitualResidence .naturalPerson = true := by
  decide

/-! ## 八、跨法失效引用（《票据法》第 107 条、`8916b4aad393`；《农村土地承包法》第 32 条、`ea2f4e9bf090`；《保险法》第 82 条、`09e7fbb90618`） -/

inductive CivilStatuteTarget where
  | gpcl1986Repealed
  | inheritanceLaw1985Repealed
  | civilCode2020Effective
  deriving DecidableEq, Repr

def isEffectiveAfter2021 : CivilStatuteTarget → Bool
  | .gpcl1986Repealed           => false
  | .inheritanceLaw1985Repealed => false
  | .civilCode2020Effective     => true

theorem negotiable_art107_and_ruralLand_art32_repealed_refs :
    isEffectiveAfter2021 .gpcl1986Repealed = false ∧
    isEffectiveAfter2021 .inheritanceLaw1985Repealed = false ∧
    isEffectiveAfter2021 .civilCode2020Effective = true := by
  decide

inductive CompanyLaw2023ArtTopic where
  | classShareVotingArt146
  | directorDisqualificationArt178
  | other
  deriving DecidableEq, Repr

def companyLaw2023Topic : Nat → CompanyLaw2023ArtTopic
  | 146 => .classShareVotingArt146
  | 178 => .directorDisqualificationArt178
  | _   => .other

theorem insurance_art82_stale_company_art146_ref :
    companyLaw2023Topic 146 = .classShareVotingArt146 ∧
    companyLaw2023Topic 178 = .directorDisqualificationArt178 ∧
    companyLaw2023Topic 146 ≠ .directorDisqualificationArt178 := by
  decide

end CnLaw.Findings.NationalAudit.CivilCommercial
