/-!
# 全国 300 部现行法律语义体检与 Z3 发现：生态环境法部门纯 Lean 4.36.0 形式化证明

本模块对 `reports/national_300_semantic_audit/07_ecological_environment.md`（共 46 项，含 17 项高优先级）
及 `results/national_300_z3/z3_findings.json` 生态环境法部门全部 5 项尚未证成的 Z3 发现
（`39900e7dd2bd`《森林法》第77条、`c1a663a83fa4`/`42d2947c0492`/`4b325d8ddf50`《草原法》第66/67/68条、
`506df5d98e5d`《水土保持法》第51条）给出纯 Lean 4.36.0 形式化证明（覆盖 14 项高优先级 + 13 项常规留存，
另 3 项高优先级 #01《矿产资源法》第67条、#02《野生动物保护法》第55条、#03《矿产资源法》第64条
已交叉链接至 `NationalSweepDiscoveries.lean` 与 `NationalZ3Discoveries.lean`）。

全部证明零 Mathlib、零 `sorry`、零 `admit`、零 `native_decide`、零 `set_option maxRecDepth`、
零自定义 `axiom`，仅依赖标准逻辑公理 `{propext, Classical.choice, Quot.sound}`。
-/

namespace CnLaw.Findings.NationalAudit.Ecological

/-! ## 1. 草原法第66/67/68条、森林法第77条、水土保持法第51条：零违法所得定额上限倒挂（高优先级 #04 #07，常规 #20；全覆 Z3 五项） -/

/-- 通用零违法所得兜底倒挂模型：无违法所得（`g = 0`）按定额上限 `zeroCapFen`，
有违法所得（`g > 0`）按倍数 `mult * g` 封顶。 -/
def zeroFallbackMaxFineFen (zeroCapFen mult gainFen : Nat) : Nat :=
  if gainFen = 0 then zeroCapFen else mult * gainFen

def zeroFallbackPatchedMaxFineFen (zeroCapFen mult gainFen : Nat) : Nat :=
  max zeroCapFen (mult * gainFen)

/-- 通用全称倒挂区间与修法单调定理。 -/
theorem zeroFallback_inversion_band (zeroCap mult g : Nat)
    (hPos : 0 < g) (hLt : mult * g < zeroCap) :
    zeroFallbackMaxFineFen zeroCap mult g < zeroFallbackMaxFineFen zeroCap mult 0 := by
  unfold zeroFallbackMaxFineFen
  have hne : g ≠ 0 := by omega
  simp [hne]
  omega

theorem zeroFallback_patched_monotone (zeroCap mult g1 g2 : Nat) (h : g1 ≤ g2) :
    zeroFallbackPatchedMaxFineFen zeroCap mult g1 ≤ zeroFallbackPatchedMaxFineFen zeroCap mult g2 := by
  unfold zeroFallbackPatchedMaxFineFen
  have hm : mult * g1 ≤ mult * g2 := Nat.mul_le_mul_left mult h
  omega

/-- #04（兼覆 Z3 `c1a663a83fa4` 第66条、`42d2947c0492` 第67条）：无违法所得上限 5 万元，1 元违法所得按 5 倍上限仅 5 元，
`(0 元, 1 万元)` 全区间严格倒挂。 -/
theorem grassland_art66_art67_inversion_witness_and_band (g : Nat)
    (hPos : 0 < g) (hLt : g < 1_000_000) :
    zeroFallbackMaxFineFen 5_000_000 5 0 = 5_000_000 ∧
    zeroFallbackMaxFineFen 5_000_000 5 100 = 500 ∧
    zeroFallbackMaxFineFen 5_000_000 5 g < zeroFallbackMaxFineFen 5_000_000 5 0 := by
  refine ⟨rfl, rfl, zeroFallback_inversion_band 5_000_000 5 g hPos (by omega)⟩

/-- #04（兼覆 Z3 `4b325d8ddf50` 《草原法》第68条）：无违法所得上限 2 万元，1 元违法所得按 2 倍上限仅 2 元，
`(0 元, 1 万元)` 全区间严格倒挂。 -/
theorem grassland_art68_inversion_witness_and_band (g : Nat)
    (hPos : 0 < g) (hLt : g < 1_000_000) :
    zeroFallbackMaxFineFen 2_000_000 2 0 = 2_000_000 ∧
    zeroFallbackMaxFineFen 2_000_000 2 100 = 200 ∧
    zeroFallbackMaxFineFen 2_000_000 2 g < zeroFallbackMaxFineFen 2_000_000 2 0 := by
  refine ⟨rfl, rfl, zeroFallback_inversion_band 2_000_000 2 g hPos (by omega)⟩

/-- #07（兼覆 Z3 `39900e7dd2bd` 《森林法》第77条）：无违法所得上限 2 万元，1 元违法所得按 3 倍上限仅 3 元，
`(0 元, 20000/3 元)` 全区间严格倒挂。 -/
theorem forest_art77_inversion_witness_and_band (g : Nat)
    (hPos : 0 < g) (hLt : 3 * g < 2_000_000) :
    zeroFallbackMaxFineFen 2_000_000 3 0 = 2_000_000 ∧
    zeroFallbackMaxFineFen 2_000_000 3 100 = 300 ∧
    zeroFallbackMaxFineFen 2_000_000 3 g < zeroFallbackMaxFineFen 2_000_000 3 0 := by
  refine ⟨rfl, rfl, zeroFallback_inversion_band 2_000_000 3 g hPos hLt⟩

/-- #20（兼覆 Z3 `506df5d98e5d` 《水土保持法》第51条）：无违法所得上限 5 万元，1 元违法所得按 5 倍上限仅 5 元，
`(0 元, 1 万元)` 全区间严格倒挂。 -/
theorem soilWater_art51_inversion_witness_and_band (g : Nat)
    (hPos : 0 < g) (hLt : g < 1_000_000) :
    zeroFallbackMaxFineFen 5_000_000 5 0 = 5_000_000 ∧
    zeroFallbackMaxFineFen 5_000_000 5 100 = 500 ∧
    zeroFallbackMaxFineFen 5_000_000 5 g < zeroFallbackMaxFineFen 5_000_000 5 0 := by
  refine ⟨rfl, rfl, zeroFallback_inversion_band 5_000_000 5 g hPos (by omega)⟩

/-! ## 2. 草原法第69条：双参数基数切换（1 元所得上限 2 元 vs 零所得上限 12 倍前三年平均产值）（高优先级 #12） -/

/-- 《草原法》第69条法定罚款上限（单位：分）：
- 没有违法所得（`gainFen = 0`）：上限为被破坏前三年平均产值 `avgOutputFen` 的 12 倍；
- 有违法所得（`gainFen > 0`）：上限为违法所得的 2 倍。 -/
def grasslandArt69MaxFineFen (avgOutputFen gainFen : Nat) : Nat :=
  if gainFen = 0 then 12 * avgOutputFen else 2 * gainFen

/-- 精确见证与全称倒挂区间：平均产值 10 万元时，零所得最高罚 120 万元，1 元所得最高仅罚 2 元；
对任意产值与满足 `0 < g < 6 * avgOutputFen` 的违法所得恒严格倒挂。 -/
theorem grassland_art69_witness_and_universal_band (avgOutputFen g : Nat)
    (hPos : 0 < g) (hLt : g < 6 * avgOutputFen) :
    grasslandArt69MaxFineFen 10_000_000 0 = 120_000_000 ∧
    grasslandArt69MaxFineFen 10_000_000 100 = 200 ∧
    grasslandArt69MaxFineFen avgOutputFen g < grasslandArt69MaxFineFen avgOutputFen 0 := by
  refine ⟨rfl, rfl, ?_⟩
  unfold grasslandArt69MaxFineFen
  have hne : g ≠ 0 := by omega
  simp [hne]
  omega

/-- 修法补丁：取 `max (12 * avgOutputFen) (2 * gainFen)`，全称单调不降。 -/
def grasslandArt69PatchedMaxFineFen (avgOutputFen gainFen : Nat) : Nat :=
  max (12 * avgOutputFen) (2 * gainFen)

theorem grassland_art69_patched_monotone (avgOutputFen g1 g2 : Nat) (h : g1 ≤ g2) :
    grasslandArt69PatchedMaxFineFen avgOutputFen g1 ≤ grasslandArt69PatchedMaxFineFen avgOutputFen g2 := by
  unfold grasslandArt69PatchedMaxFineFen
  omega

/-! ## 3. 青藏高原生态保护法第56条：10 万元临界点最低罚款跳升 90 万元断崖（高优先级 #10） -/

/-- 《青藏高原生态保护法》第56条法定最低罚款（单位：分）：
- 不足 10 万元（`< 10,000,000` 分）：最低 10 万元（`10,000,000` 分）；
- 10 万元以上（`≥ 10,000,000` 分）：最低 10 倍（`10 * gainFen`）。 -/
def qinghaiTibetArt56MinFineFen (gainFen : Nat) : Nat :=
  if gainFen < 10_000_000 then 10_000_000 else 10 * gainFen

theorem qinghaiTibet_art56_min_fine_cliff_witness :
    qinghaiTibetArt56MinFineFen 9_900_000 = 10_000_000 ∧
    qinghaiTibetArt56MinFineFen 9_999_999 = 10_000_000 ∧
    qinghaiTibetArt56MinFineFen 10_000_000 = 100_000_000 ∧
    qinghaiTibetArt56MinFineFen 9_900_000 + 90_000_000 = qinghaiTibetArt56MinFineFen 10_000_000 := by
  decide

def qinghaiTibetArt56PatchedMinFineFen (gainFen : Nat) : Nat :=
  max 10_000_000 (10 * gainFen)

theorem qinghaiTibet_art56_patched_step_bound (g : Nat) :
    qinghaiTibetArt56PatchedMinFineFen g ≤ qinghaiTibetArt56PatchedMinFineFen (g + 1) ∧
    qinghaiTibetArt56PatchedMinFineFen (g + 1) ≤ qinghaiTibetArt56PatchedMinFineFen g + 10 := by
  unfold qinghaiTibetArt56PatchedMinFineFen
  omega

/-! ## 4. 能源法第71条、野生动物保护法第52条第3款、可再生能源法第29–31条、生态环境法典第1183条：零基数罚则坍缩（高优先级 #06 #08，常规 #24 #39） -/

/-- #06 《能源法》第71条法定罚款条件：经济损失额 2 倍以下；修法补丁增设定额保底上限 `floor`。 -/
def energyArt71FineValid (loss fine : Nat) : Prop := fine ≤ 2 * loss
def energyArt71PatchedMaxFine (floor loss : Nat) : Nat := max floor (2 * loss)

theorem energyLaw_art71_zero_loss_no_positive_fine (fine floor : Nat) (hPos : 0 < fine) (hFloor : 0 < floor) :
    ¬ energyArt71FineValid 0 fine ∧
    (∃ f : Nat, 0 < f ∧ f ≤ energyArt71PatchedMaxFine floor 0) := by
  constructor
  · intro h; unfold energyArt71FineValid at h; omega
  · exact ⟨floor, hFloor, by unfold energyArt71PatchedMaxFine; omega⟩

/-- #08 《野生动物保护法》第34、52条第3款：快递企业未查验无违法所得（`gain = 0`）时，1–5 倍罚款恒为零。 -/
def wildlifeArt52Para3FineValid (gain fine : Nat) : Prop := gain ≤ fine ∧ fine ≤ 5 * gain
def wildlifeArt52Para3PatchedValid (floorLo floorHi gain fine : Nat) : Prop :=
  max floorLo gain ≤ fine ∧ fine ≤ max floorHi (5 * gain)

theorem wildlife_art52_para3_zero_gain_no_positive_fine (fine : Nat) (hPos : 0 < fine) :
    ¬ wildlifeArt52Para3FineValid 0 fine ∧
    (∃ f : Nat, 0 < f ∧ wildlifeArt52Para3PatchedValid 10_000 100_000 0 f) := by
  constructor
  · intro h; unfold wildlifeArt52Para3FineValid at h; omega
  · exact ⟨10_000, by omega, by unfold wildlifeArt52Para3PatchedValid; omega⟩

/-- #24 《可再生能源法》第29、30、31条：以“造成经济损失”为责令改正及 1 倍以下罚款前提，零损失时责令改正不触发且罚款恒为零。 -/
def renewableArt30OrderTriggered (loss : Nat) : Bool := decide (0 < loss)
def renewableArt30FineValid (loss fine : Nat) : Prop := fine ≤ loss

theorem renewableEnergy_art29_to_31_zero_loss_collapse (fine : Nat) (hPos : 0 < fine) :
    renewableArt30OrderTriggered 0 = false ∧ ¬ renewableArt30FineValid 0 fine := by
  constructor
  · rfl
  · intro h; unfold renewableArt30FineValid at h; omega

/-- #39 《生态环境法典》第1183条：按建设工程合同价款 2%–4% 罚款（精确整数乘法刻画），
无合同自建工程（`contractPrice = 0`）即便实际造价 `actualCost > 0`，法定比例罚款仍坍缩为零；
修法改以 `max contractPrice actualCost` 为基数后恒可科处正罚款。 -/
def ecoCodeArt1183FineValid (contractPrice fine : Nat) : Prop :=
  2 * contractPrice ≤ 100 * fine ∧ 100 * fine ≤ 4 * contractPrice

def ecoCodeArt1183PatchedValid (contractPrice actualCost fine : Nat) : Prop :=
  ecoCodeArt1183FineValid (max contractPrice actualCost) fine

theorem ecoCode_art1183_zero_contract_price_collapse (fine actualCostUnits100 : Nat)
    (hPos : 0 < fine) (hCost : 0 < actualCostUnits100) :
    ¬ ecoCodeArt1183FineValid 0 fine ∧
    (∃ f : Nat, 0 < f ∧ ecoCodeArt1183PatchedValid 0 (100 * actualCostUnits100) f) := by
  constructor
  · intro h; unfold ecoCodeArt1183FineValid at h; omega
  · refine ⟨2 * actualCostUnits100, by omega, ?_⟩
    unfold ecoCodeArt1183PatchedValid ecoCodeArt1183FineValid
    omega

/-! ## 5. 生态环境法典第1226条：逾期清缴碳配额罚款未乘未清缴数量之双读法分歧（常规 #40） -/

/-- 字面单价读法：仅取市场均价 `unitPrice` 的 5–10 倍，与未清缴配额数量 `unpaidTons` 完全无关。 -/
def ecoCodeArt1226LiteralMax (unitPrice _unpaidTons : Nat) : Nat := 10 * unitPrice

/-- 总额读法：取未清缴配额数量 × 市场均价的 5–10 倍。 -/
def ecoCodeArt1226TotalMax (unitPrice unpaidTons : Nat) : Nat := 10 * unitPrice * unpaidTons

/-- 精确见证与全称分歧定理：
1. 字面单价读法下未清缴 1 吨与 100 万吨罚款上限完全相同（均价 100 元/吨时均仅 1,000 元），
   若替代前款 100 万–500 万元罚款，反而倒挂 1,000 倍；
2. 对任意正单价 `p > 0` 与任意 `q > 1` 吨，两读法严格分离。 -/
theorem ecoCode_art1226_unit_vs_total_divergence (p q : Nat) (hp : 0 < p) (hq : 1 < q) :
    ecoCodeArt1226LiteralMax 100 1 = ecoCodeArt1226LiteralMax 100 1_000_000 ∧
    ecoCodeArt1226LiteralMax 100 1_000_000 < 1_000_000 ∧
    ecoCodeArt1226LiteralMax p q < ecoCodeArt1226TotalMax p q := by
  refine ⟨rfl, by decide, ?_⟩
  unfold ecoCodeArt1226LiteralMax ecoCodeArt1226TotalMax
  have h10p : 0 < 10 * p := by omega
  have hmul : 10 * p * 1 < 10 * p * q := Nat.mul_lt_mul_of_pos_left hq h10p
  simpa using hmul

/-! ## 6. 水土保持法第20、23条：25 度临界坡度“以上/以下”含本数区间重叠（常规 #30） -/

/-- 第20条禁止开垦：坡度 `≥ 25` 度（含本数）；第23条字面“禁止开垦坡度以下、五度以上”含本数即 `5 ≤ deg ≤ 25`。 -/
def soilWaterArt20Prohibited (deg : Nat) : Bool := decide (25 ≤ deg)
def soilWaterArt23LiteralMeasures (deg : Nat) : Bool := decide (5 ≤ deg ∧ deg ≤ 25)
def soilWaterArt23PatchedMeasures (deg : Nat) : Bool := decide (5 ≤ deg ∧ deg < 25)

theorem soilWater_art20_art23_overlap_at_25_and_patch (deg : Nat) :
    (soilWaterArt20Prohibited 25 = true ∧ soilWaterArt23LiteralMeasures 25 = true) ∧
    ¬ (soilWaterArt20Prohibited deg = true ∧ soilWaterArt23PatchedMeasures deg = true) ∧
    (5 ≤ deg → soilWaterArt20Prohibited deg = true ∨ soilWaterArt23PatchedMeasures deg = true) := by
  refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
  · unfold soilWaterArt20Prohibited soilWaterArt23PatchedMeasures
    simp only [decide_eq_true_eq]
    omega
  · intro h5
    unfold soilWaterArt20Prohibited soilWaterArt23PatchedMeasures
    simp only [decide_eq_true_eq]
    omega

/-! ## 7. 海岛保护法、循环经济促进法、生态环境法典、野生动物保护法、煤炭法、生物安全法、土地管理法、黑土地保护法、深海法、森林法：穷尽矩阵与义务—罚则缺口（高优先级 #05 #09 #11 #13 #14 #15 #16 #17；常规 #18 #21 #25 #27 #29 #33 #37 #42） -/

/-- #05 《海岛保护法》第35、47、50条：旅游用无居民海岛及其周边海域禁建定居场所、禁生产性养殖；
第47条第2款限陆域“在无居民海岛”，第50条仅罚建造定居场所，遗漏“周边海域+生产性养殖”。 -/
inductive IslandZone where
  | uninhabitedIslandLand
  | surroundingSea
  deriving DecidableEq, Repr

inductive TourismIslandProhibitedAct where
  | buildResidence
  | productiveAquaculture
  deriving DecidableEq, Repr

def islandArt35Prohibited (_ : IslandZone) (_ : TourismIslandProhibitedAct) : Bool := true

def islandArt47Or50Penalized (z : IslandZone) (a : TourismIslandProhibitedAct) : Bool :=
  match z, a with
  | .uninhabitedIslandLand, _              => true
  | .surroundingSea,        .buildResidence => true
  | .surroundingSea,        .productiveAquaculture => false

theorem islandProtection_art35_art47_art50_sea_aquaculture_gap :
    islandArt35Prohibited .surroundingSea .productiveAquaculture = true ∧
    islandArt47Or50Penalized .surroundingSea .productiveAquaculture = false := by
  decide

/-- #09 《循环经济促进法》第54条：禁止生产、销售、使用粘土砖，但逾期继续违法吊销执照仅覆盖生产、销售，漏列使用。 -/
inductive ClayBrickAct where
  | produce
  | sell
  | use
  deriving DecidableEq, Repr

def circularArt54Prohibited (_ : ClayBrickAct) : Bool := true
def circularArt54OverdueRevocation : ClayBrickAct → Bool
  | .produce => true
  | .sell    => true
  | .use     => false

theorem circularEconomy_art54_overdue_use_no_followup_sanction :
    circularArt54Prohibited .use = true ∧
    circularArt54OverdueRevocation .use = false := by
  decide

/-- #11 《生态环境法典》第92、93条：专项规划审批审查小组及决策依据覆盖各级人民政府与省级以上部门，遗漏设区的市级部门。 -/
inductive PlanApprovalTier where
  | national
  | provincial
  | prefectureCity
  deriving DecidableEq, Repr

inductive PlanApprovalOrgan where
  | government
  | department
  deriving DecidableEq, Repr

def ecoCodeArt92Art93Covered : PlanApprovalTier → PlanApprovalOrgan → Bool
  | _,               .government => true
  | .national,       .department => true
  | .provincial,     .department => true
  | .prefectureCity, .department => false

theorem ecoCode_art92_art93_prefecture_dept_review_gap :
    ecoCodeArt92Art93Covered .prefectureCity .department = false ∧
    ecoCodeArt92Art93Covered .prefectureCity .government = true ∧
    ecoCodeArt92Art93Covered .provincial .department = true := by
  decide

/-- #13 & #16 《野生动物保护法》第40条第2款 × 第59条：第40条第2款并列防范逃逸措施与禁止放生/丢弃，
第59条罚则仅覆盖放生、丢弃，遗漏未采防逃措施致外来物种逃逸。 -/
structure ExoticWildlifeControl where
  safeContainment : Bool
  noReleaseAbandon : Bool
  deriving DecidableEq, Repr

def wildlifeArt40Para2Compliant (c : ExoticWildlifeControl) : Bool :=
  c.safeContainment && c.noReleaseAbandon

def wildlifeArt59Penalized (c : ExoticWildlifeControl) : Bool :=
  !c.noReleaseAbandon

def wildlifeArt59Patched (c : ExoticWildlifeControl) : Bool :=
  !c.safeContainment || !c.noReleaseAbandon

theorem wildlife_art40_art59_negligent_escape_gap :
    (∃ c : ExoticWildlifeControl, wildlifeArt40Para2Compliant c = false ∧ wildlifeArt59Penalized c = false) ∧
    (∀ c : ExoticWildlifeControl, wildlifeArt59Patched c = !wildlifeArt40Para2Compliant c) := by
  constructor
  · exact ⟨⟨false, true⟩, rfl, rfl⟩
  · intro ⟨a, b⟩
    cases a <;> cases b <;> rfl

/-- #14 《海岛保护法》第45条 × 《海域使用管理法》：单纯陆域削坡护岸改变海岛海岸线（未占海、未围填海）
被转致《海域使用管理法》，但该法罚则仅覆盖非法用海与围填海，转致悬空。 -/
inductive CoastlineAlterationKind where
  | pureCoastlineAlterNoSeaUse
  | reclaimCoastline
  | bridgeIslandsByReclamation
  deriving DecidableEq, Repr

def seaAreaUseLawCovers : CoastlineAlterationKind → Bool
  | .pureCoastlineAlterNoSeaUse => false
  | .reclaimCoastline           => true
  | .bridgeIslandsByReclamation => true

theorem islandProtection_art45_pure_coastline_redirect_empty :
    seaAreaUseLawCovers .pureCoastlineAlterNoSeaUse = false ∧
    seaAreaUseLawCovers .reclaimCoastline = true := by
  decide

/-- #15 《生态环境法典》第1174条：第1款两项未限主体，第2款却仅配单位全两项与个人第2项罚款幅度，漏列个人第1项。 -/
inductive WasteOffenderKind where
  | unit
  | individual
  deriving DecidableEq, Repr

inductive Art1174Item where
  | item1_closeFacility
  | item2_other
  deriving DecidableEq, Repr

def ecoCodeArt1174FineRangeYuan : WasteOffenderKind → Art1174Item → Option (Nat × Nat)
  | .unit,       .item1_closeFacility => some (100_000, 1_000_000)
  | .unit,       .item2_other         => some (100_000, 1_000_000)
  | .individual, .item2_other         => some (100, 500)
  | .individual, .item1_closeFacility => none

theorem ecoCode_art1174_individual_item1_missing_bracket :
    ecoCodeArt1174FineRangeYuan .individual .item1_closeFacility = none ∧
    (ecoCodeArt1174FineRangeYuan .unit .item1_closeFacility).isSome = true ∧
    (ecoCodeArt1174FineRangeYuan .individual .item2_other).isSome = true := by
  decide

/-- #17 《野生动物保护法》第38条 × 第57条：国际科研合作四项义务中，第57条仅罚向境外提供特有遗传资源。 -/
inductive WildlifeArt38Breach where
  | unapprovedInternationalResearch
  | noDomesticSubstantiveParticipation
  | noBenefitSharingPlan
  | unauthorizedUniqueGeneticTransfer
  deriving DecidableEq, Repr

def wildlifeArt57Penalized : WildlifeArt38Breach → Bool
  | .unauthorizedUniqueGeneticTransfer => true
  | _                                  => false

theorem wildlife_art38_art57_omits_three_cooperation_breaches :
    wildlifeArt57Penalized .unapprovedInternationalResearch = false ∧
    wildlifeArt57Penalized .noDomesticSubstantiveParticipation = false ∧
    wildlifeArt57Penalized .noBenefitSharingPlan = false ∧
    wildlifeArt57Penalized .unauthorizedUniqueGeneticTransfer = true := by
  decide

/-- #18 《煤炭法》第52条 × 第62条：危及煤矿安全作业须同时具备煤矿同意、管理部门批准与安全措施，
第62条仅罚未批准或未采措施，遗漏未经煤矿同意。 -/
structure CoalZoneWork where
  coalMineConsent   : Bool
  authorityApproved : Bool
  safetyMeasures    : Bool
  deriving DecidableEq, Repr

def coalArt52Compliant (w : CoalZoneWork) : Bool :=
  w.coalMineConsent && w.authorityApproved && w.safetyMeasures

def coalArt62Penalized (w : CoalZoneWork) : Bool :=
  !w.authorityApproved || !w.safetyMeasures

theorem coalLaw_art52_art62_omits_missing_mine_consent :
    ∃ w : CoalZoneWork, coalArt52Compliant w = false ∧ coalArt62Penalized w = false :=
  ⟨⟨false, true, true⟩, rfl, rfl⟩

/-- #21 《生物安全法》第61条第2款 × 第3款：第2款禁止 6 类生物武器行为，第3款协助禁令仅列前 3 类，遗漏协助储存、持有、使用。 -/
inductive BioWeaponAct where
  | develop
  | manufacture
  | acquire
  | store
  | possess
  | use
  deriving DecidableEq, Repr

def biosecurityArt61Para2Banned (_ : BioWeaponAct) : Bool := true
def biosecurityArt61Para3AssistBanned : BioWeaponAct → Bool
  | .develop | .manufacture | .acquire => true
  | .store   | .possess     | .use     => false

theorem biosecurity_art61_para3_omits_assist_store_possess_use :
    biosecurityArt61Para3AssistBanned .store = false ∧
    biosecurityArt61Para3AssistBanned .possess = false ∧
    biosecurityArt61Para3AssistBanned .use = false := by
  decide

/-- #25 《土地管理法》第74、77条：建筑物处置二分法仅覆盖“农用地转建设用地违反规划”（拆除）与“符合规划”（没收），
遗漏“既有建设用地违反规划”（`(false, false)`）。 -/
inductive BuildingDisposal where
  | demolish
  | confiscate
  deriving DecidableEq, Repr

def landArt77BuildingDisposal (convertedFromFarmland conformsToPlan : Bool) : Option BuildingDisposal :=
  if conformsToPlan then
    some .confiscate
  else if convertedFromFarmland then
    some .demolish
  else
    none

theorem landAdmin_art74_art77_existing_construction_land_nonconforming_gap :
    landArt77BuildingDisposal false false = none ∧
    landArt77BuildingDisposal true false = some .demolish ∧
    landArt77BuildingDisposal false true = some .confiscate := by
  decide

/-- #27 《生态环境法典》第49条：淘汰目录列举 5 类对象，但第4款转让禁令仅列设备、材料、产品，遗漏技术与工艺转让/许可。 -/
inductive ObsoleteCatalogItem where
  | equipment
  | material
  | product
  | technology
  | process
  deriving DecidableEq, Repr

def ecoCodeArt49Para4TransferBanned : ObsoleteCatalogItem → Bool
  | .equipment | .material | .product => true
  | .technology | .process            => false

theorem ecoCode_art49_omits_tech_process_transfer_ban :
    ecoCodeArt49Para4TransferBanned .technology = false ∧
    ecoCodeArt49Para4TransferBanned .process = false ∧
    ecoCodeArt49Para4TransferBanned .equipment = true := by
  decide

/-- #29 《黑土地保护法》第21条 × 第33条：第21条要求剥离、达标并制定方案报备案，第33条仅罚未剥离或未达标。 -/
structure BlackSoilStripping where
  strippedTopsoil : Bool
  metStandard     : Bool
  filedReusePlan  : Bool
  deriving DecidableEq, Repr

def blackSoilArt21Compliant (s : BlackSoilStripping) : Bool :=
  s.strippedTopsoil && s.metStandard && s.filedReusePlan

def blackSoilArt33Penalized (s : BlackSoilStripping) : Bool :=
  !s.strippedTopsoil || !s.metStandard

theorem blackSoil_art21_art33_unfiled_plan_unpenalized :
    ∃ s : BlackSoilStripping, blackSoilArt21Compliant s = false ∧ blackSoilArt33Penalized s = false :=
  ⟨⟨true, true, false⟩, rfl, rfl⟩

/-- #33 《生态环境法典》第840条 × 第842条：第842条出口规制同时涵盖“野生植物及其制品”，
第840条国内交易禁令仅列本体而未列制品。 -/
inductive WildPlantForm where
  | plantBody
  | plantProduct
  deriving DecidableEq, Repr

inductive TradeMarket where
  | domestic
  | exportMarket
  deriving DecidableEq, Repr

def ecoCodeProtectedPlantRegulated : WildPlantForm → TradeMarket → Bool
  | .plantBody,    .domestic     => true
  | .plantProduct, .domestic     => false
  | _,             .exportMarket => true

theorem ecoCode_art840_art842_domestic_plant_product_gap :
    ecoCodeProtectedPlantRegulated .plantProduct .domestic = false ∧
    ecoCodeProtectedPlantRegulated .plantProduct .exportMarket = true ∧
    ecoCodeProtectedPlantRegulated .plantBody .domestic = true := by
  decide

/-- #37 《深海海底区域资源勘探开发法》第11条 × 第26条：第11条在事故“可能发生”时即触发应急预警义务，
第26条罚则却以“造成损害”为前提，无损害违规逃脱本法罚款。 -/
structure DeepSeaIncident where
  accidentLikely : Bool
  breachedDuty   : Bool
  damageCaused   : Bool
  deriving DecidableEq, Repr

def deepSeaArt11Violated (i : DeepSeaIncident) : Bool := i.accidentLikely && i.breachedDuty
def deepSeaArt26Penalized (i : DeepSeaIncident) : Bool := i.breachedDuty && i.damageCaused

theorem deepSea_art11_art26_no_damage_breach_unpenalized :
    ∃ i : DeepSeaIncident, deepSeaArt11Violated i = true ∧ deepSeaArt26Penalized i = false :=
  ⟨⟨true, true, false⟩, rfl, rfl⟩

/-- #42 《森林法》第22条：第1款单位间争议覆盖林木与林地之所有权与使用权全部 4 项，
第2款涉及个人争议却遗漏“林木使用权”。 -/
inductive ForestDisputeParties where
  | unitVsUnit
  | involvesIndividual
  deriving DecidableEq, Repr

inductive ForestObject where
  | trees
  | forestLand
  deriving DecidableEq, Repr

inductive ForestRightKind where
  | ownership
  | useRight
  deriving DecidableEq, Repr

def forestArt22AdminJurisdiction : ForestDisputeParties → ForestObject → ForestRightKind → Bool
  | .unitVsUnit,         _,           _          => true
  | .involvesIndividual, .trees,      .ownership => true
  | .involvesIndividual, .forestLand, .useRight  => true
  | .involvesIndividual, .trees,      .useRight  => false
  | .involvesIndividual, .forestLand, .ownership => false

theorem forest_art22_individual_tree_use_right_gap :
    forestArt22AdminJurisdiction .unitVsUnit .trees .useRight = true ∧
    forestArt22AdminJurisdiction .involvesIndividual .trees .useRight = false := by
  decide

end CnLaw.Findings.NationalAudit.Ecological
