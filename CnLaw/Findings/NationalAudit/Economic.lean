/-!
# 全国 300 部现行法律语义体检与 Z3 发现：经济法部门纯 Lean 4.36.0 形式化证明

本模块对 `reports/national_300_semantic_audit/05_economic.md`（共 72 项，含 42 项高优先级）
及 `results/national_300_z3/z3_findings.json` 经济法部门尚未证成的 Z3 发现（`ec46f3daec35`
《公路法》第 74 条）中全部可数学/逻辑形式化的新发现（覆盖 38 项高优先级 + 19 项常规留存，
另 4 项高优先级与 1 项常规留存已交叉链接至 `NationalSweepDiscoveries.lean`、
`NationalZ3Discoveries.lean` 与 `ExportControlFineJump.lean`）给出纯 Lean 4.36.0 形式化模型、
反例见证、全称倒挂/无解/缺口刻画及修法补丁验证。

全部证明零 Mathlib、零 `sorry`、零 `admit`、零 `native_decide`、零 `set_option maxRecDepth`、
零自定义 `axiom`，仅依赖标准逻辑公理 `{propext, Classical.choice, Quot.sound}`。
-/

namespace CnLaw.Findings.NationalAudit.Economic

/-! ## 1. 失效旧法与废止制度援引（高优先级 #01 #02 #06 #07 #08 #09 #17 #19 #24 #27） -/

/-- 跨法援引或税制/劳务制度存废状态（截至 2026 年现行法体系）。 -/
inductive ExternalNormStatus where
  | active
  | repealedByCivilCode2021   -- 《民法典》第1260条自2021-01-01废止《合同法》《民法总则》《侵权责任法》
  | abolishedTax2006          -- 全国人大常委会自2006-01-01废止《农业税条例》并取消农业税、牧业税
  | abolishedRuralLabor       -- 农村税费改革取消农村义务工制度
  deriving DecidableEq, Repr

/-- 外部被援引规范的标识。 -/
inductive ReferencedExternalNorm where
  | contractLawArt73_74       -- 原《合同法》第73、74条（代位权、撤销权）
  | contractLawFormatClauses  -- 原《合同法》格式条款规则
  | contractLawGeneral        -- 原《合同法》一般规定
  | generalProvisionsCivil    -- 原《民法总则》
  | tortLiabilityLaw          -- 原《侵权责任法》
  | agriculturalTax           -- 农业税
  | livestockTax              -- 牧业税
  | ruralObligatoryLabor      -- 农村义务工
  | civilCodeArt535_539       -- 现行《民法典》第535、538、539条
  | civilCodeArt496_498       -- 现行《民法典》第496–498条
  | civilCodeContractBook     -- 现行《民法典》合同编
  | civilCodeGeneralPart      -- 现行《民法典》总则编
  | civilCodeTortBook         -- 现行《民法典》侵权责任编
  deriving DecidableEq, Repr

def externalNormStatus : ReferencedExternalNorm → ExternalNormStatus
  | .contractLawArt73_74      => .repealedByCivilCode2021
  | .contractLawFormatClauses => .repealedByCivilCode2021
  | .contractLawGeneral       => .repealedByCivilCode2021
  | .generalProvisionsCivil   => .repealedByCivilCode2021
  | .tortLiabilityLaw         => .repealedByCivilCode2021
  | .agriculturalTax          => .abolishedTax2006
  | .livestockTax             => .abolishedTax2006
  | .ruralObligatoryLabor     => .abolishedRuralLabor
  | .civilCodeArt535_539      => .active
  | .civilCodeArt496_498      => .active
  | .civilCodeContractBook    => .active
  | .civilCodeGeneralPart     => .active
  | .civilCodeTortBook        => .active

/-- 经济法 8 处高优先级条文现行文本所援引的失效外部规范清单（#01 #02 #06 #07 #08 #09 #17 #19）。 -/
def economicStaleNormRefs : List ReferencedExternalNorm :=
  [ .contractLawArt73_74,       -- 《税收征收管理法》第50条 (#01)
    .contractLawFormatClauses,  -- 《邮政法》第22条 (#02)
    .agriculturalTax,           -- 《税收征收管理法》第28条第2款 (#06)
    .ruralObligatoryLabor,      -- 《公路法》第38条 (#07)
    .generalProvisionsCivil,    -- 《电子商务法》第47条 (#08)
    .contractLawGeneral,        -- 《电子商务法》第47条 / 《政府采购法》第43条 (#08/#19)
    .livestockTax,              -- 《税收征收管理法》第82条第4款、第90条 (#09)
    .tortLiabilityLaw           -- 《石油天然气管道保护法》第40条第3款 (#17)
  ]

/-- 更新转致至《民法典》后的对应现行有效规范清单。 -/
def economicPatchedCivilRefs : List ReferencedExternalNorm :=
  [ .civilCodeArt535_539,
    .civilCodeArt496_498,
    .civilCodeGeneralPart,
    .civilCodeContractBook,
    .civilCodeTortBook
  ]

/-- 8 处高优先级条文所直接援引的外部法律或税种/劳务制度，在现行法中全部已废止或取消，无一有效。 -/
theorem economic_stale_external_refs_all_inactive :
    economicStaleNormRefs.all (fun n => externalNormStatus n != .active) = true := by
  decide

/-- 《税收征收管理法》第50条、《邮政法》第22条、《电子商务法》第47条、《政府采购法》第43条与
《石油天然气管道保护法》第40条第3款所引旧民商法均于 2021 年随《民法典》第1260条废止。 -/
theorem economic_civil_code_repealed_refs :
    externalNormStatus .contractLawArt73_74 = .repealedByCivilCode2021 ∧
    externalNormStatus .contractLawFormatClauses = .repealedByCivilCode2021 ∧
    externalNormStatus .generalProvisionsCivil = .repealedByCivilCode2021 ∧
    externalNormStatus .contractLawGeneral = .repealedByCivilCode2021 ∧
    externalNormStatus .tortLiabilityLaw = .repealedByCivilCode2021 := by
  decide

/-- 《税收征收管理法》第28、82、90条所引农业税/牧业税已于 2006 年废止，《公路法》第38条所引农村义务工已取消。 -/
theorem economic_abolished_tax_and_labor_refs :
    externalNormStatus .agriculturalTax = .abolishedTax2006 ∧
    externalNormStatus .livestockTax = .abolishedTax2006 ∧
    externalNormStatus .ruralObligatoryLabor = .abolishedRuralLabor := by
  decide

/-- 将五部法律同步更新转致至《民法典》对应编章条款后，全部引用 100% 指向现行有效规范。 -/
theorem economic_patched_civil_refs_all_active :
    economicPatchedCivilRefs.all (fun n => externalNormStatus n == .active) = true := by
  decide

/-- #24 《旅游法》第99条错引第55条报告义务（第55条为安全警示与防危措施，突发事件报告义务实位于第81条）。 -/
inductive TourismArticleTopic where
  | leaderEscortDuty       -- 第36条：出境团队领队/导游陪同义务
  | safetyWarningDuty      -- 第55条：安全说明、警示与防危措施
  | emergencyReportDuty    -- 第81条：突发事件处置与报告义务
  | other
  deriving DecidableEq, Repr

def tourismArticleTopic : Nat → TourismArticleTopic
  | 36 => .leaderEscortDuty
  | 55 => .safetyWarningDuty
  | 81 => .emergencyReportDuty
  | _  => .other

def tourismArt99CitedArticle : Nat := 55
def tourismArt99PatchedArticle : Nat := 81

theorem tourism_art99_cites_non_report_article :
    tourismArticleTopic tourismArt99CitedArticle = .safetyWarningDuty ∧
    tourismArticleTopic tourismArt99CitedArticle ≠ .emergencyReportDuty ∧
    tourismArticleTopic tourismArt99PatchedArticle = .emergencyReportDuty := by
  decide

/-- #27 《铁路法》第60条单位危险物品肇事罚金条款 × 《刑法》第136条主体不兼容。 -/
inductive CriminalSubjectKind where
  | naturalPerson
  | unitEntity
  deriving DecidableEq, Repr

/-- 《刑法》第136条危险物品肇事罪仅规定自然人犯罪主体，未设单位犯罪（依《刑法》第30条须分则明文规定）。 -/
def criminalArt136Eligible : CriminalSubjectKind → Bool
  | .naturalPerson => true
  | .unitEntity    => false

/-- 《铁路法》第60条第3款试图对“企业事业单位、国家机关、社会团体”等单位主体科处“本款罪”罚金。 -/
def railwayArt60UnitFineTarget : CriminalSubjectKind := .unitEntity

theorem railway_art60_unit_fine_unbacked_by_criminal_art136 :
    criminalArt136Eligible railwayArt60UnitFineTarget = false ∧
    criminalArt136Eligible .naturalPerson = true := by
  decide

/-! ## 2. 公路法第74条：零违法所得 2 万元 vs 1 元违法所得 3 元倒挂（高优先级 #04，兼覆 Z3 `ec46f3daec35`） -/

/-- 《公路法》第74条法定罚款上限（单位：分）：
- 没有违法所得（`gainFen = 0`）：上限 2 万元（`2,000,000` 分）；
- 有违法所得（`gainFen > 0`）：上限为违法所得 3 倍（`3 * gainFen`）。 -/
def highwayArt74MaxFineFen (gainFen : Nat) : Nat :=
  if gainFen = 0 then 2_000_000 else 3 * gainFen

theorem highway_art74_one_yuan_inversion_witness :
    highwayArt74MaxFineFen 0 = 2_000_000 ∧
    highwayArt74MaxFineFen 100 = 300 ∧
    highwayArt74MaxFineFen 100 < highwayArt74MaxFineFen 0 := by
  decide

/-- 全称精确倒挂区间：对任意满足 `0 < g` 且 `3 * g < 2,000,000`（即 `(0 元, 20000/3 元)`）的违法所得，
罚款上限严格低于无违法所得时的 2 万元上限。 -/
theorem highway_art74_inversion_band (g : Nat) (hPos : 0 < g) (hLt : 3 * g < 2_000_000) :
    highwayArt74MaxFineFen g < highwayArt74MaxFineFen 0 := by
  unfold highwayArt74MaxFineFen
  have hne : g ≠ 0 := by omega
  simp [hne]
  omega

/-- 修法补丁：取 `max 2000000 (3 * g)`（即不足 2/3 万元时均以 2 万元封顶），全称单调不降。 -/
def highwayArt74PatchedMaxFineFen (gainFen : Nat) : Nat :=
  max 2_000_000 (3 * gainFen)

theorem highway_art74_patched_monotone (g1 g2 : Nat) (h : g1 ≤ g2) :
    highwayArt74PatchedMaxFineFen g1 ≤ highwayArt74PatchedMaxFineFen g2 := by
  unfold highwayArt74PatchedMaxFineFen
  omega

/-! ## 3. 预算法第77、82条：撤销乡镇决算错配不存在的“乡镇人大常委会”（高优先级 #10） -/

inductive CongressLevel where
  | npc
  | provincial
  | prefecture
  | county
  | township
  deriving DecidableEq, Repr

/-- 依据《宪法》与《地方组织法》，仅县级以上人民代表大会设立常务委员会，乡、民族乡、镇不设常委会。 -/
def hasStandingCommittee : CongressLevel → Bool
  | .township => false
  | _         => true

/-- 《预算法》第77条法定决算审批主体。 -/
inductive BudgetApprover where
  | standingCommittee (lvl : CongressLevel)
  | townshipPeoplesCongress
  deriving DecidableEq, Repr

def budgetArt77Approver : CongressLevel → BudgetApprover
  | .township => .townshipPeoplesCongress
  | lvl       => .standingCommittee lvl

/-- 《预算法》第82条字面撤销后重编启动与审批主体（仅指“该下级人大常委会”）。 -/
def budgetArt82LiteralReapprover (lvl : CongressLevel) : Option BudgetApprover :=
  if hasStandingCommittee lvl then some (.standingCommittee lvl) else none

theorem budget_art82_township_reapproval_empty :
    budgetArt82LiteralReapprover .township = none ∧
    budgetArt77Approver .township = .townshipPeoplesCongress := by
  decide

/-- 修法补丁：撤销后重编决算草案交回与第77条一致的本级法定审批主体，全五级恒非空。 -/
def budgetArt82PatchedReapprover (lvl : CongressLevel) : BudgetApprover :=
  budgetArt77Approver lvl

theorem budget_art82_patched_matches_art77 (lvl : CongressLevel) :
    budgetArt82PatchedReapprover lvl = budgetArt77Approver lvl := by
  rfl

/-! ## 4. 价格法第43条、广告法第61条、产品质量法第61条、反垄断法第57条、进出口商品检验法第34条、种子法第82条：零基数比例罚坍缩（高优先级 #11 #18 #30 #32 #38 #40 #41，常规 #52） -/

/-- 纯比例罚款合法区间（精确整数乘法刻画 `numLo / den * base ≤ fine ≤ numHi / den * base`）。 -/
def proportionalFineValid (den numLo numHi base fine : Nat) : Prop :=
  numLo * base ≤ den * fine ∧ den * fine ≤ numHi * base

/-- 通用零基数坍缩定理：对任意正分母与任意比例倍数，当计罚基数 `base = 0` 时，
任何正数罚款 `fine > 0` 均不可落入法定比例区间，导致“并处罚款”无法作出任何正额罚款。 -/
theorem zero_base_proportional_fine_collapses (den numLo numHi fine : Nat)
    (hDen : 0 < den) (hPos : 0 < fine) :
    ¬ proportionalFineValid den numLo numHi 0 fine := by
  intro h
  unfold proportionalFineValid at h
  have h1 : den * fine ≤ 0 := by simpa using h.2
  have h2 : 0 < den * fine := Nat.mul_pos hDen hPos
  omega

/-- #11 《价格法》第43条：相关营业所得/转移财物价值 1–3 倍罚款，零基数时必为零。 -/
theorem price_art43_zero_income_no_positive_fine (fine : Nat) (hPos : 0 < fine) :
    ¬ proportionalFineValid 1 1 3 0 fine :=
  zero_base_proportional_fine_collapses 1 1 3 fine (by omega) hPos

/-- #18 《广告法》第61条：代言人违法所得 1–2 倍罚款，免费代言零所得时必为零。 -/
theorem advertising_art61_zero_gain_no_positive_fine (fine : Nat) (hPos : 0 < fine) :
    ¬ proportionalFineValid 1 1 2 0 fine :=
  zero_base_proportional_fine_collapses 1 1 2 fine (by omega) hPos

/-- #30 《产品质量法》第61条：无偿提供保管/运输/技术违法收入 50%–300% 罚款，零收入时必为零。 -/
theorem productQuality_art61_zero_income_no_positive_fine (fine : Nat) (hPos : 0 < fine) :
    ¬ proportionalFineValid 2 1 6 0 fine :=
  zero_base_proportional_fine_collapses 2 1 6 fine (by omega) hPos

/-- #32 & #52 《反垄断法》第57条（兼验第63条 2–5 倍加重）：上一年度销售额 1%–10% 罚款，
无零销售额兜底；当 `sales = 0` 时，即便叠加第63条任意正整数加重倍数 `k`，仍无法科处正罚款。 -/
theorem antimonopoly_art57_zero_sales_even_with_art63_collapses (k fine : Nat) (hPos : 0 < fine) :
    ¬ proportionalFineValid 100 k (10 * k) 0 fine :=
  zero_base_proportional_fine_collapses 100 k (10 * k) fine (by omega) hPos

/-- #38 & #41 《进出口商品检验法》第34条：伪造印章无关联货物时货值金额为 0，“等值以下”罚款恒为 0，
即使存在非零违法所得 `illegalGain > 0` 亦不能充当货值基数。 -/
theorem commodityInspection_art34_zero_goods_value_collapses (fine : Nat) (hPos : 0 < fine) :
    ¬ proportionalFineValid 1 0 1 0 fine :=
  zero_base_proportional_fine_collapses 1 0 1 fine (by omega) hPos

/-- #40 《种子法》第82条：独立损坏母树未采种时，所采种子货值金额为 0，2–5 倍比例罚款必为零。 -/
theorem seedLaw_art82_zero_seed_value_collapses (fine : Nat) (hPos : 0 < fine) :
    ¬ proportionalFineValid 1 2 5 0 fine :=
  zero_base_proportional_fine_collapses 1 2 5 fine (by omega) hPos

/-- 通用修法补丁：为纯比例罚增设最低定额兜底区间 `[floorLo, floorHi]`（`0 < floorLo ≤ floorHi`），
全称保证即使 `base = 0` 亦恒存在合法正罚款区间。 -/
def patchedProportionalWithFloor (den numLo numHi floorLo floorHi base fine : Nat) : Prop :=
  max (den * floorLo) (numLo * base) ≤ den * fine ∧
  den * fine ≤ max (den * floorHi) (numHi * base)

theorem patched_proportional_with_floor_allows_positive_at_zero
    (den numLo numHi floorLo floorHi : Nat)
    (_hDen : 0 < den) (hPos : 0 < floorLo) (hOrd : floorLo ≤ floorHi) :
    ∃ fine : Nat, 0 < fine ∧ patchedProportionalWithFloor den numLo numHi floorLo floorHi 0 fine := by
  refine ⟨floorLo, hPos, ?_⟩
  unfold patchedProportionalWithFloor
  have h1 : den * floorLo ≤ den * floorHi := Nat.mul_le_mul_left den hOrd
  simp only [Nat.mul_zero, Nat.max_zero]
  exact ⟨Nat.le_refl _, h1⟩

/-! ## 5. 资源税法第3、4条（跨从价/从量“从高适用税率”不可比）与第6、16条（稠油粘度量纲误写）（高优先级 #14 #26 #37） -/

/-- #14 《资源税法》第3条、第4条：
从价税额（按百倍精确计，避免除法截断）为 `adValoremPct * unitPrice * qty`，
从量税额（同按百倍计）为 `100 * specificRate * qty`。
对任意正的从价税率 `rPct > 0` 与任意正的从量定额税率 `rUnit > 0`，
必存在低单价 `pLow` 使从价税额严格小于从量税额，也存在高单价 `pHigh` 使从价税额严格大于从量税额；
因而在不知道产品单价结构前，数学上不存在独立于单价的“哪个税率更高”全序关系。 -/
def resourceAdValoremTax100 (rPct unitPrice qty : Nat) : Nat :=
  rPct * unitPrice * qty

def resourceSpecificTax100 (rUnit qty : Nat) : Nat :=
  100 * rUnit * qty

theorem resourceTax_art4_advalorem_vs_specific_incomparable (rPct rUnit qty : Nat)
    (hPct : 0 < rPct) (hUnit : 0 < rUnit) (hQty : 0 < qty) :
    (∃ pLow : Nat, resourceAdValoremTax100 rPct pLow qty < resourceSpecificTax100 rUnit qty) ∧
    (∃ pHigh : Nat, resourceSpecificTax100 rUnit qty < resourceAdValoremTax100 rPct pHigh qty) := by
  constructor
  · refine ⟨0, ?_⟩
    unfold resourceAdValoremTax100 resourceSpecificTax100
    simp only [Nat.mul_zero, Nat.zero_mul]
    exact Nat.mul_pos (Nat.mul_pos (by omega) hUnit) hQty
  · refine ⟨100 * rUnit + 1, ?_⟩
    unfold resourceAdValoremTax100 resourceSpecificTax100
    have hstep : 100 * rUnit < rPct * (100 * rUnit + 1) := by
      have h1 : 1 * (100 * rUnit + 1) ≤ rPct * (100 * rUnit + 1) :=
        Nat.mul_le_mul_right (100 * rUnit + 1) hPct
      omega
    exact Nat.mul_lt_mul_of_pos_right hstep hQty

/-- #26 & #37 《资源税法》第6条、第16条第（五）项：SI 国际单位制基本量纲指数三元组 `(M, L, T)`。
- 压强 `Pa = kg·m⁻¹·s⁻²` 对应 `(1, -1, -2)`；
- 动力粘度正确单位 `Pa·s`（即 `mPa·s`，毫帕·秒）对应 `(1, -1, -1)`；
- 第16条字面误写“每秒五十毫帕”（`mPa/s`）为压强变化率量纲 `(1, -1, -3)`。 -/
structure SIDim where
  mass   : Int
  length : Int
  time   : Int
  deriving DecidableEq, Repr

def siMul (a b : SIDim) : SIDim :=
  ⟨a.mass + b.mass, a.length + b.length, a.time + b.time⟩

def siDiv (a b : SIDim) : SIDim :=
  ⟨a.mass - b.mass, a.length - b.length, a.time - b.time⟩

def dimPressure : SIDim := ⟨1, -1, -2⟩
def dimTime     : SIDim := ⟨0, 0, 1⟩

def dimDynamicViscosity : SIDim := siMul dimPressure dimTime      -- Pa·s = (1, -1, -1)
def dimStatuteLiteral   : SIDim := siDiv dimPressure dimTime      -- Pa/s = (1, -1, -3)

/-- 严格量纲不匹配定理：条文“每秒五十毫帕”的时间指数为 `-3`，与原油动力粘度时间指数 `-1` 不等，
致使低密度（`< 0.92 g/cm³`）高粘度（`≥ 50 mPa·s`）原油字面上无法通过粘度分支命中第6条 40% 减征。 -/
theorem resourceTax_art16_viscosity_dimension_mismatch :
    dimDynamicViscosity = ⟨1, -1, -1⟩ ∧
    dimStatuteLiteral = ⟨1, -1, -3⟩ ∧
    dimDynamicViscosity ≠ dimStatuteLiteral := by
  decide

/-! ## 6. 反洗钱法第55条：1,000 万元临界点下限跳升 150 万元与区间重叠倒挂（高优先级 #16） -/

/-- 《反洗钱法》第55条法定罚款区间（输入涉及金额单位：元；输出罚款单位：分，精准无除法）：
- 不足 1,000 万元（`< 10,000,000` 元）：`[50 万元, 1,000 万元]` = `(50_000_000, 1_000_000_000)` 分；
- 1,000 万元以上（`≥ 10,000,000` 元）：涉及金额的 `20%` 至 `200%` = `(20 * amtYuan, 200 * amtYuan)` 分。 -/
def amlArt55FineRangeFen (amtYuan : Nat) : Nat × Nat :=
  if amtYuan < 10_000_000 then
    (50_000_000, 1_000_000_000)
  else
    (20 * amtYuan, 200 * amtYuan)

/-- 精确断崖与倒挂见证：9,999,999 元罚款区间 `[50 万, 1,000 万]`，多 1 元至 10,000,000 元时
最低罚款跃升至 200 万元（跳升 150 万元），且重案最低罚（200 万）远低于轻案最高罚（1,000 万）。 -/
theorem aml_art55_cliff_and_overlap_witness :
    (amlArt55FineRangeFen 9_999_999).1 = 50_000_000 ∧
    (amlArt55FineRangeFen 10_000_000).1 = 200_000_000 ∧
    (amlArt55FineRangeFen 9_999_999).1 + 150_000_000 = (amlArt55FineRangeFen 10_000_000).1 ∧
    (amlArt55FineRangeFen 10_000_000).1 < (amlArt55FineRangeFen 9_999_999).2 := by
  decide

/-- 全称重叠区间刻画：对任意 `[1,000 万元, 5,000 万元)` 内的涉案金额，高档法定下限均严格低于低档法定上限。 -/
theorem aml_art55_overlap_band (amtYuan : Nat)
    (hLo : 10_000_000 ≤ amtYuan) (hHi : amtYuan < 50_000_000) :
    (amlArt55FineRangeFen amtYuan).1 < (amlArt55FineRangeFen 9_999_999).2 := by
  unfold amlArt55FineRangeFen
  have hnot : ¬ amtYuan < 10_000_000 := by omega
  simp [hnot]
  omega

/-- 修法补丁：将下限切换分界对齐至 250 万元（`250 万 × 20% = 50 万`），全称证明下限单调且单步增幅 `≤ 20` 分/元。 -/
def amlArt55PatchedMinFen (amtYuan : Nat) : Nat :=
  if amtYuan < 2_500_000 then 50_000_000 else 20 * amtYuan

theorem aml_art55_patched_smooth_and_monotone (a : Nat) :
    amlArt55PatchedMinFen a ≤ amlArt55PatchedMinFen (a + 1) ∧
    amlArt55PatchedMinFen (a + 1) ≤ amlArt55PatchedMinFen a + 20 := by
  unfold amlArt55PatchedMinFen
  split <;> split <;> omega

/-! ## 7. 出口管制法第34条、第36条：临界点下限跳升 200 万元 / 20 万元断崖（高优先级 #21 #22） -/

/-- #21 《出口管制法》第34条法定最低罚款（单位：分）：
不足 50 万元（`< 50,000,000` 分）最低 50 万元；50 万元以上最低 5 倍。 -/
def exportControlArt34MinFineFen (turnoverFen : Nat) : Nat :=
  if turnoverFen < 50_000_000 then 50_000_000 else 5 * turnoverFen

theorem exportControl_art34_cliff_witness :
    exportControlArt34MinFineFen 49_999_900 = 50_000_000 ∧
    exportControlArt34MinFineFen 50_000_000 = 250_000_000 ∧
    exportControlArt34MinFineFen 49_999_900 + 200_000_000 = exportControlArt34MinFineFen 50_000_000 := by
  decide

def exportControlArt34PatchedMinFen (turnoverFen : Nat) : Nat :=
  max 50_000_000 (5 * turnoverFen)

theorem exportControl_art34_patched_step_bound (t : Nat) :
    exportControlArt34PatchedMinFen t ≤ exportControlArt34PatchedMinFen (t + 1) ∧
    exportControlArt34PatchedMinFen (t + 1) ≤ exportControlArt34PatchedMinFen t + 5 := by
  unfold exportControlArt34PatchedMinFen
  omega

/-- #22 《出口管制法》第36条法定最低罚款（单位：分）：
不足 10 万元（`< 10,000,000` 分）最低 10 万元；10 万元以上最低 3 倍。 -/
def exportControlArt36MinFineFen (turnoverFen : Nat) : Nat :=
  if turnoverFen < 10_000_000 then 10_000_000 else 3 * turnoverFen

theorem exportControl_art36_cliff_witness :
    exportControlArt36MinFineFen 9_999_900 = 10_000_000 ∧
    exportControlArt36MinFineFen 10_000_000 = 30_000_000 ∧
    exportControlArt36MinFineFen 9_999_900 + 20_000_000 = exportControlArt36MinFineFen 10_000_000 := by
  decide

def exportControlArt36PatchedMinFen (turnoverFen : Nat) : Nat :=
  max 10_000_000 (3 * turnoverFen)

theorem exportControl_art36_patched_step_bound (t : Nat) :
    exportControlArt36PatchedMinFen t ≤ exportControlArt36PatchedMinFen (t + 1) ∧
    exportControlArt36PatchedMinFen (t + 1) ≤ exportControlArt36PatchedMinFen t + 3 := by
  unfold exportControlArt36PatchedMinFen
  omega

/-! ## 8. 船舶吨税法第4、9条：30 日执照叠加 50 元免税门槛致永久免税（高优先级 #25） -/

/-- 《船舶吨税法》税目税率表（普通税率、不超过 2,000 净吨，单位：分/净吨）：
30 日期执照 2.1 元/净吨（`210` 分），1 年期执照 12.6 元/净吨（`1,260` 分）；第9条第（一）项免税线 `≤ 50` 元（`5,000` 分）。 -/
def tonnageTax30DayPayableFen (netTons : Nat) : Nat :=
  let raw := 210 * netTons
  if raw ≤ 5_000 then 0 else raw

def tonnageTax1YearPayableFen (netTons : Nat) : Nat :=
  let raw := 1_260 * netTons
  if raw ≤ 5_000 then 0 else raw

/-- 23 净吨船舶选 1 年期执照应缴 289.80 元，选 30 日期执照每期仅 48.30 元落入 50 元免税线，
连续续领任意 `k` 期（例如全年 12 期）累计实缴税额恒为 0 元。 -/
theorem tonnageTax_art4_art9_23ton_infinite_exemption (k : Nat) :
    tonnageTax1YearPayableFen 23 = 28_980 ∧
    tonnageTax30DayPayableFen 23 = 0 ∧
    k * tonnageTax30DayPayableFen 23 = 0 := by
  simp [tonnageTax1YearPayableFen, tonnageTax30DayPayableFen]

/-- 全称漏洞区间刻画：对全部 `4 ≤ netTons ≤ 23` 净吨的船舶，1 年期均须缴税，但 30 日期反复续领恒零缴税。 -/
theorem tonnageTax_art4_art9_exemption_arbitrage_band (netTons k : Nat)
    (hLo : 4 ≤ netTons) (hHi : netTons ≤ 23) :
    0 < tonnageTax1YearPayableFen netTons ∧
    k * tonnageTax30DayPayableFen netTons = 0 := by
  unfold tonnageTax1YearPayableFen tonnageTax30DayPayableFen
  have h1 : ¬ (1_260 * netTons ≤ 5_000) := by omega
  have h2 : 210 * netTons ≤ 5_000 := by omega
  simp [h1, h2]
  omega

/-! ## 9. 数据安全法第45、48条：个人罚款加重档下限倒挂与第45条第2款个人罚缺位（高优先级 #35，常规 #56） -/

/-- 《数据安全法》第45条第1款、第48条第2款单位与个人罚款上下限（单位：万元）。 -/
def dslArt45UnitGeneralWan   : Nat × Nat := (5, 50)
def dslArt45UnitAggravWan    : Nat × Nat := (50, 200)
def dslArt45PersonGeneralWan : Nat × Nat := (1, 10)
def dslArt45PersonAggravWan  : Nat × Nat := (5, 20)

def dslArt48UnitGeneralWan   : Nat × Nat := (10, 100)
def dslArt48UnitAggravWan    : Nat × Nat := (100, 500)
def dslArt48PersonGeneralWan : Nat × Nat := (1, 10)
def dslArt48PersonAggravWan  : Nat × Nat := (5, 50)

/-- 单位档位均首尾精确衔接（50=50、100=100），但两条的个人加重档下限（5 万）均严格低于一般档上限（10 万）。 -/
theorem dataSecurity_art45_art48_person_tier_inversion :
    dslArt45UnitGeneralWan.2 = dslArt45UnitAggravWan.1 ∧
    dslArt48UnitGeneralWan.2 = dslArt48UnitAggravWan.1 ∧
    dslArt45PersonAggravWan.1 < dslArt45PersonGeneralWan.2 ∧
    dslArt48PersonAggravWan.1 < dslArt48PersonGeneralWan.2 := by
  decide

/-- #56 《数据安全法》第45条三档非罪个人罚款：一般档 1–10 万、加重档 5–20 万、最重危害核心数据档无个人罚款。 -/
inductive DslArt45Severity where
  | general
  | aggravated
  | coreDataNonCriminal
  deriving DecidableEq, Repr

def dslArt45PersonFineOptionWan : DslArt45Severity → Option (Nat × Nat)
  | .general             => some (1, 10)
  | .aggravated          => some (5, 20)
  | .coreDataNonCriminal => none

theorem dataSecurity_art45_para2_omits_individual_fine :
    (dslArt45PersonFineOptionWan .general).isSome = true ∧
    (dslArt45PersonFineOptionWan .aggravated).isSome = true ∧
    dslArt45PersonFineOptionWan .coreDataNonCriminal = none := by
  decide

/-! ## 10. 个人所得税法第2、3条（非居民前四项税率真空）与第12、13条（境外经营所得期限冲突）（高优先级 #39，常规 #60） -/

inductive TaxpayerResidency where
  | resident
  | nonResident
  deriving DecidableEq, Repr

inductive IncomeCategory9 where
  | wages             -- (1) 工资、薪金所得
  | laborService      -- (2) 劳务报酬所得
  | authorRemun       -- (3) 稿酬所得
  | royalty           -- (4) 特许权使用费所得
  | business          -- (5) 经营所得
  | interestDividend  -- (6) 利息、股息、红利所得
  | propertyLease     -- (7) 财产租赁所得
  | propertyTransfer  -- (8) 财产转让所得
  | incidental        -- (9) 偶然所得
  deriving DecidableEq, Repr

/-- 第2条第2款括号定义：“居民个人取得前款第一项至第四项所得（以下称综合所得）”。 -/
def isComprehensiveIncomeArt2 (r : TaxpayerResidency) (c : IncomeCategory9) : Bool :=
  match r, c with
  | .resident, .wages        => true
  | .resident, .laborService => true
  | .resident, .authorRemun  => true
  | .resident, .royalty      => true
  | _, _                     => false

inductive PitArt3RateBracket where
  | progressive3to45   -- 第3条第(一)项：综合所得 3%–45%
  | business5to35      -- 第3条第(二)项：经营所得 5%–35%
  | flat20             -- 第3条第(三)项：第(六)至(九)项 20%
  deriving DecidableEq, Repr

/-- 第3条按第2条“综合所得”法定定义直译的税率匹配函数。 -/
def pitArt3LiteralRate (r : TaxpayerResidency) (c : IncomeCategory9) : Option PitArt3RateBracket :=
  if isComprehensiveIncomeArt2 r c then
    some .progressive3to45
  else
    match c with
    | .business => some .business5to35
    | .interestDividend | .propertyLease | .propertyTransfer | .incidental => some .flat20
    | .wages | .laborService | .authorRemun | .royalty => none

/-- 严格证明非居民个人前四项所得在第3条税率表中全部落空（居民个人 9 项全覆盖）。 -/
theorem pit_art2_art3_nonresident_four_categories_rate_vacuum :
    pitArt3LiteralRate .nonResident .wages = none ∧
    pitArt3LiteralRate .nonResident .laborService = none ∧
    pitArt3LiteralRate .nonResident .authorRemun = none ∧
    pitArt3LiteralRate .nonResident .royalty = none ∧
    (pitArt3LiteralRate .resident .wages).isSome = true ∧
    (pitArt3LiteralRate .resident .business).isSome = true := by
  decide

/-- #60 《个人所得税法》第12条 × 第13条（平年年内日序：3月1日 = 第60日，3月31日 = 第90日，6月30日 = 第181日）：
居民个人取得境外经营所得在 4 月 1 日至 6 月 30 日（第 91–181 日，共 91 日冲突窗口）申报时，
符合第13条却违反第12条。 -/
def pitArt12BusinessTimely (dayOfYear : Nat) : Bool := decide (1 ≤ dayOfYear ∧ dayOfYear ≤ 90)
def pitArt13ForeignTimely (dayOfYear : Nat) : Bool := decide (60 ≤ dayOfYear ∧ dayOfYear ≤ 181)

theorem pit_art12_art13_foreign_business_91day_clash (d : Nat) (hLo : 91 ≤ d) (hHi : d ≤ 181) :
    pitArt13ForeignTimely d = true ∧ pitArt12BusinessTimely d = false := by
  unfold pitArt13ForeignTimely pitArt12BusinessTimely
  simp only [decide_eq_true_eq, decide_eq_false_iff_not]
  omega

/-! ## 11. 关税法第14条（配额内外税率倒挂）与第47、48条（走私监管货物追征期分歧）（常规 #53 #54） -/

/-- #53 《关税法》第14条字面口径：配额内只要有暂定税率即强制适用暂定税率（未规定“从低适用”）；
配额外依第13条协定税率与暂定税率并存时从低适用。 -/
def tariffInQuotaLiteral (quotaRate : Nat) (interimRate : Option Nat) : Nat :=
  match interimRate with
  | some r => r
  | none   => quotaRate

def tariffOutQuotaWithTreaty (treatyRate : Nat) (interimRate : Option Nat) : Nat :=
  match interimRate with
  | some r => min r treatyRate
  | none   => treatyRate

/-- 算例见证：配额税率 1%、协定税率 3%、暂定税率 5% 时，配额内税负 5% 反而高于配额外 3%。 -/
theorem tariff_art14_quota_inversion_witness :
    tariffInQuotaLiteral 1 (some 5) = 5 ∧
    tariffOutQuotaWithTreaty 3 (some 5) = 3 ∧
    tariffOutQuotaWithTreaty 3 (some 5) < tariffInQuotaLiteral 1 (some 5) := by
  decide

/-- 全称倒挂刻画：只要 `quotaRate < treatyRate < interim`，配额内字面税率恒严格高于配额外税率；
修法增补配额内“从低适用”后恒满足 `inQuota ≤ outQuota`。 -/
def tariffInQuotaPatched (quotaRate : Nat) (interimRate : Option Nat) : Nat :=
  match interimRate with
  | some r => min quotaRate r
  | none   => quotaRate

theorem tariff_art14_universal_inversion_and_patch (q t i : Nat) (hqt : q < t) (hti : t < i) :
    tariffOutQuotaWithTreaty t (some i) < tariffInQuotaLiteral q (some i) ∧
    tariffInQuotaPatched q (some i) ≤ tariffOutQuotaWithTreaty t (some i) := by
  simp only [tariffOutQuotaWithTreaty, tariffInQuotaLiteral, tariffInQuotaPatched]
  omega

/-- #54 《关税法》第47条（“不受前条规定期限限制”）× 第48条（监管货物 3 年追征期）双读法分歧。 -/
def tariffSmugglingSupervisedCollectableStrict (yearsElapsed : Nat) : Bool :=
  decide (yearsElapsed ≤ 3)   -- 严格字面读法：“前条”仅指第46条，第48条3年限制仍约束监管货物

def tariffSmugglingSupervisedCollectableBroad (_yearsElapsed : Nat) : Bool :=
  true                        -- 体系扩张读法：第47条排除一切追征期限

theorem tariff_art47_art48_dual_reading_divergence (y : Nat) (h : 3 < y) :
    tariffSmugglingSupervisedCollectableStrict y = false ∧
    tariffSmugglingSupervisedCollectableBroad y = true := by
  unfold tariffSmugglingSupervisedCollectableStrict tariffSmugglingSupervisedCollectableBroad
  exact ⟨by simp only [decide_eq_false_iff_not]; omega, rfl⟩

/-! ## 12. 契税法、产品质量法、广告法、防洪法、公路法、种子法、数据安全法、管道法、畜牧法、建筑法、反不正当竞争法、计量法、耕地占用税法、民用航空法、注册会计师法：结构性主体/分支/条件缺口与重叠（高优先级 #15 #20 #23 #28 #29 #31 #33 #34 #36 #42；常规 #43 #44 #45 #46 #48 #50 #51 #58 #61 #64 #67 #70 #71 #72） -/

/-- #15 《防洪法》第52条 × 第62条：任何单位和个人均负禁止截留挪用义务，非罪责任却仅设行政处分（仅适用公职人员）。 -/
inductive FloodFundActor where
  | publicOfficial
  | privateManager
  | privateEnterprise
  deriving DecidableEq, Repr

def floodArt52Prohibited (_ : FloodFundActor) : Bool := true
def floodArt62NonCriminalApplicable : FloodFundActor → Bool
  | .publicOfficial    => true
  | .privateManager    => false
  | .privateEnterprise => false

theorem flood_art52_art62_private_actor_sanction_gap :
    floodArt52Prohibited .privateManager = true ∧
    floodArt62NonCriminalApplicable .privateManager = false ∧
    floodArt52Prohibited .privateEnterprise = true ∧
    floodArt62NonCriminalApplicable .privateEnterprise = false := by
  decide

/-- #20 《产品质量法》第50条 × 第60条：第50条四类造假行为中，第60条工具没收仅明列“以假充真”，漏列其余三类。 -/
inductive ProductFraudKind where
  | adulterate           -- 掺杂、掺假
  | fakeAsGenuine        -- 以假充真
  | inferiorAsGood       -- 以次充好
  | unqualifiedAsQual    -- 以不合格产品冒充合格产品
  deriving DecidableEq, Repr

def productArt60ToolConfiscationLiteral : ProductFraudKind → Bool
  | .fakeAsGenuine => true
  | _              => false

theorem productQuality_art50_art60_omits_three_fraud_kinds :
    productArt60ToolConfiscationLiteral .adulterate = false ∧
    productArt60ToolConfiscationLiteral .inferiorAsGood = false ∧
    productArt60ToolConfiscationLiteral .unqualifiedAsQual = false ∧
    productArt60ToolConfiscationLiteral .fakeAsGenuine = true := by
  decide

/-- #23 《广告法》第53条：并列受理“投诉、举报”，7 个工作日起算点却只写“收到投诉之日”，纯举报无起算点。 -/
inductive AdSubmissionKind where
  | complaint
  | tipoffOnly
  deriving DecidableEq, Repr

def adArt53DeadlineStartDay (kind : AdSubmissionKind) (receiptDay : Nat) : Option Nat :=
  match kind with
  | .complaint  => some receiptDay
  | .tipoffOnly => none

theorem advertising_art53_tipoff_missing_clock_start (d : Nat) :
    adArt53DeadlineStartDay .tipoffOnly d = none ∧
    adArt53DeadlineStartDay .complaint d = some d :=
  ⟨rfl, rfl⟩

/-- #28 《防洪法》第33条 × 第58条：第58条仅处罚未编/未批报告及未验收投产，遗漏第33条第2款方案内容与第3款房屋平顶义务。 -/
inductive FloodArt33Breach where
  | noReportOrUnapproved
  | reportMissingEvacuationPlan
  | unacceptedFacilityUse
  | pitchedRoofHouseInDetentionZone
  deriving DecidableEq, Repr

def floodArt58Penalized : FloodArt33Breach → Bool
  | .noReportOrUnapproved            => true
  | .unacceptedFacilityUse           => true
  | .reportMissingEvacuationPlan     => false
  | .pitchedRoofHouseInDetentionZone => false

theorem flood_art33_art58_omits_plan_content_and_flat_roof :
    floodArt58Penalized .reportMissingEvacuationPlan = false ∧
    floodArt58Penalized .pitchedRoofHouseInDetentionZone = false := by
  decide

/-- #29 《广告法》第34条 × 第60条：第34条四项义务中，第60条仅罚未建制度与未核对内容，遗漏未查验证明及证明不全仍发布。 -/
inductive AdArt34Breach where
  | noManagementSystem
  | noContentCheck
  | noCertificateInspection
  | publishedWithIncompleteCerts
  deriving DecidableEq, Repr

def adArt60Penalized : AdArt34Breach → Bool
  | .noManagementSystem           => true
  | .noContentCheck               => true
  | .noCertificateInspection      => false
  | .publishedWithIncompleteCerts => false

theorem advertising_art34_art60_omits_cert_check_and_ban :
    adArt60Penalized .noCertificateInspection = false ∧
    adArt60Penalized .publishedWithIncompleteCerts = false := by
  decide

/-- #31 《公路法》第85条第2款 × 第78条：撞损公路后已报告却未停车保护现场/未接受处理即驶离，不命中第78条“未报告”。 -/
structure HighwayDamageConduct where
  stoppedAndProtected : Bool
  reported            : Bool
  waitedForHandling   : Bool
  deriving DecidableEq, Repr

def highwayArt85Compliant (c : HighwayDamageConduct) : Bool :=
  c.stoppedAndProtected && c.reported && c.waitedForHandling

def highwayArt78Penalized (c : HighwayDamageConduct) : Bool :=
  !c.reported

theorem highway_art85_art78_report_and_flee_escapes_penalty :
    let c : HighwayDamageConduct := ⟨false, true, false⟩
    highwayArt85Compliant c = false ∧ highwayArt78Penalized c = false := by
  decide

/-- #33 《契税法》第2、4、5条：第2条明文将作价投资（入股）、偿还债务纳入征税，但第4条计税依据三项均无法涵摄有价非买卖转移。 -/
inductive DeedTransferKind where
  | grantOrSale            -- 出让、出售、买卖（第4条第1项：成交价格）
  | exchange               -- 互换（第4条第2项：差额）
  | giftOrNoPrice          -- 赠与及其他没有价格的转移（第4条第3项：核定）
  | valuedEquityInvest     -- 作价投资（入股）（有作价、非买卖互换、非无价格）
  | valuedDebtSettlement   -- 以房/地抵偿债务（有对价、非买卖互换、非无价格）
  deriving DecidableEq, Repr

def deedArt2Taxable (_ : DeedTransferKind) : Bool := true

inductive DeedArt4TaxBase where
  | transactionPrice
  | exchangeDifference
  | assessedForNoPrice
  deriving DecidableEq, Repr

def deedArt4LiteralBase : DeedTransferKind → Option DeedArt4TaxBase
  | .grantOrSale          => some .transactionPrice
  | .exchange             => some .exchangeDifference
  | .giftOrNoPrice        => some .assessedForNoPrice
  | .valuedEquityInvest   => none
  | .valuedDebtSettlement => none

theorem deedTax_art2_art4_valued_non_sale_missing_base :
    deedArt2Taxable .valuedEquityInvest = true ∧
    deedArt4LiteralBase .valuedEquityInvest = none ∧
    deedArt2Taxable .valuedDebtSettlement = true ∧
    deedArt4LiteralBase .valuedDebtSettlement = none := by
  decide

/-- #34 《广告法》第36条（资料真实性义务）在第60条及本法罚则中无对应条款（第60条仅列第34、35条）。 -/
inductive AdProviderArticle where
  | art34_verify
  | art35_feeSchedule
  | art36_trueMetrics
  deriving DecidableEq, Repr

def adArt60CoversArticle : AdProviderArticle → Bool
  | .art34_verify      => true
  | .art35_feeSchedule => true
  | .art36_trueMetrics => false

theorem advertising_art36_omitted_from_art60 :
    adArt60CoversArticle .art36_trueMetrics = false ∧
    adArt60CoversArticle .art34_verify = true ∧
    adArt60CoversArticle .art35_feeSchedule = true := by
  decide

/-- #36 《种子法》第21、22、23条：审定品种严重缺陷须“停止推广、销售”，登记品种仅“停止推广”，未禁一般库存销售。 -/
inductive SeedVarietyTrack where
  | approvedMajorCrop     -- 第21条：审定品种
  | registeredNonMajor    -- 第22条：登记品种
  deriving DecidableEq, Repr

def seedSevereDefectBansGeneralSale : SeedVarietyTrack → Bool
  | .approvedMajorCrop  => true
  | .registeredNonMajor => false

theorem seedLaw_art21_art22_registered_defect_no_sale_ban :
    seedSevereDefectBansGeneralSale .approvedMajorCrop = true ∧
    seedSevereDefectBansGeneralSale .registeredNonMajor = false := by
  decide

/-- #42 《广告法》第43条 × 第62条：任何单位/个人不得擅发广告，但第62条第1款罚款对象仅限广告主。 -/
inductive AdSenderRole where
  | advertiser
  | commissionedOperator
  | thirdPartyIndividual
  deriving DecidableEq, Repr

def adArt43Prohibited (_ : AdSenderRole) : Bool := true
def adArt62FineTarget : AdSenderRole → Bool
  | .advertiser           => true
  | .commissionedOperator => false
  | .thirdPartyIndividual => false

theorem advertising_art43_art62_non_advertiser_sender_unpenalized :
    adArt43Prohibited .commissionedOperator = true ∧
    adArt62FineTarget .commissionedOperator = false ∧
    adArt43Prohibited .thirdPartyIndividual = true ∧
    adArt62FineTarget .thirdPartyIndividual = false := by
  decide

/-- #43 《数据安全法》第43条 × 第49条/第45条：授权公共事务组织适用第四章义务，却不落入第49条“国家机关”或第45条列举条款。 -/
inductive GovDataHandlerKind where
  | stateOrgan
  | authorizedPublicOrg
  deriving DecidableEq, Repr

def dslCh4Applies (_ : GovDataHandlerKind) : Bool := true
def dslArt49Applies : GovDataHandlerKind → Bool
  | .stateOrgan          => true
  | .authorizedPublicOrg => false

theorem dataSecurity_art43_art49_authorized_org_gap :
    dslCh4Applies .authorizedPublicOrg = true ∧
    dslArt49Applies .authorizedPublicOrg = false := by
  decide

/-- #44 《石油天然气管道保护法》第42条 × 第50条：停运/封存/报废须“采取安全防护措施并报备案”，第50条第7项仅罚前者。 -/
structure PipelineDecommissionState where
  safetyMeasuresTaken : Bool
  filedWithAuthority  : Bool
  deriving DecidableEq, Repr

def pipelineArt42Compliant (s : PipelineDecommissionState) : Bool :=
  s.safetyMeasuresTaken && s.filedWithAuthority

def pipelineArt50Item7Penalized (s : PipelineDecommissionState) : Bool :=
  !s.safetyMeasuresTaken

def pipelineArt50Item7Patched (s : PipelineDecommissionState) : Bool :=
  !s.safetyMeasuresTaken || !s.filedWithAuthority

theorem pipeline_art42_art50_omits_filing_breach :
    (∃ s : PipelineDecommissionState, pipelineArt42Compliant s = false ∧ pipelineArt50Item7Penalized s = false) ∧
    (∀ s : PipelineDecommissionState, pipelineArt50Item7Patched s = !pipelineArt42Compliant s) := by
  constructor
  · exact ⟨⟨true, false⟩, rfl, rfl⟩
  · intro ⟨a, b⟩
    cases a <;> cases b <;> rfl

/-- #45 《种子法》第30条 × 第32条：植物新品种强制许可与第32条权利人书面同意要件冲突。 -/
structure SeedLicenseState where
  hasCompulsoryLicense : Bool
  holderWrittenConsent : Bool
  deriving DecidableEq, Repr

def seedArt30Authorized (s : SeedLicenseState) : Bool := s.hasCompulsoryLicense || s.holderWrittenConsent
def seedArt32LiteralEligible (s : SeedLicenseState) : Bool := s.holderWrittenConsent

theorem seedLaw_art30_art32_compulsory_license_blocked :
    let s : SeedLicenseState := ⟨true, false⟩
    seedArt30Authorized s = true ∧ seedArt32LiteralEligible s = false := by
  decide

/-- #46 《畜牧法》第24条 × 第31条第（六）项：经批准引进境外品种符合第24条许可条件，却因未国内审定/鉴定触犯第31条第（六）项禁售。 -/
structure BreedingStockOrigin where
  domesticCertified : Bool
  approvedImport    : Bool
  deriving DecidableEq, Repr

def livestockArt24Licensed (o : BreedingStockOrigin) : Bool := o.domesticCertified || o.approvedImport
def livestockArt31Item6SaleBanned (o : BreedingStockOrigin) : Bool := !o.domesticCertified

theorem livestock_art24_art31_approved_import_licensed_yet_banned :
    let o : BreedingStockOrigin := ⟨false, true⟩
    livestockArt24Licensed o = true ∧ livestockArt31Item6SaleBanned o = true := by
  decide

/-- #48 《广告法》第44条第2款 × 第62条第2款：弹出广告可一键关闭但严重卡顿影响正常使用网络时，违反前句却不触发后句罚则。 -/
structure PopupAdState where
  respectsNormalUse : Bool
  hasOneClickClose  : Bool
  deriving DecidableEq, Repr

def adArt44Para2Compliant (s : PopupAdState) : Bool :=
  s.respectsNormalUse && s.hasOneClickClose

def adArt62Para2LiteralPenalized (s : PopupAdState) : Bool :=
  !s.hasOneClickClose

def adArt62Para2PatchedPenalized (s : PopupAdState) : Bool :=
  !s.respectsNormalUse || !s.hasOneClickClose

theorem advertising_art44_art62_network_disruption_with_close_btn_unpenalized :
    (∃ s : PopupAdState, adArt44Para2Compliant s = false ∧ adArt62Para2LiteralPenalized s = false) ∧
    (∀ s : PopupAdState, adArt62Para2PatchedPenalized s = !adArt44Para2Compliant s) := by
  constructor
  · exact ⟨⟨false, true⟩, rfl, rfl⟩
  · intro ⟨a, b⟩
    cases a <;> cases b <;> rfl

/-- #50 《建筑法》第69条 × 第72条：建设单位与监理单位串通降低质量，第69条仅罚监理，第72条仅罚建设单位要求设计/施工单位。 -/
inductive ConstructionCollusionPair where
  | ownerWithDesigner
  | ownerWithBuilder
  | ownerWithSupervisor
  deriving DecidableEq, Repr

def constructionArt72PenalizesOwner : ConstructionCollusionPair → Bool
  | .ownerWithDesigner   => true
  | .ownerWithBuilder    => true
  | .ownerWithSupervisor => false

theorem construction_art69_art72_owner_supervisor_collusion_gap :
    constructionArt72PenalizesOwner .ownerWithSupervisor = false ∧
    constructionArt72PenalizesOwner .ownerWithDesigner = true ∧
    constructionArt72PenalizesOwner .ownerWithBuilder = true := by
  decide

/-- #51 《反不正当竞争法》第2、8、24条：自然人经营者本人行贿违反第8条，却不在第24条“有关单位”或受贿个人罚则之列。 -/
inductive BriberySubject where
  | entityBriber
  | entityOfficer
  | naturalRecipient
  | naturalPersonOperatorBriber
  deriving DecidableEq, Repr

def aucArt24LiteralTarget : BriberySubject → Bool
  | .entityBriber                => true
  | .entityOfficer               => true
  | .naturalRecipient            => true
  | .naturalPersonOperatorBriber => false

theorem antiUnfairComp_art24_omits_natural_person_operator_briber :
    aucArt24LiteralTarget .naturalPersonOperatorBriber = false ∧
    aucArt24LiteralTarget .entityBriber = true := by
  decide

/-- #58 《计量法》第18条 × 第24条：第18条将“进口”纳入监督检查，但第24条不合格器具罚则仅覆盖制造、修理、销售。 -/
inductive MetrologyStage where
  | manufacture
  | repair
  | importUnsold
  | sell
  deriving DecidableEq, Repr

def metrologyArt18Inspected (_ : MetrologyStage) : Bool := true
def metrologyArt24Penalized : MetrologyStage → Bool
  | .manufacture  => true
  | .repair       => true
  | .sell         => true
  | .importUnsold => false

theorem metrology_art18_art24_imported_unsold_unpenalized :
    metrologyArt18Inspected .importUnsold = true ∧
    metrologyArt24Penalized .importUnsold = false := by
  decide

/-- #61 《耕地占用税法》第2条第2款 × 第10条第2款：“不缴纳”既非完税亦非第7条“免征”，无法提供第10条所列两类凭证。 -/
inductive FarmlandTaxStatus where
  | taxablePaid
  | art7Exempt
  | art2NonTaxable
  deriving DecidableEq, Repr

def farmlandArt10Certificate : FarmlandTaxStatus → Option String
  | .taxablePaid    => some "完税凭证"
  | .art7Exempt     => some "免税凭证"
  | .art2NonTaxable => none

theorem farmlandTax_art2_art10_nontaxable_missing_certificate :
    farmlandArt10Certificate .art2NonTaxable = none ∧
    (farmlandArt10Certificate .taxablePaid).isSome = true ∧
    (farmlandArt10Certificate .art7Exempt).isSome = true := by
  decide

/-- #64 《民用航空法》第50、51条：单驾驶员航空器飞行中唯一机长失能时，次席代理驾驶员集合为空。 -/
def secondInCommand {α : Type} (crew : List α) : Option α :=
  match crew with
  | _ :: deputy :: _ => some deputy
  | _                => none

theorem civilAviation_art50_art51_single_pilot_no_deputy {α : Type} (pilot : α) :
    secondInCommand [pilot] = none := by
  rfl

/-- #67 《畜牧法》第21条 × 第24、25条：经鉴定公告的新发现遗传资源依第21条可销售推广，却不在第24条第（一）项许可类别内。 -/
inductive LivestockArt21Object where
  | certifiedNewBreed
  | certifiedHybridLine
  | approvedForeignBreed
  | certifiedNewGeneticResource
  deriving DecidableEq, Repr

def livestockArt24LiteralCovers : LivestockArt21Object → Bool
  | .certifiedNewBreed           => true
  | .certifiedHybridLine         => true
  | .approvedForeignBreed        => true
  | .certifiedNewGeneticResource => false

theorem livestock_art21_art24_new_genetic_resource_gap :
    livestockArt24LiteralCovers .certifiedNewGeneticResource = false ∧
    livestockArt24LiteralCovers .certifiedNewBreed = true := by
  decide

/-- #70 《注册会计师法》第10条 × 第13条：限制民事行为能力不满足第10条准入条件，却不触发第13条“完全丧失”撤销条件。 -/
inductive CivilCapacityLevel where
  | full
  | limited
  | noneCap
  deriving DecidableEq, Repr

def cpaArt10EntryEligible : CivilCapacityLevel → Bool
  | .full => true
  | _     => false

def cpaArt13LiteralRevoke : CivilCapacityLevel → Bool
  | .noneCap => true
  | _        => false

theorem cpa_art10_art13_limited_capacity_asymmetry :
    cpaArt10EntryEligible .limited = false ∧
    cpaArt13LiteralRevoke .limited = false ∧
    cpaArt13LiteralRevoke .noneCap = true := by
  decide

/-- #71 《种子法》第37条 × 第40条：免办许可证的农民售种（`license = none`）无法满足第40条强制标注许可证编号义务。 -/
inductive SeedSellerKind where
  | licensedEnterprise (licenseNo : String)
  | art37ExemptFarmer
  deriving DecidableEq, Repr

def seedSellerLicenseNo : SeedSellerKind → Option String
  | .licensedEnterprise no => some no
  | .art37ExemptFarmer     => none

def seedArt37LawfulSeller (_ : SeedSellerKind) : Bool := true
def seedArt40LiteralLabelFeasible (k : SeedSellerKind) : Bool := (seedSellerLicenseNo k).isSome
def seedArt40PatchedLabelFeasible : SeedSellerKind → Bool
  | .licensedEnterprise _ => true
  | .art37ExemptFarmer    => true

theorem seedLaw_art37_art40_exempt_farmer_label_impossibility :
    seedArt37LawfulSeller .art37ExemptFarmer = true ∧
    seedArt40LiteralLabelFeasible .art37ExemptFarmer = false ∧
    (∀ k : SeedSellerKind, seedArt40PatchedLabelFeasible k = true) := by
  refine ⟨rfl, rfl, ?_⟩
  intro k
  cases k <;> rfl

/-- #72 《防洪法》第53、57条：“严重影响防洪”（限期拆除）与“影响行洪但尚可采取补救措施”（补救并罚款）在二者同真时竞合重叠。 -/
def floodArt57DemolishBranch (severe _remediable : Bool) : Bool := severe
def floodArt57RemedyBranch (affects remediable : Bool) : Bool := affects && remediable

/-- 修法补丁：明确“严重影响防洪且无法补救”才强制拆除，否则优先限期补救并罚款，全称互斥无重叠。 -/
def floodArt57PatchedDemolish (severe remediable : Bool) : Bool := severe && !remediable
def floodArt57PatchedRemedy (affects remediable : Bool) : Bool := affects && remediable

theorem flood_art53_art57_severe_yet_remediable_overlap :
    (floodArt57DemolishBranch true true = true ∧ floodArt57RemedyBranch true true = true) ∧
    (∀ s a r : Bool, ¬ (floodArt57PatchedDemolish s r = true ∧ floodArt57PatchedRemedy a r = true)) := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  intro s a r
  cases s <;> cases a <;> cases r <;> decide

end CnLaw.Findings.NationalAudit.Economic
