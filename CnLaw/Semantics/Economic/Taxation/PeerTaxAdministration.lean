import Init.Omega
import CnLaw.Generated.Economic.IncomeTaxLaw
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.TextPosition

/-!
# 中国大陆十八税种注册表、规则效期窗、发票与税收征管程序纯内核形式化

本模块将上游开源项目 **`hrf666666/china-tax-lean`**（MIT License，作者：`hrf666666`，
仓库 `https://github.com/hrf666666/china-tax-lean`，`Copyright (c) 2026 hrf666666`）中
具有结构互补价值的规则窗口门禁、中国大陆 18 税种注册表、发票生命周期、纳税申报与征管状态机、
税收滞纳金与个税专项附加扣除证据/防重复门禁，彻底剥离上游 `Mathlib` 与有理数 `ℚ` 依赖，
按 `lean-cn-law` 纯 Lean 4.36.0 零外部依赖整数内核架构完成深度重构。

## 相对既有财税模块的分工与法定条文深化改造

- 与既有 `IncomeTax.lean`（七级税率与年终奖断崖）、`ComprehensiveIncomeReconciliation.lean`（第 11、12 条汇算窗口）、
  `TaxRecovery.lean`（《税收征收管理法》第 52 条第 2 款追征期）、`SmallLowProfitCIT.lean` 与增值税系列正交互补、零重复；
- **官本条文忠实度深化**：
  1. 锚定 `corpus/income_tax_law.md`（《个人所得税法》第 2、6、11 条）SHA-256 文本位置，
     并逐字对齐 `CnLawNational.S.Economic.S012`（《中华人民共和国税收征收管理法》2015 年修正，
     `lexifina/china-law@8cfb75cfc5`）第 21、25、27、31、32、51、88 条原文；
  2. **第 88 条双轨救济精确重构**：上游 `advanceDispute` 未区分“纳税争议”与“处罚/强制/保全争议”。
     本模块严格按第 88 条第 1 款（纳税争议必须先缴清税款及滞纳金或提供担保、且须经行政复议前置方可起诉）
     与第 88 条第 2 款（处罚、强制执行、税收保全争议可直接起诉或复议，无前置缴税/复议门槛）分轨建模并证明隔离定理；
  3. **第 31 条第 2 款与第 32 条精确整数算术**：锁定延期缴纳税款法定 3 个月上限，锁定按日加收滞纳税款万分之五
     （`5 / 10000`）的精确万分之一分计量，并给出累计满 2,000 日达到本金 100% 及超 2,000 日突破本金的精确阈值定理
     （客观呈现《税收征收管理法》第 32 条与《行政强制法》第 45 条第 2 款之间的实务衔接张力，不夸大定性）；
  4. **纯整数分半入舍入与防御性 `Option` 边界**：以纯自然数公式 `(2 * num + den) / (2 * den)` 替代上游 `Mathlib` 的
     `ℚ` 舍入，除零与证据缺失/重复扣除均显式返回 `none` 而不静默归零。

## 许可与署名说明

- 上游来源：`hrf666666/china-tax-lean`（`ChinaTax/TaxCore.lean`、`ChinaTax/TaxAdministration.lean`、
  `ChinaTax/Invoice.lean`、`ChinaTax/OtherTaxes.lean`、`ChinaTax/IndividualIncomeTax.lean`），
  依 **MIT License** 授权，完整版权声明见根目录 `NOTICE`。
- 本模块纯内核重构代码依仓库整体 **Apache-2.0** 协议发布，保留上游全部署名与 MIT 许可声明。
-/

namespace CnLaw.Semantics.PeerTaxAdministration

/-! ## 一、官方逐字条文 SHA-256 锚定（《个人所得税法》） -/

def iitSource (s : Sec) (path : List Nat) :=
  TextPosition.ofPath? Generated.corpusDigest? s path

/-- 校验《个人所得税法》第 2、6、11 条（专项附加扣除及汇算扣缴条款）在仓内语料中的位置。 -/
theorem sources_exist :
    (iitSource Generated.IncomeTaxLaw.sec_2 [1]).isSome ∧
    (iitSource Generated.IncomeTaxLaw.sec_6 [1, 1]).isSome ∧
    (iitSource Generated.IncomeTaxLaw.sec_6 [4]).isSome ∧
    (iitSource Generated.IncomeTaxLaw.sec_11 [2]).isSome := by
  decide

/-! ## 二、中国大陆十八税种注册表与规则效期窗口门禁 -/

abbrev DateKey := Nat
abbrev AmountFen := Nat

/-- 规则效力状态：防止草案（`draft`）或已废止规则（`retired`）静默进入现行法计税入口。 -/
inductive RuleStatus where
  | enacted
  | administrative
  | draft
  | retired
  deriving DecidableEq, Repr

/-- 半开效期窗 `[effectiveFrom, effectiveTo)`，绑定法域、来源标识与效力状态。 -/
structure RuleWindow where
  effectiveFrom : DateKey
  effectiveTo : Option DateKey
  jurisdiction : String
  sourceId : String
  status : RuleStatus
  deriving DecidableEq, Repr

/-- 判定规则窗口在给定日期 `date`（统一可比日序键）是否处于有效半开区间内。 -/
def activeOn (w : RuleWindow) (date : DateKey) : Bool :=
  decide (w.effectiveFrom ≤ date) &&
    match w.effectiveTo with
    | none => true
    | some stop => decide (date < stop)

/-- 判定现行法定规则在 `date` 是否可直接作为现行法律计算入口使用（须处于效期窗且状态为 `enacted`）。 -/
def ruleUsable (w : RuleWindow) (date : DateKey) : Bool :=
  activeOn w date && (w.status == .enacted)

theorem activeOn_iff (w : RuleWindow) (date : DateKey) :
    activeOn w date = true ↔
      w.effectiveFrom ≤ date ∧
        match w.effectiveTo with
        | none => True
        | some stop => date < stop := by
  cases hTo : w.effectiveTo <;> simp [activeOn, hTo]

theorem ruleUsable_iff (w : RuleWindow) (date : DateKey) :
    ruleUsable w date = true ↔ activeOn w date = true ∧ w.status = .enacted := by
  simp [ruleUsable]

theorem draft_and_retired_never_usable (w : RuleWindow) (date : DateKey)
    (h : w.status = .draft ∨ w.status = .retired) :
    ruleUsable w date = false := by
  rcases h with h | h <;> simp [ruleUsable, h]

theorem expired_window_not_active (w : RuleWindow) (date stop : DateKey)
    (hTo : w.effectiveTo = some stop) (hStop : stop ≤ date) :
    activeOn w date = false := by
  have hNotLt : ¬ (date < stop) := Nat.not_lt_of_ge hStop
  simp [activeOn, hTo, hNotLt]

theorem inverted_window_never_active (w : RuleWindow) (date stop : DateKey)
    (hTo : w.effectiveTo = some stop) (hInv : stop ≤ w.effectiveFrom) :
    activeOn w date = false := by
  by_cases h1 : w.effectiveFrom ≤ date
  · have hNotLt : ¬ (date < stop) := Nat.not_lt_of_ge (Nat.le_trans hInv h1)
    simp [activeOn, hTo, h1, hNotLt]
  · simp [activeOn, hTo, h1]

/-- 中国大陆现行 18 个法定税种枚举。 -/
inductive TaxKind where
  | valueAdded
  | consumption
  | enterpriseIncome
  | individualIncome
  | resource
  | urbanMaintenance
  | property
  | stamp
  | urbanLandUse
  | landValueAdded
  | vehicleVessel
  | vehiclePurchase
  | deed
  | farmlandOccupation
  | tobacco
  | environmental
  | customs
  | tonnage
  deriving DecidableEq, Repr

structure TaxDescriptor where
  kind : TaxKind
  nameZh : String
  sourceId : String
  status : RuleStatus
  deriving DecidableEq, Repr

def allTaxKinds : List TaxKind :=
  [ .valueAdded, .consumption, .enterpriseIncome, .individualIncome,
    .resource, .urbanMaintenance, .property, .stamp, .urbanLandUse,
    .landValueAdded, .vehicleVessel, .vehiclePurchase, .deed,
    .farmlandOccupation, .tobacco, .environmental, .customs, .tonnage ]

def taxRegistry : List TaxDescriptor :=
  [ ⟨.valueAdded, "增值税", "PRC-VAT-LAW", .enacted⟩,
    ⟨.consumption, "消费税", "PRC-CONSUMPTION-TAX", .administrative⟩,
    ⟨.enterpriseIncome, "企业所得税", "PRC-CIT-LAW", .enacted⟩,
    ⟨.individualIncome, "个人所得税", "PRC-IIT-LAW", .enacted⟩,
    ⟨.resource, "资源税", "PRC-RESOURCE-TAX-LAW", .enacted⟩,
    ⟨.urbanMaintenance, "城市维护建设税", "PRC-UMC-TAX-LAW", .enacted⟩,
    ⟨.property, "房产税", "PRC-PROPERTY-TAX", .administrative⟩,
    ⟨.stamp, "印花税", "PRC-STAMP-TAX-LAW", .enacted⟩,
    ⟨.urbanLandUse, "城镇土地使用税", "PRC-URBAN-LAND-USE-TAX", .administrative⟩,
    ⟨.landValueAdded, "土地增值税", "PRC-LAT", .administrative⟩,
    ⟨.vehicleVessel, "车船税", "PRC-VEHICLE-VESSEL-TAX-LAW", .enacted⟩,
    ⟨.vehiclePurchase, "车辆购置税", "PRC-VEHICLE-PURCHASE-TAX-LAW", .enacted⟩,
    ⟨.deed, "契税", "PRC-DEED-TAX-LAW", .enacted⟩,
    ⟨.farmlandOccupation, "耕地占用税", "PRC-FARMLAND-OCCUPATION-TAX-LAW", .enacted⟩,
    ⟨.tobacco, "烟叶税", "PRC-TOBACCO-TAX-LAW", .enacted⟩,
    ⟨.environmental, "环境保护税", "PRC-ENVIRONMENTAL-TAX-LAW", .enacted⟩,
    ⟨.customs, "关税", "PRC-TARIFF-LAW", .enacted⟩,
    ⟨.tonnage, "船舶吨税", "PRC-TONNAGE-TAX-LAW", .enacted⟩ ]

/-- 18 税种目录无重复、完备覆盖全部枚举且与注册表一一对齐。 -/
theorem taxKinds_complete_and_nodup :
    allTaxKinds.length = 18 ∧
    taxRegistry.length = 18 ∧
    allTaxKinds.Nodup ∧
    taxRegistry.map (·.kind) = allTaxKinds := by
  decide

theorem every_taxKind_in_allTaxKinds (k : TaxKind) : k ∈ allTaxKinds := by
  cases k <;> simp [allTaxKinds]

/-! ## 三、纯整数半入舍入与发票生命周期状态机（《税收征收管理法》第 21 条） -/

/-- 纯自然数有理除法半入（Half-Up）取整：计算 `floor(num / den + 1/2) = (2 * num + den) / (2 * den)`；
分母为零时显式返回 `none` 拒绝非法除零。 -/
def roundHalfUpDiv (num den : Nat) : Option Nat :=
  if den = 0 then none
  else some ((2 * num + den) / (2 * den))

theorem roundHalfUpDiv_none_iff (num den : Nat) :
    roundHalfUpDiv num den = none ↔ den = 0 := by
  unfold roundHalfUpDiv
  split <;> simp_all

/-- 整除情形下，半入取整精确等于商 `q`。 -/
theorem roundHalfUpDiv_exact_multiple (q den : Nat) (hDen : 0 < den) :
    roundHalfUpDiv (q * den) den = some q := by
  have hNe : den ≠ 0 := by omega
  unfold roundHalfUpDiv
  simp only [hNe, ↓reduceIte, Option.some.injEq]
  have hEq : 2 * (q * den) + den = den + q * (2 * den) := by
    rw [Nat.add_comm, Nat.mul_left_comm]
  rw [hEq, Nat.add_mul_div_right _ _ (by omega)]
  have hSmall : den / (2 * den) = 0 := Nat.div_eq_of_lt (by omega)
  omega

/-- 恰好一半（`num = q * (2*k) + k`, `den = 2*k > 0`）时，半入规则严格向上入 1。 -/
theorem roundHalfUpDiv_exact_half_rounds_up (q k : Nat) (hk : 0 < k) :
    roundHalfUpDiv (q * (2 * k) + k) (2 * k) = some (q + 1) := by
  have hNe : 2 * k ≠ 0 := by omega
  unfold roundHalfUpDiv
  simp only [hNe, ↓reduceIte, Option.some.injEq]
  have hDen2 : 2 * (2 * k) = 4 * k := by omega
  have hMul4 : 2 * (q * (2 * k)) = q * (4 * k) := by
    rw [Nat.mul_left_comm, hDen2]
  have hEq : 2 * (q * (2 * k) + k) + 2 * k = (q + 1) * (4 * k) := by
    rw [Nat.mul_add, Nat.add_assoc, hMul4, Nat.add_mul, Nat.one_mul]
    omega
  rw [hEq, hDen2, Nat.mul_div_cancel _ (by omega)]

/-- 含税价按万分比税率 `rateBps`（如 13% 对应 `1300`）拆分为不含税价与税额（半入至整数分）。 -/
def splitTaxInclusiveFen (grossFen rateBps : Nat) : Nat × Nat :=
  let den := 10_000 + rateBps
  let netFen := (2 * (grossFen * 10_000) + den) / (2 * den)
  (netFen, grossFen - netFen)

/-- 对任意非负含税额与税率，拆出的不含税额不超过含税总额，且 `不含税额 + 税额 = 含税总额` 精确守恒。 -/
theorem splitTaxInclusiveFen_conserved (grossFen rateBps : Nat) :
    let (netFen, taxFen) := splitTaxInclusiveFen grossFen rateBps
    netFen ≤ grossFen ∧ netFen + taxFen = grossFen := by
  dsimp [splitTaxInclusiveFen]
  have hDenPos : 0 < 2 * (10_000 + rateBps) := by omega
  have hLe : (2 * (grossFen * 10_000) + (10_000 + rateBps)) / (2 * (10_000 + rateBps)) ≤ grossFen := by
    rw [Nat.div_le_iff_le_mul_add_pred hDenPos]
    have hMul : grossFen * 10_000 ≤ grossFen * (10_000 + rateBps) :=
      Nat.mul_le_mul_left grossFen (Nat.le_add_right 10_000 rateBps)
    have hTwo : 2 * (grossFen * 10_000) ≤ 2 * (grossFen * (10_000 + rateBps)) :=
      Nat.mul_le_mul_left 2 hMul
    have hComm : 2 * (grossFen * (10_000 + rateBps)) = (2 * (10_000 + rateBps)) * grossFen := by
      rw [Nat.mul_comm grossFen (10_000 + rateBps), ← Nat.mul_assoc]
    rw [hComm] at hTwo
    omega
  exact ⟨hLe, Nat.add_sub_of_le hLe⟩

/-- 发票状态机（对应《税收征收管理法》第 21 条及发票管理办法开具、红字冲销、作废流转）。 -/
inductive InvoiceState where
  | draft
  | issued
  | redLetter
  | voided
  deriving DecidableEq, Repr

inductive InvoiceEvent where
  | issue
  | redLetter
  | void
  deriving DecidableEq, Repr

def advanceInvoice : InvoiceState → InvoiceEvent → Option InvoiceState
  | .draft, .issue => some .issued
  | .issued, .redLetter => some .redLetter
  | .issued, .void => some .voided
  | _, _ => none

/-- 红字冲销与作废均为终止吸收态，不得再触发任何二次流转。 -/
theorem invoice_terminal_absorbing (s : InvoiceState) (e : InvoiceEvent)
    (h : s = .redLetter ∨ s = .voided) :
    advanceInvoice s e = none := by
  rcases h with rfl | rfl <;> cases e <;> rfl

/-- 草稿发票未经正式开具不得直接红冲或作废。 -/
theorem invoice_draft_must_issue_first (e : InvoiceEvent) (h : e ≠ .issue) :
    advanceInvoice .draft e = none := by
  cases e with
  | issue => exact False.elim (h rfl)
  | redLetter => rfl
  | void => rfl

/-! ## 四、纳税申报、延期缴税上限、滞纳金与第 88 条双轨救济状态机 -/

/-- 《税收征收管理法》第 31 条第 2 款：因特殊困难经省级税务机关批准延期缴纳税款，最长不得超过 3 个月。 -/
def approvePaymentExtension (provincialApproval : Bool) (requestedMonths : Nat) : Option Nat :=
  if provincialApproval = true ∧ 0 < requestedMonths ∧ requestedMonths ≤ 3 then
    some requestedMonths
  else
    none

theorem payment_extension_valid_iff (approved : Bool) (months : Nat) :
    approvePaymentExtension approved months = some months ↔
      approved = true ∧ 0 < months ∧ months ≤ 3 := by
  unfold approvePaymentExtension
  split <;> simp_all

theorem payment_extension_rejects_over_three_months (approved : Bool) (months : Nat)
    (hOver : 3 < months) :
    approvePaymentExtension approved months = none := by
  unfold approvePaymentExtension
  have hNot : ¬ (approved = true ∧ 0 < months ∧ months ≤ 3) := by omega
  simp [hNot]

/-- 纳税申报与征管状态机（对应第 25、27、31、51 条申报、更正、缴款、退税与税务检查流转）。 -/
inductive FilingState where
  | notDue
  | due
  | submitted
  | corrected
  | paid
  | refunded
  | audited
  deriving DecidableEq, Repr

inductive FilingEvent where
  | becomeDue
  | submit
  | correct
  | pay
  | refund
  | audit
  deriving DecidableEq, Repr

def advanceFiling : FilingState → FilingEvent → Option FilingState
  | .notDue, .becomeDue => some .due
  | .due, .submit => some .submitted
  | .submitted, .correct => some .corrected
  | .submitted, .pay => some .paid
  | .corrected, .pay => some .paid
  | .paid, .refund => some .refunded
  | .paid, .audit => some .audited
  | .refunded, .audit => some .audited
  | _, _ => none

/-- 税务检查终结状态 `audited` 为吸收终态，不再接受常规申报或缴款事件。 -/
theorem filing_audited_terminal (e : FilingEvent) :
    advanceFiling .audited e = none := by
  cases e <;> rfl

/-- 依第 51 条，退税（`refund`）流转仅能从已缴款状态（`paid`）触发。 -/
theorem filing_refund_requires_paid (s : FilingState) :
    (advanceFiling s .refund).isSome = true ↔ s = .paid := by
  cases s <;> decide

/-- 《税收征收管理法》第 32 条：从滞纳税款之日起，按日加收滞纳税款万分之五的滞纳金。
返回精确的 `1 / 10000 分` 整数计量（即 `taxFen * overdueDays * 5`，实际分值 = 结果 ÷ 10000），杜绝浮点与过早截断误差。 -/
def lateFeeTenThousandthsFen (taxFen overdueDays : Nat) : Nat :=
  taxFen * overdueDays * 5

theorem lateFee_zero_boundaries (taxFen overdueDays : Nat) :
    lateFeeTenThousandthsFen taxFen 0 = 0 ∧
    lateFeeTenThousandthsFen 0 overdueDays = 0 := by
  simp [lateFeeTenThousandthsFen]

theorem lateFee_monotone (tax1 tax2 days1 days2 : Nat)
    (hTax : tax1 ≤ tax2) (hDays : days1 ≤ days2) :
    lateFeeTenThousandthsFen tax1 days1 ≤ lateFeeTenThousandthsFen tax2 days2 := by
  unfold lateFeeTenThousandthsFen
  have h1 : tax1 * days1 ≤ tax2 * days2 := Nat.mul_le_mul hTax hDays
  exact Nat.mul_le_mul_right 5 h1

theorem lateFee_additive_days (taxFen d1 d2 : Nat) :
    lateFeeTenThousandthsFen taxFen (d1 + d2) =
      lateFeeTenThousandthsFen taxFen d1 + lateFeeTenThousandthsFen taxFen d2 := by
  unfold lateFeeTenThousandthsFen
  rw [Nat.mul_add, Nat.add_mul]

/-- 《税收征收管理法》第 32 条与《行政强制法》第 45 条第 2 款（滞纳金不超本金上限）之精确临界阈值：
滞纳满 2,000 日时，按日万分之五累计滞纳金恰好等于本金 100%（`taxFen * 10000` 个万分之一分）；
超过 2,000 日且本金为正时，未封顶之第 32 条滞纳金严格超出滞纳税款本金。 -/
theorem lateFee_principal_threshold_2000_days (taxFen days : Nat) (hTax : 0 < taxFen) :
    lateFeeTenThousandthsFen taxFen 2000 = taxFen * 10_000 ∧
    (2000 < days → taxFen * 10_000 < lateFeeTenThousandthsFen taxFen days) := by
  have hBase : lateFeeTenThousandthsFen taxFen 2000 = taxFen * 10_000 := by
    unfold lateFeeTenThousandthsFen
    rw [Nat.mul_assoc]
  refine ⟨hBase, ?_⟩
  intro hGt
  rw [← hBase]
  unfold lateFeeTenThousandthsFen
  have hMul : taxFen * 2000 < taxFen * days := Nat.mul_lt_mul_of_pos_left hGt hTax
  exact Nat.mul_lt_mul_of_pos_right hMul (by decide)

/-! ### 《税收征收管理法》第 88 条双轨税务争议救济状态机 -/

/-- 第 88 条区分两类税务争议：
- `taxAssessment`（第 1 款）：纳税争议（须先缴税/滞纳金或提供担保，且须复议前置）；
- `penaltyOrMeasure`（第 2 款）：对处罚决定、强制执行措施或者税收保全措施不服（可直接复议或直接起诉）。 -/
inductive TaxDisputeKind where
  | taxAssessment
  | penaltyOrMeasure
  deriving DecidableEq, Repr

/-- 第 88 条第 1 款前置履行事实：已依法缴纳/解缴税款及滞纳金，或已提供经税务机关确认的相应担保。 -/
structure TaxDisputePrereqs where
  taxAndLateFeePaid : Bool
  approvedGuaranteeProvided : Bool
  deriving DecidableEq, Repr

def satisfiesArt88PayOrGuarantee (p : TaxDisputePrereqs) : Bool :=
  p.taxAndLateFeePaid || p.approvedGuaranteeProvided

inductive TaxDisputeState where
  | initial
  | reconsideration
  | litigation
  | closed
  deriving DecidableEq, Repr

inductive TaxDisputeAction where
  | fileReconsideration
  | fileLitigation
  | close
  deriving DecidableEq, Repr

/-- 第 88 条双轨救济状态转移函数：严格编码第 1 款“清税/担保 + 复议前置”与第 2 款“复议/诉讼任选”。 -/
def advanceTaxDispute (kind : TaxDisputeKind) (p : TaxDisputePrereqs)
    (s : TaxDisputeState) (a : TaxDisputeAction) : Option TaxDisputeState :=
  match s, a with
  | .initial, .fileReconsideration =>
      match kind with
      | .taxAssessment =>
          if satisfiesArt88PayOrGuarantee p then some .reconsideration else none
      | .penaltyOrMeasure =>
          some .reconsideration
  | .initial, .fileLitigation =>
      match kind with
      | .taxAssessment => none
      | .penaltyOrMeasure => some .litigation
  | .reconsideration, .fileLitigation => some .litigation
  | .reconsideration, .close => some .closed
  | .litigation, .close => some .closed
  | _, _ => none

/-- 第 88 条第 1 款：纳税争议未缴纳税款/滞纳金且未提供担保时，不得申请行政复议。 -/
theorem art88_tax_dispute_requires_pay_or_guarantee (p : TaxDisputePrereqs) :
    advanceTaxDispute .taxAssessment p .initial .fileReconsideration = some .reconsideration ↔
      p.taxAndLateFeePaid = true ∨ p.approvedGuaranteeProvided = true := by
  cases hp1 : p.taxAndLateFeePaid <;> cases hp2 : p.approvedGuaranteeProvided <;>
    simp [advanceTaxDispute, satisfiesArt88PayOrGuarantee, hp1, hp2]

/-- 第 88 条第 1 款：纳税争议无论是否已缴税或提供担保，均不得跳过行政复议直接向人民法院起诉。 -/
theorem art88_tax_dispute_forbids_direct_litigation (p : TaxDisputePrereqs) :
    advanceTaxDispute .taxAssessment p .initial .fileLitigation = none := rfl

/-- 第 88 条第 2 款：处罚决定、强制执行或税收保全争议无需清税担保即可直接复议或直接向人民法院起诉。 -/
theorem art88_non_tax_dispute_allows_direct_remedies (p : TaxDisputePrereqs) :
    advanceTaxDispute .penaltyOrMeasure p .initial .fileReconsideration = some .reconsideration ∧
    advanceTaxDispute .penaltyOrMeasure p .initial .fileLitigation = some .litigation :=
  ⟨rfl, rfl⟩

/-- 任何税务争议一旦结案（`closed`），不得再经本入口触发后续程序流转。 -/
theorem art88_closed_terminal (kind : TaxDisputeKind) (p : TaxDisputePrereqs) (a : TaxDisputeAction) :
    advanceTaxDispute kind p .closed a = none := by
  cases a <;> rfl

/-! ## 五、个税专项附加扣除证据与防重复扣除防御门禁（《个人所得税法》第 6、11 条） -/

/-- 专项附加扣除七项项目汇总及凭证完整性、跨主体防重复扣除核验标志（金额单位：分）。
按《个人所得税专项附加扣除暂行办法》第 20 条，住房贷款利息与住房租金同一纳税年度互斥，合并以
`housingInterestOrRentFen` 承载；其余五项分别对应子女教育、赡养老人、3 岁以下婴幼儿照护、继续教育与大病医疗。 -/
structure DeductionEvidenceInput where
  childrenEducationFen : AmountFen
  elderCareFen : AmountFen
  infantCareFen : AmountFen
  continuingEducationFen : AmountFen
  housingInterestOrRentFen : AmountFen
  seriousMedicalFen : AmountFen
  evidenceComplete : Bool
  overlapFree : Bool
  deriving DecidableEq, Repr

/-- 仅当留存备查凭证完整且无重复扣除时返回总额（分）；否则显式返回 `none` 拒绝静默归零。 -/
def verifiedSpecialAdditionalTotalFen (d : DeductionEvidenceInput) : Option AmountFen :=
  if d.evidenceComplete = true ∧ d.overlapFree = true then
    some (d.childrenEducationFen + d.elderCareFen + d.infantCareFen +
      d.continuingEducationFen + d.housingInterestOrRentFen + d.seriousMedicalFen)
  else
    none

theorem deduction_gate_none_iff (d : DeductionEvidenceInput) :
    verifiedSpecialAdditionalTotalFen d = none ↔
      d.evidenceComplete = false ∨ d.overlapFree = false := by
  cases h1 : d.evidenceComplete <;> cases h2 : d.overlapFree <;>
    simp [verifiedSpecialAdditionalTotalFen, h1, h2]

theorem deduction_gate_sum_when_verified (d : DeductionEvidenceInput)
    (hEv : d.evidenceComplete = true) (hNoDup : d.overlapFree = true) :
    verifiedSpecialAdditionalTotalFen d =
      some (d.childrenEducationFen + d.elderCareFen + d.infantCareFen +
        d.continuingEducationFen + d.housingInterestOrRentFen + d.seriousMedicalFen) := by
  simp [verifiedSpecialAdditionalTotalFen, hEv, hNoDup]

end CnLaw.Semantics.PeerTaxAdministration
