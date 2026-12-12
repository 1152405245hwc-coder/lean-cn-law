import Init.Omega
import CnLaw.Generated.CivilCommercial.CivilCodeProperty
import CnLaw.Generated.CivilCommercial.CivilCodeContracts.Part002
import CnLaw.Generated.CivilCommercial.CivilCodeContracts.Part003
import CnLaw.Generated.CivilCommercial.CivilCodeSecurityInterp
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.TextPosition

/-!
# 《中华人民共和国民法典》动产与功能担保顺位病理、三阶分离字典序代数（3S-SLPA）与比较法序论

本模块将上游开源项目 **`vespertinewater/PRCLaw`**（MIT License，作者：柯晨皓 / Chenhao Ke，
中山大学深圳校区，ORCID `0009-0007-6829-549X`，仓库 `https://github.com/vespertinewater/PRCLaw`，
`Copyright (c) 2026 Chenhao Ke (柯晨皓)`）中关于《民法典》动产担保顺位冲突、三阶分离字典序代数
（3S-SLPA）、第 409 条第 1 款多债权人顺位变更非不利算子及比较法公示登记序论的核心成果，
按 `lean-cn-law` 纯内核架构完成深度重构与语料锚定。

## 相对既有模块的分工与上游深化改造

- 与既有 `MortgagePriority.lean`（第 414 条第 1 款双抵押分配）、`PurchaseMoneyPriority.lean`
  （担保制度解释第 57 条有界门禁）及 `SecurityPriority.lean`（四类担保两两顺位）正交互补、零重复；
- **官方语料 SHA-256 锚定**：通过 `TextPosition.ofPath? Generated.corpusDigest?` 将全部 15 处核心条文
  （《民法典》第 403、404、409、414、415、416、429、447、456、641、745 条及
  《民法典担保制度司法解释》〔法释〔2020〕28号〕第 54、56、57、67 条）绑定至仓内逐字官本；
- **逐字条文忠实度深化**：
  1. 完整覆盖《担保制度解释》第 56 条第 1 款全部 **5 项**正常经营活动买受人除外情形
     （含第（四）项直接或间接控制关系与第（五）项应当查询抵押登记而未查询的其他情形，上游仅建模前 3 项）；
  2. 《民法典》第 416 条价款超级优先权严格限定交付后十日内办理登记（`collateralAcqTime ≤ tReg ∧ tReg ≤ collateralAcqTime + 10`），
     交付前预登记与节假日顺延规则留交个案另核；
  3. 金额统一采用非负整数分（`Nat`，1 元 = 100 分），杜绝浮点误差。

## 许可与署名说明

- 上游来源：`vespertinewater/PRCLaw`（`PRCLaw/CivilCodeSecurity.lean`、`PRCLaw/ConflictsAndParadoxes.lean`、
  `PRCLaw/VerifiedRepair.lean`、`PRCLaw/ComparativeRegimes.lean`），依 **MIT License** 授权，完整版权声明见根目录 `NOTICE`。
- 本模块重构代码依仓库整体 **Apache-2.0** 协议发布，保留上游全部署名与 MIT 许可声明。
-/

namespace CnLaw.Semantics.MovableSecurityPriority

/-! ## 一、官方逐字条文 SHA-256 锚定 -/

def propSource (s : Sec) (path : List Nat) :=
  TextPosition.ofPath? Generated.corpusDigest? s path

/-- 校验《民法典》物权编、合同编及《担保制度解释》全部 15 处条文节点在仓内逐字语料中真实存在。 -/
theorem sources_exist :
    (propSource Generated.CivilCodeProperty.sec_403 [1]).isSome ∧
    (propSource Generated.CivilCodeProperty.sec_404 [1]).isSome ∧
    (propSource Generated.CivilCodeProperty.sec_409 [1]).isSome ∧
    (propSource Generated.CivilCodeProperty.sec_414 [1, 1]).isSome ∧
    (propSource Generated.CivilCodeProperty.sec_414 [1, 2]).isSome ∧
    (propSource Generated.CivilCodeProperty.sec_414 [1, 3]).isSome ∧
    (propSource Generated.CivilCodeProperty.sec_414 [2]).isSome ∧
    (propSource Generated.CivilCodeProperty.sec_415 [1]).isSome ∧
    (propSource Generated.CivilCodeProperty.sec_416 [1]).isSome ∧
    (propSource Generated.CivilCodeProperty.sec_429 [1]).isSome ∧
    (propSource Generated.CivilCodeProperty.sec_447 [1]).isSome ∧
    (propSource Generated.CivilCodeProperty.sec_456 [1]).isSome ∧
    (propSource Generated.CivilCodeContracts.sec_641 [2]).isSome ∧
    (propSource Generated.CivilCodeContracts.sec_745 [1]).isSome ∧
    (propSource Generated.CivilCodeSecurityInterp.sec_54 [1, 1]).isSome ∧
    (propSource Generated.CivilCodeSecurityInterp.sec_56 [1, 4]).isSome ∧
    (propSource Generated.CivilCodeSecurityInterp.sec_56 [1, 5]).isSome ∧
    (propSource Generated.CivilCodeSecurityInterp.sec_57 [1]).isSome ∧
    (propSource Generated.CivilCodeSecurityInterp.sec_57 [3]).isSome ∧
    (propSource Generated.CivilCodeSecurityInterp.sec_67 [1]).isSome := by
  decide

/-! ## 二、六类动产与功能担保本体、设立效力与价款超级优先权 -/

abbrev ClaimantId := Nat
abbrev Timestamp := Nat
abbrev AmountFen := Nat

/-- 《民法典》及《担保制度解释》认可的六类动产与功能性担保物权：
- `chattelMortgage`：普通动产抵押权（第 395、403 条）
- `floatingMortgage`：动产浮动抵押权（第 396、403、404 条）
- `retentionOfTitle`：所有权保留买卖出卖人担保权益（第 641 条、第 414 条第 2 款）
- `financialLease`：融资租赁出租人担保权益（第 745 条、第 414 条第 2 款）
- `chattelPledge`：动产质权（第 425、429 条）
- `possessoryLien`：留置权（第 447、456 条） -/
inductive SecurityKind where
  | chattelMortgage
  | floatingMortgage
  | retentionOfTitle
  | financialLease
  | chattelPledge
  | possessoryLien
  deriving DecidableEq, Repr

/-- 《民法典》第 416 条及《担保制度解释》第 57 条第 1 款规定的购置价款担保（PMSI）融资角色。 -/
inductive PMSIRole where
  | none
  | seller
  | lender
  | lessor
  deriving DecidableEq, Repr

/-- 属于《民法典》第 414 条第 2 款及《担保制度解释》第 54、67 条可登记非占有型动产担保。 -/
def isRegistrableKind : SecurityKind → Bool
  | .chattelMortgage  => true
  | .floatingMortgage => true
  | .retentionOfTitle => true
  | .financialLease   => true
  | .chattelPledge    => false
  | .possessoryLien   => false

/-- 同一特定动产上的一笔担保债权记录（本金单位为整数分）。 -/
structure SecurityClaim where
  id : ClaimantId
  label : String
  kind : SecurityKind
  principalFen : AmountFen
  contractTime : Timestamp
  regTime : Option Timestamp
  delivTime : Option Timestamp
  pmsiRole : PMSIRole
  collateralAcqTime : Timestamp
  deriving DecidableEq, Repr

/-- 主观知情关系：`env x y = true` 表示债权人/受让人 `x` 在取得权利时知道或者应当知道 `y` 在先未公示担保合同。 -/
abbrev EpistemicEnv := ClaimantId → ClaimantId → Bool

/-- 善意谓词：`x` 对 `y` 为善意当且仅当 `env x y = false`。 -/
def IsBonaFide (env : EpistemicEnv) (x y : ClaimantId) : Prop :=
  env x y = false

/-- 担保物权法定设立效力判定：可登记非占有担保自合同生效设立（第 403、641、745 条）；
动产质权自交付设立（第 429 条）；留置权以合法占有动产为前提（第 447 条）。 -/
def isValidSecurityBool (c : SecurityClaim) : Bool :=
  match c.kind with
  | .chattelMortgage | .floatingMortgage | .retentionOfTitle | .financialLease => true
  | .chattelPledge => c.delivTime.isSome
  | .possessoryLien => c.delivTime.isSome

def IsValidSecurity (c : SecurityClaim) : Prop :=
  isValidSecurityBool c = true

/-- 《民法典》第 416 条及《担保制度解释》第 57 条：标的物交付后 10 日内完成登记的价款超级优先权。
此处显式要求 `collateralAcqTime ≤ tReg ∧ tReg ≤ collateralAcqTime + 10`，交付前预登记另案处理。 -/
def isPerfectedPMSIBool (c : SecurityClaim) : Bool :=
  isRegistrableKind c.kind &&
  (c.pmsiRole != .none) &&
  match c.regTime with
  | some tReg => decide (c.collateralAcqTime ≤ tReg ∧ tReg ≤ c.collateralAcqTime + 10)
  | none      => false

def IsPerfectedPMSI (c : SecurityClaim) : Prop :=
  isPerfectedPMSIBool c = true

/-- 依法完成 10 日内登记的 PMSI 必然已有效设立。 -/
theorem perfectedPMSI_implies_valid (c : SecurityClaim) (h : isPerfectedPMSIBool c = true) :
    IsValidSecurity c := by
  unfold isPerfectedPMSIBool at h
  unfold IsValidSecurity isValidSecurityBool
  cases hk : c.kind <;> simp_all [isRegistrableKind]

/-- 公示时间戳：可登记担保取登记时间，占有型担保（质权/留置权）取交付/占有时间。 -/
def publicityTime (c : SecurityClaim) : Option Timestamp :=
  if isRegistrableKind c.kind then c.regTime else c.delivTime

/-! ## 三、第一阶段：物权追及与正常经营活动买受人涤除规则（第 403、404 条，解释第 54、56 条全部五项除外） -/

/-- 第三人买受/受让抵押动产的事实记录，完整覆盖《担保制度解释》第 56 条第 1 款全部五项除外情形。 -/
structure BuyerAcquisition where
  buyerId : ClaimantId
  acquiredTime : Timestamp
  inSellerOrdinaryBusiness : Bool  -- 第 404 条：出卖人正常经营活动中
  paidReasonablePrice : Bool       -- 第 404 条：已支付合理价款
  tookPossession : Bool            -- 第 404 条、解释第 54 条第 1 项：已取得抵押财产/占有
  excessiveQuantity : Bool         -- 解释第 56 条第 1 款第（一）项：数量明显超过一般买受人
  isProductionEquipment : Bool     -- 解释第 56 条第 1 款第（二）项：购买出卖人的生产设备
  forSecurityPurpose : Bool        -- 解释第 56 条第 1 款第（三）项：买卖合同目的在于担保
  controlRelationship : Bool       -- 解释第 56 条第 1 款第（四）项：买受人与出卖人存在直接或间接控制关系
  failedDutyToSearch : Bool        -- 解释第 56 条第 1 款第（五）项：应当查询抵押登记而未查询的其他情形
  deriving DecidableEq, Repr

/-- 合格正常经营活动买受人（BIOCB）：同时满足第 404 条三项积极要件且不触及解释第 56 条五项除外情形任一项。 -/
def isQualifiedBIOCB (b : BuyerAcquisition) : Bool :=
  b.inSellerOrdinaryBusiness &&
  b.paidReasonablePrice &&
  b.tookPossession &&
  !b.excessiveQuantity &&
  !b.isProductionEquipment &&
  !b.forSecurityPurpose &&
  !b.controlRelationship &&
  !b.failedDutyToSearch

/-- 动产担保负担在标的物转让给买受人 `b` 后是否存续（追及效力判定）。 -/
def encumbranceSurvivesTransfer (env : EpistemicEnv) (c : SecurityClaim) (b : BuyerAcquisition) : Bool :=
  if isRegistrableKind c.kind then
    if decide (c.contractTime ≤ b.acquiredTime) then
      if isQualifiedBIOCB b then
        false
      else if !b.tookPossession then
        true
      else
        match c.regTime with
        | some tReg =>
            if decide (tReg ≤ b.acquiredTime) then true else env b.buyerId c.id
        | none =>
            env b.buyerId c.id
    else
      false
  else
    match c.delivTime with
    | some tDeliv => decide (tDeliv ≤ b.acquiredTime)
    | none        => false

/-- 转让完成后方订立的担保合同不得溯及对抗在先受让人。 -/
theorem stage1_post_transfer_registrable_does_not_survive
    (env : EpistemicEnv) (c : SecurityClaim) (b : BuyerAcquisition)
    (hRegKind : isRegistrableKind c.kind = true)
    (hAfter : b.acquiredTime < c.contractTime) :
    encumbranceSurvivesTransfer env c b = false := by
  have hNotLe : ¬ (c.contractTime ≤ b.acquiredTime) := Nat.not_le_of_gt hAfter
  simp [encumbranceSurvivesTransfer, hRegKind, hNotLe]

/-- 第 404 条：合格正常经营活动买受人彻底涤除即使在先已登记的动产抵押权。 -/
theorem stage1_biocb_extinguishes_registered_mortgage
    (env : EpistemicEnv) (c : SecurityClaim) (b : BuyerAcquisition)
    (hRegKind : isRegistrableKind c.kind = true)
    (hBIOCB : isQualifiedBIOCB b = true) :
    encumbranceSurvivesTransfer env c b = false := by
  by_cases hLe : c.contractTime ≤ b.acquiredTime
  · simp [encumbranceSurvivesTransfer, hRegKind, hLe, hBIOCB]
  · simp [encumbranceSurvivesTransfer, hRegKind, hLe]

/-- 《担保制度解释》第 56 条第 1 款五项除外情形任一成立时，均不构成正常经营活动买受人。 -/
theorem stage1_spc56_any_exclusion_disqualifies_biocb (b : BuyerAcquisition)
    (hExcl : b.excessiveQuantity = true ∨ b.isProductionEquipment = true ∨
             b.forSecurityPurpose = true ∨ b.controlRelationship = true ∨
             b.failedDutyToSearch = true) :
    isQualifiedBIOCB b = false := by
  rcases hExcl with h | h | h | h | h <;> simp [isQualifiedBIOCB, h]

/-- 触发解释第 56 条任一除外情形且受让人已占有时，在先已登记抵押权对受让人继续存续。 -/
theorem stage1_spc56_exclusion_preserves_prior_registered_mortgage
    (env : EpistemicEnv) (c : SecurityClaim) (b : BuyerAcquisition)
    (hRegKind : isRegistrableKind c.kind = true)
    (hCreatedPrior : c.contractTime ≤ b.acquiredTime)
    (hExcl : b.excessiveQuantity = true ∨ b.isProductionEquipment = true ∨
             b.forSecurityPurpose = true ∨ b.controlRelationship = true ∨
             b.failedDutyToSearch = true)
    (hPoss : b.tookPossession = true)
    (tReg : Timestamp)
    (hReg : c.regTime = some tReg)
    (hPrior : tReg ≤ b.acquiredTime) :
    encumbranceSurvivesTransfer env c b = true := by
  have hNotBIOCB : isQualifiedBIOCB b = false :=
    stage1_spc56_any_exclusion_disqualifies_biocb b hExcl
  simp [encumbranceSurvivesTransfer, hRegKind, hCreatedPrior, hNotBIOCB, hPoss, hReg, hPrior]

/-! ## 四、逐条字面规则编码与五类结构性顺位病理 / 任意 k 环清算不可能性证明 -/

/-- 第 403 条字面主观对抗规则套用于竞存债权人时的关系：先设立未登记担保对抗后设立恶意债权人。 -/
def LiteralArt403Priority (env : EpistemicEnv) (c1 c2 : SecurityClaim) : Prop :=
  isRegistrableKind c1.kind = true ∧
  c1.regTime = none ∧
  c1.contractTime < c2.contractTime ∧
  env c2.id c1.id = true

/-- 第 414 条第 1 款第（一）（二）项及第 2 款：可登记担保间纯客观登记优序规则。 -/
def Art414StrictPriority (c1 c2 : SecurityClaim) : Prop :=
  isRegistrableKind c1.kind = true ∧
  isRegistrableKind c2.kind = true ∧
  ((∃ t1 t2, c1.regTime = some t1 ∧ c2.regTime = some t2 ∧ t1 < t2) ∨
   (c1.regTime.isSome = true ∧ c2.regTime = none))

/-- 第 415 条字面时间顺位：按登记时间与交付时间先后排序。 -/
def Art415LiteralTimePriority (c1 c2 : SecurityClaim) : Prop :=
  ((isRegistrableKind c1.kind = true ∧ c2.kind = .chattelPledge ∧
    ∃ tReg tDeliv, c1.regTime = some tReg ∧ c2.delivTime = some tDeliv ∧ tReg < tDeliv) ∨
   (c1.kind = .chattelPledge ∧ isRegistrableKind c2.kind = true ∧
    ∃ tDeliv tReg, c1.delivTime = some tDeliv ∧ c2.regTime = some tReg ∧ tDeliv < tReg))

/-- 第 416 条字面规则：未限制同为 PMSI 时的超级优先权。 -/
def Art416LiteralPriority (c1 c2 : SecurityClaim) : Prop :=
  c1.id ≠ c2.id ∧
  IsPerfectedPMSI c1 ∧
  IsValidSecurity c2 ∧
  c2.kind ≠ .possessoryLien

/-- 假设性主观善意修正方案（已登记者仅对善意情形胜过在先未登记者）。 -/
def SubjectiveMortgagePriority (env : EpistemicEnv) (c1 c2 : SecurityClaim) : Prop :=
  isRegistrableKind c1.kind = true ∧
  isRegistrableKind c2.kind = true ∧
  ((∃ t1 t2, c1.regTime = some t1 ∧ c2.regTime = some t2 ∧ t1 < t2) ∨
   (c1.regTime.isSome = true ∧ c2.regTime = none ∧ env c1.id c2.id = false) ∨
   (c1.regTime = none ∧ c2.regTime.isSome = true ∧ c1.contractTime < c2.contractTime ∧
     env c2.id c1.id = true))

def witnessA_unreg : SecurityClaim :=
  ⟨1, "A (Unregistered Chattel Mortgage, t=1)", .chattelMortgage, 10_000, 1, none, none, .none, 0⟩

def witnessB_reg_malafide : SecurityClaim :=
  ⟨2, "B (Mala Fide Registered Mortgage, t_reg=2)", .chattelMortgage, 10_000, 2, some 2, none, .none, 0⟩

def witnessC_reg_bonafide : SecurityClaim :=
  ⟨3, "C (Bona Fide Registered Mortgage, t_reg=3)", .chattelMortgage, 10_000, 3, some 3, none, .none, 0⟩

def witnessP_pledge_malafide : SecurityClaim :=
  ⟨2, "P (Mala Fide Chattel Pledge, t_deliv=2)", .chattelPledge, 10_000, 2, none, some 2, .none, 0⟩

def envBKnowsA : EpistemicEnv :=
  fun x y => if x == 2 && y == 1 then true else false

/-- 病理 I：字面第 403 条赋予 `A ≻ B`，客观第 414 条第 1 款第（二）项赋予 `B ≻ A`，二者无任何非对称并集。 -/
theorem pathology1_art403_art414_contradiction :
    LiteralArt403Priority envBKnowsA witnessA_unreg witnessB_reg_malafide ∧
    Art414StrictPriority witnessB_reg_malafide witnessA_unreg := by
  constructor
  · simp [LiteralArt403Priority, isRegistrableKind, witnessA_unreg, witnessB_reg_malafide, envBKnowsA]
  · simp [Art414StrictPriority, isRegistrableKind, witnessA_unreg, witnessB_reg_malafide]

theorem no_asymmetric_union_art403_art414
    (R : SecurityClaim → SecurityClaim → Prop)
    (hAsymm : ∀ x y, R x y → ¬ R y x)
    (h403 : ∀ x y, LiteralArt403Priority envBKnowsA x y → R x y)
    (h414 : ∀ x y, Art414StrictPriority x y → R x y) :
    False := by
  have ⟨p1, p2⟩ := pathology1_art403_art414_contradiction
  exact hAsymm _ _ (h403 _ _ p1) (h414 _ _ p2)

/-- 病理 II：主观善意登记方案诱发严格三方循环顺位 `A ≻ B ≻ C ≻ A`（Condorcet–Gilmore 循环）。 -/
theorem pathology2_subjective_mortgage_3cycle :
    SubjectiveMortgagePriority envBKnowsA witnessA_unreg witnessB_reg_malafide ∧
    SubjectiveMortgagePriority envBKnowsA witnessB_reg_malafide witnessC_reg_bonafide ∧
    SubjectiveMortgagePriority envBKnowsA witnessC_reg_bonafide witnessA_unreg := by
  refine ⟨?_, ?_, ?_⟩
  · simp [SubjectiveMortgagePriority, isRegistrableKind, witnessA_unreg, witnessB_reg_malafide, envBKnowsA]
  · refine ⟨rfl, rfl, Or.inl ⟨2, 3, rfl, rfl, by decide⟩⟩
  · simp [SubjectiveMortgagePriority, isRegistrableKind, witnessC_reg_bonafide, witnessA_unreg, envBKnowsA]

/-- 病理 III-a：第 415 条字面对“未登记动产抵押 vs. 已交付动产质权”存在定义域空白。 -/
theorem pathology3a_art415_unregistered_mortgage_gap :
    ¬ Art415LiteralTimePriority witnessA_unreg witnessP_pledge_malafide ∧
    ¬ Art415LiteralTimePriority witnessP_pledge_malafide witnessA_unreg := by
  constructor <;> simp [Art415LiteralTimePriority, isRegistrableKind, witnessA_unreg, witnessP_pledge_malafide]

/-- 病理 III-b：若令未登记抵押对抗恶意后设质权，将形成跨担保三方顺位循环 `A ≻ P ≻ C ≻ A`。 -/
theorem pathology3b_cross_security_pledge_3cycle :
    LiteralArt403Priority envBKnowsA witnessA_unreg witnessP_pledge_malafide ∧
    Art415LiteralTimePriority witnessP_pledge_malafide witnessC_reg_bonafide ∧
    Art414StrictPriority witnessC_reg_bonafide witnessA_unreg := by
  refine ⟨?_, ?_, ?_⟩
  · simp [LiteralArt403Priority, isRegistrableKind, witnessA_unreg, witnessP_pledge_malafide, envBKnowsA]
  · right
    exact ⟨rfl, rfl, 2, 3, rfl, rfl, by decide⟩
  · simp [Art414StrictPriority, isRegistrableKind, witnessC_reg_bonafide, witnessA_unreg]

/-- 病理 III-c（第 415 条无环闭包必要性定理）：任何忠实扩展第 414 条与第 415 条的严格偏序 `R`
（反自反且传递）都绝不能将任何未登记可登记担保排在任何有效交付的动产质权之前。 -/
theorem art415_acyclic_closure_forbids_unreg_over_pledge
    (R : SecurityClaim → SecurityClaim → Prop)
    (hIrrefl : ∀ x, ¬ R x x)
    (hTrans : ∀ x y z, R x y → R y z → R x z)
    (h414 : ∀ x y, Art414StrictPriority x y → R x y)
    (h415 : ∀ x y, Art415LiteralTimePriority x y → R x y)
    (mUnreg p : SecurityClaim)
    (hMKind : isRegistrableKind mUnreg.kind = true)
    (hMUnreg : mUnreg.regTime = none)
    (hPKind : p.kind = .chattelPledge)
    (tDeliv : Timestamp)
    (hPDeliv : p.delivTime = some tDeliv) :
    ¬ R mUnreg p := by
  intro hMuP
  let mFuture : SecurityClaim :=
    ⟨mUnreg.id + p.id + 1, "Future Registered Mortgage", .chattelMortgage, 100,
      tDeliv + 1, some (tDeliv + 1), none, .none, 0⟩
  have hPMf : R p mFuture := by
    apply h415
    right
    exact ⟨hPKind, rfl, tDeliv, tDeliv + 1, hPDeliv, rfl, Nat.lt_succ_self tDeliv⟩
  have hMfMu : R mFuture mUnreg := by
    apply h414
    refine ⟨rfl, hMKind, Or.inr ⟨rfl, hMUnreg⟩⟩
  exact hIrrefl mUnreg (hTrans _ _ _ (hTrans _ _ _ hMuP hPMf) hMfMu)

def witnessL_lenderPMSI : SecurityClaim :=
  ⟨10, "Bank L (Lender PMSI, t_reg=13)", .chattelMortgage, 4_000, 10, some 13, none, .lender, 10⟩

def witnessS_sellerPMSI : SecurityClaim :=
  ⟨11, "Seller S (Seller PMSI, t_reg=16)", .retentionOfTitle, 6_000, 10, some 16, none, .seller, 10⟩

def witnessP_gracePledge : SecurityClaim :=
  ⟨12, "P_grace (Pledge delivered at t=12 during 10-day window)", .chattelPledge, 5_000, 12, none, some 12, .none, 10⟩

/-- 病理 IV-a：字面第 416 条在双 PMSI 竞存时互称优先、违反非对称性（证成解释第 57 条第 3 款之结构必要性）。 -/
theorem pathology4a_dual_pmsi_mutual_priority :
    Art416LiteralPriority witnessL_lenderPMSI witnessS_sellerPMSI ∧
    Art416LiteralPriority witnessS_sellerPMSI witnessL_lenderPMSI := by
  constructor <;>
    simp [Art416LiteralPriority, IsPerfectedPMSI, isPerfectedPMSIBool, isRegistrableKind,
          IsValidSecurity, isValidSecurityBool, witnessL_lenderPMSI, witnessS_sellerPMSI]

/-- 病理 IV-b：买受人受领后 10 日宽限期内设立交付质权时，字面第 415 条（`12 < 16`）与第 416 条直接冲突，
证明必须依特别法优于一般法对第 415 条作非 PMSI 分层限定。 -/
theorem pathology4b_art415_art416_pmsi_pledge_conflict :
    Art415LiteralTimePriority witnessP_gracePledge witnessS_sellerPMSI ∧
    Art416LiteralPriority witnessS_sellerPMSI witnessP_gracePledge := by
  constructor
  · right
    exact ⟨rfl, rfl, 12, 16, rfl, rfl, by decide⟩
  · simp [Art416LiteralPriority, IsPerfectedPMSI, isPerfectedPMSIBool, isRegistrableKind,
          IsValidSecurity, isValidSecurityBool, witnessS_sellerPMSI, witnessP_gracePledge]

/-- 病理 V：登记与交付处于同粒度时间戳（`t = 5`）时，第 415 条字面严格不等式均不触发。 -/
theorem pathology5_simultaneous_timestamp_gap :
    let m : SecurityClaim := ⟨20, "Mortgage t=5", .chattelMortgage, 10_000, 5, some 5, none, .none, 0⟩
    let p : SecurityClaim := ⟨21, "Pledge t=5", .chattelPledge, 10_000, 5, none, some 5, .none, 0⟩
    ¬ Art415LiteralTimePriority m p ∧ ¬ Art415LiteralTimePriority p m := by
  dsimp
  constructor <;> simp [Art415LiteralTimePriority, isRegistrableKind]

/-! ### 任意长度 `k ≥ 1` 顺位环下的整数分清算不可能性定理 -/

def sumCycle (k : Nat) (f : Nat → Nat) : Nat :=
  match k with
  | 0 => 0
  | m + 1 => sumCycle m f + f m

private theorem sumCycle_eq_of_forall_eq (k : Nat) (f g : Nat → Nat)
    (hEq : ∀ i, i < k → f i = g i) :
    sumCycle k f = sumCycle k g := by
  induction k with
  | zero => rfl
  | succ m ih =>
      simp [sumCycle]
      have h1 := ih (fun i hi => hEq i (Nat.lt_succ_of_lt hi))
      have h2 := hEq m (Nat.lt_succ_self m)
      omega

private theorem exists_pos_of_sumCycle_pos (k : Nat) (p : Nat → Nat)
    (hPos : 0 < sumCycle k p) :
    ∃ i, i < k ∧ 0 < p i := by
  induction k with
  | zero => simp [sumCycle] at hPos
  | succ m ih =>
      simp [sumCycle] at hPos
      by_cases hpm : 0 < p m
      · exact ⟨m, Nat.lt_succ_self m, hpm⟩
      · have hSumM : 0 < sumCycle m p := by omega
        rcases ih hSumM with ⟨i, hi, hpi⟩
        exact ⟨i, Nat.lt_succ_of_lt hi, hpi⟩

def nextInCycle (k i : Nat) : Nat :=
  if i + 1 < k then i + 1 else 0

def prevInCycle (k i : Nat) : Nat :=
  match i with
  | 0 => k - 1
  | j + 1 => j

private theorem prevInCycle_lt {k i : Nat} (hk : 0 < k) (hi : i < k) :
    prevInCycle k i < k := by
  cases i <;> simp [prevInCycle] <;> omega

private theorem next_of_prevInCycle {k i : Nat} (hk : 0 < k) (hi : i < k) :
    nextInCycle k (prevInCycle k i) = i := by
  cases i with
  | zero => dsimp [prevInCycle, nextInCycle]; split <;> omega
  | succ j => dsimp [prevInCycle, nextInCycle]; split <;> omega

private def iterPrev (k start s : Nat) : Nat :=
  match s with
  | 0 => start
  | m + 1 => prevInCycle k (iterPrev k start m)

private theorem iterPrev_lt {k start : Nat} (hk : 0 < k) (hStart : start < k) (s : Nat) :
    iterPrev k start s < k := by
  induction s with
  | zero => exact hStart
  | succ _ ih => exact prevInCycle_lt hk ih

private theorem k_cycle_backward_propagation
    {k : Nat} (hk : 0 < k) (d p : Nat → Nat)
    (hdPos : ∀ i, i < k → 0 < d i)
    (hSeniorFirst : ∀ i, i < k → 0 < p (nextInCycle k i) → p i = d i)
    {start : Nat} (hStart : start < k) (hpStart : 0 < p start) :
    ∀ s, 0 < p (iterPrev k start s) ∧
      p (prevInCycle k (iterPrev k start s)) = d (prevInCycle k (iterPrev k start s)) := by
  intro s
  induction s with
  | zero =>
      simp only [iterPrev]
      have hPrevLt := prevInCycle_lt hk hStart
      have hNext := next_of_prevInCycle hk hStart
      have hFull : p (prevInCycle k start) = d (prevInCycle k start) := by
        apply hSeniorFirst _ hPrevLt
        rw [hNext]
        exact hpStart
      exact ⟨hpStart, hFull⟩
  | succ m ih =>
      rcases ih with ⟨_, hFullPrev⟩
      have hCur : iterPrev k start (m + 1) = prevInCycle k (iterPrev k start m) := rfl
      have hCurLt := iterPrev_lt hk hStart (m + 1)
      have hCurPos : 0 < p (iterPrev k start (m + 1)) := by
        rw [hCur, hFullPrev]
        exact hdPos _ hCurLt
      have hPrev2Lt := prevInCycle_lt hk hCurLt
      have hNext2 := next_of_prevInCycle hk hCurLt
      have hFull2 : p (prevInCycle k (iterPrev k start (m + 1))) =
          d (prevInCycle k (iterPrev k start (m + 1))) := by
        apply hSeniorFirst _ hPrev2Lt
        rw [hNext2]
        exact hCurPos
      exact ⟨hCurPos, hFull2⟩

private theorem iterPrev_surjective {k start j : Nat} (hk : 0 < k) (hStart : start < k) (hj : j < k) :
    ∃ s, prevInCycle k (iterPrev k start s) = j := by
  have hSub : ∀ x, x < k → ∀ t, t ≤ x → iterPrev k x t = x - t := by
    intro x _ t
    induction t with
    | zero => intro _; simp [iterPrev]
    | succ m ih =>
        intro hm
        have hEq := ih (by omega)
        simp only [iterPrev, hEq]
        cases hxm : x - m with
        | zero => omega
        | succ u => dsimp [prevInCycle]; omega
  by_cases hLe : j < start
  · refine ⟨start - 1 - j, ?_⟩
    rw [hSub start hStart (start - 1 - j) (by omega)]
    have hDiff : start - (start - 1 - j) = j + 1 := by omega
    rw [hDiff]
    rfl
  · by_cases hTop : j = k - 1
    · refine ⟨start, ?_⟩
      rw [hSub start hStart start (Nat.le_refl start)]
      simp [prevInCycle, hTop]
    · have hStepToTop : iterPrev k start (start + 1) = k - 1 := by
        simp only [iterPrev]
        rw [hSub start hStart start (Nat.le_refl start)]
        simp [prevInCycle]
      have hAdd : ∀ s1 s2, iterPrev k start (s1 + s2) = iterPrev k (iterPrev k start s1) s2 := by
        intro s1 s2
        induction s2 with
        | zero => simp [iterPrev]
        | succ m ih =>
            have : s1 + (m + 1) = (s1 + m) + 1 := by omega
            rw [this]
            simp [iterPrev, ih]
      let remSteps := (k - 1) - 1 - j
      refine ⟨(start + 1) + remSteps, ?_⟩
      rw [hAdd (start + 1) remSteps, hStepToTop]
      rw [hSub (k - 1) (by omega) remSteps (by omega)]
      have hDiff2 : (k - 1) - remSteps = j + 1 := by omega
      rw [hDiff2]
      rfl

/-- 任意 k-环清算分配不可能性定理（`k ≥ 1`）：对任意正本金债权 `d(0),...,d(k-1) > 0` 与稀缺正变价池
`0 < V < ∑ d(i)`，不存在任何整数分分配方案 `p` 同时满足预算守恒与环上先顺位足额清偿原则。 -/
theorem k_cycle_waterfall_impossibility
    (k : Nat) (hk : 0 < k)
    (d p : Nat → Nat) (V : Nat)
    (hdPos : ∀ i, i < k → 0 < d i)
    (hVpos : 0 < V)
    (hVscarce : V < sumCycle k d)
    (hBudget : sumCycle k p = V)
    (hSeniorFirst : ∀ i, i < k → 0 < p (nextInCycle k i) → p i = d i) :
    False := by
  have hSumPos : 0 < sumCycle k p := by omega
  rcases exists_pos_of_sumCycle_pos k p hSumPos with ⟨start, hStart, hpStart⟩
  have hAllFull : ∀ j, j < k → p j = d j := by
    intro j hj
    rcases iterPrev_surjective hk hStart hj with ⟨s, hs⟩
    have hProp := (k_cycle_backward_propagation hk d p hdPos hSeniorFirst hStart hpStart s).2
    rw [hs] at hProp
    exact hProp
  have hSumEq := sumCycle_eq_of_forall_eq k p d hAllFull
  omega

/-- 三方循环顺位下的稀缺分配不可能性推论（`k = 3` 特例）。 -/
theorem cycle3_waterfall_impossibility
    (d1 d2 d3 V p1 p2 p3 : Nat)
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3)
    (hVpos : 0 < V)
    (hVscarce : V < d1 + d2 + d3)
    (hBudget : p1 + p2 + p3 = V)
    (hPrio12 : 0 < p2 → p1 = d1)
    (hPrio23 : 0 < p3 → p2 = d2)
    (hPrio31 : 0 < p1 → p3 = d3) :
    False := by
  let d : Nat → Nat := fun i => if i == 0 then d1 else if i == 1 then d2 else d3
  let p : Nat → Nat := fun i => if i == 0 then p1 else if i == 1 then p2 else p3
  have hSumD : sumCycle 3 d = d1 + d2 + d3 := by simp [sumCycle, d]
  have hSumP : sumCycle 3 p = p1 + p2 + p3 := by simp [sumCycle, p]
  apply k_cycle_waterfall_impossibility 3 (by decide) d p V
  · intro i hi
    match i with
    | 0 => simp [d]; exact hd1
    | 1 => simp [d]; exact hd2
    | 2 => simp [d]; exact hd3
    | _ + 3 => omega
  · exact hVpos
  · rw [hSumD]; exact hVscarce
  · rw [hSumP]; exact hBudget
  · intro i hi
    match i with
    | 0 => simp [nextInCycle, p, d]; exact hPrio12
    | 1 => simp [nextInCycle, p, d]; exact hPrio23
    | 2 => simp [nextInCycle, p, d]; exact hPrio31
    | _ + 3 => omega

/-! ## 五、第二阶段：三阶分离分层字典序顺位代数（3S-SLPA）与法条忠实度证明 -/

/-- 双 PMSI 竞存排序策略：`.timeOrder` 对应《担保制度解释》第 57 条第 3 款现行登记时间先后；
`.sellerFirst` 对应比较法（UCC § 9-324(g)(1)）出卖人优先于贷款人政策对照。 -/
inductive PMSITiePolicy where
  | timeOrder
  | sellerFirst
  deriving DecidableEq, Repr

abbrev RankKey := Nat × Nat × Nat

/-- 将每笔担保债权映射至 `ℕ³` 字典序顺位键：
- 第 0 层 `(0, 0, 0)`：有效占有留置权（第 447、456 条）
- 第 1 层 `(1, sub, tReg)`：交付后 10 日内登记之 PMSI（第 416 条、解释第 57 条）
- 第 2 层 `(2, 0, tPub)`：已公示非 PMSI 担保（第 414(1)(1)-(2)、415、429 条）
- 第 3 层 `(3, 0, 0)`：有效未登记可登记担保（第 403、414(1)(3) 条）
- 第 4 层 `(4, 0, 0)`：未有效设立之无效主张（如未交付质权，依法不得参与优先受偿）。 -/
def rankKey (policy : PMSITiePolicy) (c : SecurityClaim) : RankKey :=
  if !isValidSecurityBool c then
    (4, 0, 0)
  else if c.kind == .possessoryLien then
    (0, 0, 0)
  else if isPerfectedPMSIBool c then
    let tReg := c.regTime.getD 0
    let sub := match policy with
      | .timeOrder => 0
      | .sellerFirst =>
          match c.pmsiRole with
          | .seller | .lessor => 0
          | _ => 1
    (1, sub, tReg)
  else
    match publicityTime c with
    | some tPub => (2, 0, tPub)
    | none      => (3, 0, 0)

def RankKeyLt (k1 k2 : RankKey) : Prop :=
  k1.1 < k2.1 ∨
  (k1.1 = k2.1 ∧ k1.2.1 < k2.2.1) ∨
  (k1.1 = k2.1 ∧ k1.2.1 = k2.2.1 ∧ k1.2.2 < k2.2.2)

def SLPAPriority (policy : PMSITiePolicy) (c1 c2 : SecurityClaim) : Prop :=
  RankKeyLt (rankKey policy c1) (rankKey policy c2)

def SLPAProRataEquiv (policy : PMSITiePolicy) (c1 c2 : SecurityClaim) : Prop :=
  rankKey policy c1 = rankKey policy c2

theorem slpa_irrefl (policy : PMSITiePolicy) (c : SecurityClaim) :
    ¬ SLPAPriority policy c c := by
  unfold SLPAPriority RankKeyLt; omega

theorem slpa_asymm (policy : PMSITiePolicy) {a b : SecurityClaim}
    (hab : SLPAPriority policy a b) : ¬ SLPAPriority policy b a := by
  unfold SLPAPriority RankKeyLt at hab ⊢; omega

theorem slpa_trans (policy : PMSITiePolicy) {a b c : SecurityClaim}
    (hab : SLPAPriority policy a b) (hbc : SLPAPriority policy b c) :
    SLPAPriority policy a c := by
  unfold SLPAPriority RankKeyLt at hab hbc ⊢; omega

inductive PriorityPath (policy : PMSITiePolicy) : SecurityClaim → SecurityClaim → Prop where
  | single {a b} : SLPAPriority policy a b → PriorityPath policy a b
  | step {a b c} : SLPAPriority policy a b → PriorityPath policy b c → PriorityPath policy a c

private theorem priorityPath_implies_slpa (policy : PMSITiePolicy) {a b : SecurityClaim}
    (hp : PriorityPath policy a b) : SLPAPriority policy a b := by
  induction hp with
  | single h => exact h
  | step hab _ ih => exact slpa_trans policy hab ih

/-- 3S-SLPA 彻底消除任意长度 `k ≥ 1` 顺位环。 -/
theorem slpa_no_k_cycle (policy : PMSITiePolicy) (a : SecurityClaim) :
    ¬ PriorityPath policy a a := by
  intro hp
  exact slpa_irrefl policy a (priorityPath_implies_slpa policy hp)

/-- 3S-SLPA 满足全域三分律（严格弱序完备性）。 -/
theorem slpa_trichotomy (policy : PMSITiePolicy) (a b : SecurityClaim) :
    SLPAPriority policy a b ∨ SLPAProRataEquiv policy a b ∨ SLPAPriority policy b a := by
  unfold SLPAPriority SLPAProRataEquiv RankKeyLt
  rcases rankKey policy a with ⟨a1, a2, a3⟩
  rcases rankKey policy b with ⟨b1, b2, b3⟩
  by_cases h1 : a1 < b1
  · exact Or.inl (Or.inl h1)
  · by_cases h1' : b1 < a1
    · exact Or.inr (Or.inr (Or.inl h1'))
    · have he1 : a1 = b1 := by omega
      by_cases h2 : a2 < b2
      · exact Or.inl (Or.inr (Or.inl ⟨he1, h2⟩))
      · by_cases h2' : b2 < a2
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨he1.symm, h2'⟩)))
        · have he2 : a2 = b2 := by omega
          by_cases h3 : a3 < b3
          · exact Or.inl (Or.inr (Or.inr ⟨he1, he2, h3⟩))
          · by_cases h3' : b3 < a3
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨he1.symm, he2.symm, h3'⟩)))
            · have he3 : a3 = b3 := by omega
              exact Or.inr (Or.inl (by simp [he1, he2, he3]))

private theorem registrable_is_valid (c : SecurityClaim) (hReg : isRegistrableKind c.kind = true) :
    isValidSecurityBool c = true := by
  cases hk : c.kind <;> simp_all [isRegistrableKind, isValidSecurityBool]

/-- 有效设立的担保物权恒严格优先于未有效设立（如未交付质权）的主张。 -/
theorem slpa_valid_outranks_invalid (policy : PMSITiePolicy) (cValid cInvalid : SecurityClaim)
    (hValid : IsValidSecurity cValid)
    (hInvalid : isValidSecurityBool cInvalid = false) :
    SLPAPriority policy cValid cInvalid := by
  unfold IsValidSecurity at hValid
  have hLt : (rankKey policy cValid).1 < 4 := by
    unfold rankKey
    simp [hValid]
    split
    · simp
    · split
      · simp
      · cases publicityTime cValid <;> simp
  have hInv : (rankKey policy cInvalid).1 = 4 := by
    unfold rankKey; simp [hInvalid]
  unfold SLPAPriority RankKeyLt
  left; omega

/-- 忠实于第 456 条：有效留置权绝对优先于任何非留置权担保。 -/
theorem slpa_fidelity_art456 (policy : PMSITiePolicy) (lien other : SecurityClaim)
    (hLien : lien.kind = .possessoryLien)
    (hLienValid : IsValidSecurity lien)
    (hOther : other.kind ≠ .possessoryLien) :
    SLPAPriority policy lien other := by
  unfold IsValidSecurity at hLienValid
  have hLKey : rankKey policy lien = (0, 0, 0) := by
    unfold rankKey; simp [hLienValid, hLien]
  have hOTier : 0 < (rankKey policy other).1 := by
    unfold rankKey
    cases isValidSecurityBool other
    · simp
    · simp [hOther]
      split
      · simp
      · cases publicityTime other <;> simp
  unfold SLPAPriority RankKeyLt
  rw [hLKey]
  left; exact hOTier

/-- 忠实于第 416 条及解释第 57 条：10 日内登记 PMSI 严格优先于除留置权与同类 PMSI 外的一切担保（含宽限期内介入质权）。 -/
theorem slpa_fidelity_art416 (policy : PMSITiePolicy) (pmsi other : SecurityClaim)
    (hPmsiNotLien : pmsi.kind ≠ .possessoryLien)
    (hPmsi : isPerfectedPMSIBool pmsi = true)
    (hOtherNotLien : other.kind ≠ .possessoryLien)
    (hOtherNotPmsi : isPerfectedPMSIBool other = false) :
    SLPAPriority policy pmsi other := by
  have hPV : isValidSecurityBool pmsi = true := perfectedPMSI_implies_valid pmsi hPmsi
  have hPTier : (rankKey policy pmsi).1 = 1 := by
    unfold rankKey; simp [hPV, hPmsiNotLien, hPmsi]
  have hOTier : 1 < (rankKey policy other).1 := by
    unfold rankKey
    cases isValidSecurityBool other
    · simp
    · simp [hOtherNotLien, hOtherNotPmsi]
      cases publicityTime other <;> simp
  unfold SLPAPriority RankKeyLt
  left; omega

/-- 忠实于第 414 条第 1 款第（一）项：非 PMSI 的两笔已登记可登记担保按登记时间先后受偿。 -/
theorem slpa_fidelity_art414_reg_time (policy : PMSITiePolicy) (m1 m2 : SecurityClaim)
    (hK1 : isRegistrableKind m1.kind = true)
    (hK2 : isRegistrableKind m2.kind = true)
    (hNP1 : isPerfectedPMSIBool m1 = false)
    (hNP2 : isPerfectedPMSIBool m2 = false)
    (t1 t2 : Timestamp)
    (hR1 : m1.regTime = some t1)
    (hR2 : m2.regTime = some t2)
    (hLt : t1 < t2) :
    SLPAPriority policy m1 m2 := by
  have hV1 := registrable_is_valid m1 hK1
  have hV2 := registrable_is_valid m2 hK2
  have hNL1 : m1.kind ≠ .possessoryLien := by intro hc; rw [hc] at hK1; simp [isRegistrableKind] at hK1
  have hNL2 : m2.kind ≠ .possessoryLien := by intro hc; rw [hc] at hK2; simp [isRegistrableKind] at hK2
  unfold SLPAPriority RankKeyLt rankKey publicityTime
  simp [hV1, hV2, hNL1, hNL2, hNP1, hNP2, hK1, hK2, hR1, hR2, hLt]

/-- 忠实于第 414 条第 1 款第（二）项：已登记可登记担保恒严格优先于未登记担保。 -/
theorem slpa_fidelity_art414_reg_over_unreg (policy : PMSITiePolicy) (mReg mUnreg : SecurityClaim)
    (hK1 : isRegistrableKind mReg.kind = true)
    (hK2 : isRegistrableKind mUnreg.kind = true)
    (tReg : Timestamp)
    (hR1 : mReg.regTime = some tReg)
    (hR2 : mUnreg.regTime = none) :
    SLPAPriority policy mReg mUnreg := by
  have hV1 := registrable_is_valid mReg hK1
  have hV2 := registrable_is_valid mUnreg hK2
  have hNL1 : mReg.kind ≠ .possessoryLien := by intro hc; rw [hc] at hK1; simp [isRegistrableKind] at hK1
  have hNL2 : mUnreg.kind ≠ .possessoryLien := by intro hc; rw [hc] at hK2; simp [isRegistrableKind] at hK2
  have hNP2 : isPerfectedPMSIBool mUnreg = false := by simp [isPerfectedPMSIBool, hR2]
  have hT1 : (rankKey policy mReg).1 ≤ 2 := by
    unfold rankKey publicityTime
    simp [hV1, hNL1, hK1, hR1]
    split <;> simp
  have hT2 : (rankKey policy mUnreg).1 = 3 := by
    unfold rankKey publicityTime
    simp [hV2, hNL2, hNP2, hK2, hR2]
  unfold SLPAPriority RankKeyLt
  left; omega

/-- 忠实于第 414 条第 1 款第（三）项：两笔均未登记的可登记担保落入同一比例受偿等价类。 -/
theorem slpa_fidelity_art414_unreg_prorata (policy : PMSITiePolicy) (u1 u2 : SecurityClaim)
    (hK1 : isRegistrableKind u1.kind = true)
    (hK2 : isRegistrableKind u2.kind = true)
    (hR1 : u1.regTime = none)
    (hR2 : u2.regTime = none) :
    SLPAProRataEquiv policy u1 u2 := by
  have hV1 := registrable_is_valid u1 hK1
  have hV2 := registrable_is_valid u2 hK2
  have hNL1 : u1.kind ≠ .possessoryLien := by intro hc; rw [hc] at hK1; simp [isRegistrableKind] at hK1
  have hNL2 : u2.kind ≠ .possessoryLien := by intro hc; rw [hc] at hK2; simp [isRegistrableKind] at hK2
  have hNP1 : isPerfectedPMSIBool u1 = false := by simp [isPerfectedPMSIBool, hR1]
  have hNP2 : isPerfectedPMSIBool u2 = false := by simp [isPerfectedPMSIBool, hR2]
  unfold SLPAProRataEquiv rankKey publicityTime
  simp [hV1, hV2, hNL1, hNL2, hNP1, hNP2, hK1, hK2, hR1, hR2]

/-- 忠实于第 415 条并消除病理 III 空白：已交付质权恒严格优先于未登记动产抵押权。 -/
theorem slpa_fidelity_art415_pledge_over_unreg (policy : PMSITiePolicy) (p mUnreg : SecurityClaim)
    (hPK : p.kind = .chattelPledge)
    (tDeliv : Timestamp)
    (hPD : p.delivTime = some tDeliv)
    (hMK : isRegistrableKind mUnreg.kind = true)
    (hMU : mUnreg.regTime = none) :
    SLPAPriority policy p mUnreg := by
  have hV1 : isValidSecurityBool p = true := by simp [isValidSecurityBool, hPK, hPD]
  have hV2 := registrable_is_valid mUnreg hMK
  have hNL2 : mUnreg.kind ≠ .possessoryLien := by intro hc; rw [hc] at hMK; simp [isRegistrableKind] at hMK
  have hCR : isRegistrableKind .chattelPledge = false := rfl
  have hNP1 : isPerfectedPMSIBool p = false := by simp [isPerfectedPMSIBool, hPK, hCR]
  have hNP2 : isPerfectedPMSIBool mUnreg = false := by simp [isPerfectedPMSIBool, hMU]
  unfold SLPAPriority RankKeyLt rankKey publicityTime
  simp [hV1, hV2, hNL2, hPK, hCR, hNP1, hNP2, hPD, hMK, hMU]

/-- 依《担保制度解释》第 57 条第 3 款解决双 PMSI 竞存（按登记时间先后）。 -/
theorem slpa_resolves_dual_pmsi_timeOrder (p1 p2 : SecurityClaim)
    (hNL1 : p1.kind ≠ .possessoryLien)
    (hNL2 : p2.kind ≠ .possessoryLien)
    (hP1 : isPerfectedPMSIBool p1 = true)
    (hP2 : isPerfectedPMSIBool p2 = true)
    (t1 t2 : Timestamp)
    (hR1 : p1.regTime = some t1)
    (hR2 : p2.regTime = some t2)
    (hLt : t1 < t2) :
    SLPAPriority .timeOrder p1 p2 := by
  have hV1 : isValidSecurityBool p1 = true := perfectedPMSI_implies_valid p1 hP1
  have hV2 : isValidSecurityBool p2 = true := perfectedPMSI_implies_valid p2 hP2
  unfold SLPAPriority RankKeyLt rankKey
  simp [hV1, hV2, hNL1, hNL2, hP1, hP2, hR1, hR2, hLt]

/-! ## 六、第三阶段：《民法典》第 409 条第 1 款多债权人顺位让与算子与非不利影响不变量 -/

/-- 清算分配明细行（整数分）。 -/
structure PayoutRow where
  claimId : ClaimantId
  key : RankKey
  principalFen : Nat
  payoutFen : Nat
  deriving DecidableEq, Repr

def sumPayouts : List PayoutRow → Nat
  | [] => 0
  | r :: rs => r.payoutFen + sumPayouts rs

/-- 朴素局部翻转顺位（仅将 `c1 ≻ c3` 改为 `c3 ≻ c1` 而不调整份额）会在存在中间顺位 `c2` 时诱发三方循环。 -/
def NaiveSubordFlip (c1 c3 : SecurityClaim) (R : SecurityClaim → SecurityClaim → Prop)
    (x y : SecurityClaim) : Prop :=
  if x.id == c3.id && y.id == c1.id then True
  else if x.id == c1.id && y.id == c3.id then False
  else R x y

theorem naive_subordination_flip_induces_3cycle
    (R : SecurityClaim → SecurityClaim → Prop)
    (c1 c2 c3 : SecurityClaim)
    (h12Id : c1.id ≠ c2.id) (h23Id : c2.id ≠ c3.id) (h13Id : c1.id ≠ c3.id)
    (h12 : R c1 c2) (h23 : R c2 c3) :
    NaiveSubordFlip c1 c3 R c3 c1 ∧
    NaiveSubordFlip c1 c3 R c1 c2 ∧
    NaiveSubordFlip c1 c3 R c2 c3 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [NaiveSubordFlip]
  · simp [NaiveSubordFlip, h13Id, h23Id, h12]
  · simp [NaiveSubordFlip, Ne.symm h12Id, Ne.symm h13Id, h23]

/-- 第 409 条第 1 款相对份额置换（Carve-Out）算子：仅在让与人 `p1` 与受让人 `p3` 的既有受偿池内重新分配，
严格以 `d3` 封顶受让人所得，绝不触碰任何中间或旁观债权人 `p2`。 -/
def art409CarveOutSwap (d3 p1 p2 p3 : Nat) : Nat × Nat × Nat :=
  let combined := p1 + p3
  let p3' := if combined ≤ d3 then combined else d3
  let p1' := combined - p3'
  (p1', p2, p3')

theorem art409_carveout_soundness
    (d1 d2 d3 p1 p2 p3 : Nat)
    (hp1 : p1 ≤ d1) (hp2 : p2 ≤ d2) (hp3 : p3 ≤ d3) :
    let (p1', p2', p3') := art409CarveOutSwap d3 p1 p2 p3
    p2' = p2 ∧
    p1' + p2' + p3' = p1 + p2 + p3 ∧
    (p1' ≤ d1 ∧ p2' ≤ d2 ∧ p3' ≤ d3) ∧
    (0 < p1' → p3' = d3) := by
  by_cases h : p1 + p3 ≤ d3 <;> simp [art409CarveOutSwap, h, hp2] <;> omega

def findRowById (cid : ClaimantId) : List PayoutRow → Option PayoutRow
  | [] => none
  | r :: rs => if r.claimId = cid then some r else findRowById cid rs

/-- 任意 `n` 债权人列表上的第 409 条第 1 款顺位变更算子。 -/
def applyArt409Subordination (senId junId : ClaimantId) (rows : List PayoutRow) : List PayoutRow :=
  if senId = junId then rows
  else
    match findRowById senId rows, findRowById junId rows with
    | some rSen, some rJun =>
        let swapped := art409CarveOutSwap rJun.principalFen rSen.payoutFen 0 rJun.payoutFen
        rows.map fun r =>
          if r.claimId = senId then { r with payoutFen := swapped.1 }
          else if r.claimId = junId then { r with payoutFen := swapped.2.2 }
          else r
    | _, _ => rows

def isBystanderRow (senId junId : ClaimantId) (r : PayoutRow) : Bool :=
  decide (r.claimId ≠ senId) && decide (r.claimId ≠ junId)

/-- 第 409 条第 1 款“不得对其他抵押权人产生不利影响”的任意 n 债权人全局不变量证明。 -/
theorem art409_n_creditor_non_adverse
    (senId junId : ClaimantId) (rows : List PayoutRow) :
    (applyArt409Subordination senId junId rows).filter (isBystanderRow senId junId) =
    rows.filter (isBystanderRow senId junId) := by
  unfold applyArt409Subordination
  split
  · rfl
  · cases findRowById senId rows with
    | none => rfl
    | some _ =>
        cases findRowById junId rows with
        | none => rfl
        | some _ =>
            dsimp only []
            induction rows with
            | nil => rfl
            | cons hd tl ih =>
                simp only [List.map]
                by_cases h1 : hd.claimId = senId
                · simp [h1, List.filter, isBystanderRow, ih]
                · simp only [h1, ↓reduceIte]
                  by_cases h2 : hd.claimId = junId
                  · simp [h2, List.filter, isBystanderRow, ih]
                  · simp [h1, h2, List.filter, isBystanderRow, ih]

private theorem findRowById_mem {cid : ClaimantId} {rows : List PayoutRow} {res : PayoutRow}
    (h : findRowById cid rows = some res) : res ∈ rows ∧ res.claimId = cid := by
  induction rows with
  | nil => simp [findRowById] at h
  | cons hd tl ih =>
      unfold findRowById at h
      by_cases hEq : hd.claimId = cid
      · simp [hEq] at h
        subst h
        exact ⟨by simp, hEq⟩
      · simp [hEq] at h
        rcases ih h with ⟨hIn, hId⟩
        exact ⟨by simp [hIn], hId⟩

private theorem findRowById_unique_of_nodup {cid : ClaimantId} {rows : List PayoutRow} {r1 r2 : PayoutRow}
    (hPair : List.Pairwise (fun a b => a.claimId ≠ b.claimId) rows)
    (hFind : findRowById cid rows = some r1)
    (hMem : r2 ∈ rows) (hId2 : r2.claimId = cid) :
    r2 = r1 := by
  induction rows with
  | nil => simp at hMem
  | cons hd tl ih =>
      rcases List.pairwise_cons.mp hPair with ⟨hHdNe, hPairTl⟩
      unfold findRowById at hFind
      simp at hMem
      by_cases hEq : hd.claimId = cid
      · simp [hEq] at hFind
        subst hFind
        rcases hMem with rfl | hInTl
        · rfl
        · exfalso; exact hHdNe r2 hInTl (hEq.trans hId2.symm)
      · simp [hEq] at hFind
        rcases hMem with rfl | hInTl
        · exfalso; exact hEq hId2
        · exact ih hPairTl hFind hInTl

private theorem findRowById_none_of_forall_ne (cid : ClaimantId) (l : List PayoutRow)
    (hAllNe : ∀ x ∈ l, x.claimId ≠ cid) :
    findRowById cid l = none := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      unfold findRowById
      have hxNe := hAllNe x (by simp)
      simp [hxNe]
      exact ih (fun y hy => hAllNe y (by simp [hy]))

private def optPayout : Option PayoutRow → Nat
  | some r => r.payoutFen
  | none   => 0

private def optConst (v : Nat) : Option PayoutRow → Nat
  | some _ => v
  | none   => 0

private theorem sumPayouts_swap_two_unique
    (senId junId : ClaimantId) (hNe : senId ≠ junId)
    (pSen' pJun' : Nat) (rows : List PayoutRow)
    (hPair : List.Pairwise (fun a b => a.claimId ≠ b.claimId) rows) :
    sumPayouts (rows.map fun r =>
      if r.claimId = senId then { r with payoutFen := pSen' }
      else if r.claimId = junId then { r with payoutFen := pJun' }
      else r) +
      optPayout (findRowById senId rows) +
      optPayout (findRowById junId rows) =
    sumPayouts rows +
      optConst pSen' (findRowById senId rows) +
      optConst pJun' (findRowById junId rows) := by
  induction rows with
  | nil => simp [sumPayouts, findRowById, optPayout, optConst]
  | cons hd tl ih =>
      rcases List.pairwise_cons.mp hPair with ⟨hHdNe, hPairTl⟩
      have hSubIH := ih hPairTl
      unfold findRowById
      simp only [List.map]
      by_cases h1 : hd.claimId = senId
      · have hNone1 := findRowById_none_of_forall_ne senId tl (fun y hy hEq => hHdNe y hy (h1.trans hEq.symm))
        simp only [h1, ↓reduceIte]
        simp only [hNe, ↓reduceIte, sumPayouts, optPayout, optConst]
        rw [hNone1] at hSubIH
        simp only [optPayout, optConst] at hSubIH
        omega
      · simp only [h1, ↓reduceIte]
        by_cases h2 : hd.claimId = junId
        · have hNone2 := findRowById_none_of_forall_ne junId tl (fun y hy hEq => hHdNe y hy (h2.trans hEq.symm))
          simp only [h2, ↓reduceIte, sumPayouts, optPayout, optConst]
          rw [hNone2] at hSubIH
          simp only [optPayout, optConst] at hSubIH
          omega
        · simp only [h2, ↓reduceIte, sumPayouts]
          omega

private theorem forall_ne_of_findRowById_none {cid : ClaimantId} {l : List PayoutRow}
    (h : findRowById cid l = none) : ∀ x ∈ l, x.claimId ≠ cid := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons hd tl ih =>
      unfold findRowById at h
      by_cases hEq : hd.claimId = cid
      · simp [hEq] at h
      · simp [hEq] at h
        intro x hx
        simp at hx
        rcases hx with rfl | hIn
        · exact hEq
        · exact ih h x hIn

/-- 第 409 条第 1 款任意 n 债权人顺位让与的完备守恒、本金封顶与双边优先定理。 -/
theorem art409_n_creditor_soundness
    (senId junId : ClaimantId) (rows : List PayoutRow)
    (hUniqueIds : List.Pairwise (fun a b => a.claimId ≠ b.claimId) rows)
    (hBounded : ∀ r ∈ rows, r.payoutFen ≤ r.principalFen) :
    let rows' := applyArt409Subordination senId junId rows
    sumPayouts rows' = sumPayouts rows ∧
    (∀ r' ∈ rows', r'.payoutFen ≤ r'.principalFen) ∧
    (senId ≠ junId → ∀ rSen' ∈ rows', ∀ rJun' ∈ rows',
      rSen'.claimId = senId → rJun'.claimId = junId →
      0 < rSen'.payoutFen → rJun'.payoutFen = rJun'.principalFen) := by
  dsimp
  unfold applyArt409Subordination
  by_cases hSame : senId = junId
  · simp [hSame]
    exact hBounded
  · simp only [hSame, ↓reduceIte]
    cases hFSen : findRowById senId rows with
    | none =>
        refine ⟨rfl, hBounded, ?_⟩
        intro _ rSen' hMemSen _ _ hIdSen _
        exact False.elim (forall_ne_of_findRowById_none hFSen rSen' hMemSen hIdSen)
    | some rSen =>
        cases hFJun : findRowById junId rows with
        | none =>
            refine ⟨rfl, hBounded, ?_⟩
            intro _ _ _ rJun' hMemJun _ hIdJun _
            exact False.elim (forall_ne_of_findRowById_none hFJun rJun' hMemJun hIdJun)
        | some rJun =>
            dsimp only []
            rcases findRowById_mem hFSen with ⟨hSenMem, _⟩
            rcases findRowById_mem hFJun with ⟨hJunMem, _⟩
            have hSenLe := hBounded rSen hSenMem
            have hJunLe := hBounded rJun hJunMem
            have h3 := art409_carveout_soundness rSen.principalFen 0 rJun.principalFen
              rSen.payoutFen 0 rJun.payoutFen hSenLe (Nat.zero_le 0) hJunLe
            rcases hSwapTuple : art409CarveOutSwap rJun.principalFen rSen.payoutFen 0 rJun.payoutFen
              with ⟨pSen', pMid', pJun'⟩
            rw [hSwapTuple] at h3
            dsimp only [] at h3 ⊢
            rcases h3 with ⟨_, hSum3, ⟨hSen'Le, _, hJun'Le⟩, hBilatPrio⟩
            refine ⟨?_, ?_, ?_⟩
            · have hSwap := sumPayouts_swap_two_unique senId junId hSame pSen' pJun' rows hUniqueIds
              rw [hFSen, hFJun] at hSwap
              simp only [optPayout, optConst] at hSwap
              omega
            · intro r' hr'
              rcases List.mem_map.mp hr' with ⟨r, hrMem, hEqR⟩
              by_cases h1 : r.claimId = senId
              · simp only [h1, ↓reduceIte] at hEqR
                have hSameRow := findRowById_unique_of_nodup hUniqueIds hFSen hrMem h1
                rw [← hEqR, hSameRow]
                exact hSen'Le
              · simp only [h1, ↓reduceIte] at hEqR
                by_cases h2 : r.claimId = junId
                · simp only [h2, ↓reduceIte] at hEqR
                  have hSameRow := findRowById_unique_of_nodup hUniqueIds hFJun hrMem h2
                  rw [← hEqR, hSameRow]
                  exact hJun'Le
                · simp only [h2, ↓reduceIte] at hEqR
                  rw [← hEqR]
                  exact hBounded r hrMem
            · intro _ rSen' hrSen' rJun' hrJun' hIdSen' hIdJun' hPosSen'
              rcases List.mem_map.mp hrSen' with ⟨r1, _, hEq1⟩
              have hr1Id : r1.claimId = senId := by
                by_cases c1 : r1.claimId = senId
                · exact c1
                · simp only [c1, ↓reduceIte] at hEq1
                  by_cases c2 : r1.claimId = junId
                  · simp only [c2, ↓reduceIte] at hEq1; rw [← hEq1] at hIdSen'; exact c2.trans hIdSen'
                  · simp only [c2, ↓reduceIte] at hEq1; rw [← hEq1] at hIdSen'; exact hIdSen'
              simp only [hr1Id, ↓reduceIte] at hEq1
              rw [← hEq1] at hPosSen'
              have hpJunFull := hBilatPrio hPosSen'
              rcases List.mem_map.mp hrJun' with ⟨r2, hr2Mem, hEq2⟩
              have hr2Id : r2.claimId = junId := by
                by_cases c1 : r2.claimId = senId
                · simp only [c1, ↓reduceIte] at hEq2; rw [← hEq2] at hIdJun'; exact c1.trans hIdJun'
                · simp only [c1, ↓reduceIte] at hEq2
                  by_cases c2 : r2.claimId = junId
                  · exact c2
                  · simp only [c2, ↓reduceIte] at hEq2; rw [← hEq2] at hIdJun'; exact hIdJun'
              have hr2NotSen : r2.claimId ≠ senId := fun hc => hSame (hc.symm.trans hr2Id)
              have hr2EqJun := findRowById_unique_of_nodup hUniqueIds hFJun hr2Mem hr2Id
              simp only [hr2NotSen, ↓reduceIte] at hEq2
              simp only [hr2Id, ↓reduceIte] at hEq2
              rw [← hEq2, hr2EqJun]
              exact hpJunFull

/-! ## 七、比较法公示登记体制的一般序论定理（Pure-Race vs. Race-Notice） -/

/-- 比较法跨法域抽象担保主张：仅保留设立时点与公示时点。 -/
structure CompClaim where
  id : ClaimantId
  contractTime : Timestamp
  pubTime : Option Timestamp
  deriving DecidableEq, Repr

/-- 比较法一般不可能性定理：任何知情图索引的严格偏序族都不能同时满足：
(A1) 已公示者按客观时间先后；(A2) 善意已公示者胜过在先未公示者；(A3) 在先未公示者胜过恶意已公示者。 -/
theorem epistemic_objective_mixing_impossibility
    (R : EpistemicEnv → CompClaim → CompClaim → Prop)
    (hIrrefl : ∀ env x, ¬ R env x x)
    (hTrans : ∀ env x y z, R env x y → R env y z → R env x z)
    (hObjTime : ∀ env x y t1 t2, x.pubTime = some t1 → y.pubTime = some t2 → t1 < t2 → R env x y)
    (hBonaFide : ∀ env x y tPub, x.pubTime = some tPub → y.pubTime = none →
      y.contractTime < x.contractTime → env x.id y.id = false → R env x y)
    (hMalaFide : ∀ env x y tPub, x.pubTime = some tPub → y.pubTime = none →
      y.contractTime < x.contractTime → env x.id y.id = true → R env y x) :
    False := by
  let env : EpistemicEnv := fun x y => if x == 2 && y == 1 then true else false
  let cA : CompClaim := ⟨1, 1, none⟩
  let cB : CompClaim := ⟨2, 2, some 2⟩
  let cC : CompClaim := ⟨3, 3, some 3⟩
  have hAB : R env cA cB := hMalaFide env cB cA 2 rfl rfl (by decide) rfl
  have hBC : R env cB cC := hObjTime env cB cC 2 3 rfl rfl (by decide)
  have hCA : R env cC cA := hBonaFide env cC cA 3 rfl rfl (by decide) rfl
  exact hIrrefl env cA (hTrans env _ _ _ (hTrans env _ _ _ hAB hBC) hCA)

def RaceNoticeWithFallback (env : EpistemicEnv) (x y : CompClaim) : Prop :=
  (y.contractTime < x.contractTime ∧ env x.id y.id = false ∧
    match x.pubTime, y.pubTime with
    | some _, none => True
    | some tx, some ty => tx < ty
    | none, _ => False) ∨
  (x.contractTime < y.contractTime ∧
    ¬ (env y.id x.id = false ∧
      match y.pubTime, x.pubTime with
      | some _, none => True
      | some ty, some tx => ty < tx
      | none, _ => False))

def StrictRaceNoticeNoFallback (env : EpistemicEnv) (x y : CompClaim) : Prop :=
  (∃ tx ty, x.pubTime = some tx ∧ y.pubTime = some ty ∧ tx < ty) ∨
  (x.pubTime.isSome = true ∧ y.pubTime = none ∧ env x.id y.id = false)

def Incomparable {α : Type} (R : α → α → Prop) (x y : α) : Prop :=
  ¬ R x y ∧ ¬ R y x

/-- 英美法 Race-Notice 体制的严格弱序二难定理：带先设立兜底则生三方循环，不带兜底则破负传递性。 -/
theorem race_notice_dilemma :
    let env : EpistemicEnv := fun x y => if x == 2 && y == 1 then true else false
    let cA : CompClaim := ⟨1, 1, none⟩
    let cB : CompClaim := ⟨2, 2, some 2⟩
    let cC : CompClaim := ⟨3, 3, some 3⟩
    (RaceNoticeWithFallback env cA cB ∧
     RaceNoticeWithFallback env cB cC ∧
     RaceNoticeWithFallback env cC cA) ∧
    (Incomparable (StrictRaceNoticeNoFallback env) cA cB ∧
     StrictRaceNoticeNoFallback env cB cC ∧
     StrictRaceNoticeNoFallback env cC cA) := by
  dsimp
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · unfold RaceNoticeWithFallback; right; simp
  · unfold RaceNoticeWithFallback; right; simp
  · unfold RaceNoticeWithFallback; left; simp
  · unfold Incomparable StrictRaceNoticeNoFallback; constructor <;> simp
  · unfold StrictRaceNoticeNoFallback; left; exact ⟨2, 3, rfl, rfl, by decide⟩
  · unfold StrictRaceNoticeNoFallback; right; simp

def pureRaceKey (c : CompClaim) : Nat × Nat :=
  match c.pubTime with
  | some t => (0, t)
  | none   => (1, 0)

def PureRacePriority (x y : CompClaim) : Prop :=
  (pureRaceKey x).1 < (pureRaceKey y).1 ∨
  ((pureRaceKey x).1 = (pureRaceKey y).1 ∧ (pureRaceKey x).2 < (pureRaceKey y).2)

/-- 纯粹客观公示竞先模式（Pure-Race）无条件满足严格弱序三公理（反自反、传递、负传递）。 -/
theorem pure_race_strict_weak_order :
    (∀ x, ¬ PureRacePriority x x) ∧
    (∀ x y z, PureRacePriority x y → PureRacePriority y z → PureRacePriority x z) ∧
    (∀ x y z, ¬ PureRacePriority x y → ¬ PureRacePriority y z → ¬ PureRacePriority x z) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x; unfold PureRacePriority; omega
  · intro x y z hxy hyz; unfold PureRacePriority at hxy hyz ⊢; omega
  · intro x y z hnxy hnyz; unfold PureRacePriority at hnxy hnyz ⊢; omega

end CnLaw.Semantics.MovableSecurityPriority
