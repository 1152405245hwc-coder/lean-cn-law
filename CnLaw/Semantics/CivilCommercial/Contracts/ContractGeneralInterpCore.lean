import CnLaw.Generated.CivilCommercial.CivilCodeContractGeneralInterp
import CnLaw.Generated.CivilCommercial.CivilCodeContracts.Part001
import CnLaw.Generated.CivilCommercial.CivilCodeContracts.Part002
import CnLaw.Generated.CivilCommercial.CivilCodeSecurityInterp
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.TextPosition
import CnLaw.Semantics.CivilCommercial.Contracts.CreditSupport
import CnLaw.Semantics.CivilCommercial.Contracts.DebtAssumption
import CnLaw.Semantics.CivilCommercial.Contracts.Deposit
import CnLaw.Semantics.CivilCommercial.Contracts.ForceMajeureExemption
import CnLaw.Semantics.CivilCommercial.Contracts.LiquidatedDamagesAdjustment

/-!
# 《民法典合同编通则解释》核心可执行语义与主法联动核验

本模块依据《最高人民法院关于适用〈中华人民共和国民法典〉合同编通则若干问题的解释》
（法释〔2023〕13号，2023年5月23日通过，2023年12月5日起施行，逐字语料见
`corpus/civil_code_contract_general_interp.md`）第 6–8、32、51、64–65、67–68 条，
并直接联动《中华人民共和国民法典》（2021年1月1日起施行，`corpus/civil_code_contracts.md`）
第 495、533、551–552、584–588、590、700 条及《担保制度解释》（法释〔2020〕28号）第 36 条，
建立纯内核可执行规则模型，重点证成司法解释对主法空白的填补、边界悬崖与法律术语相对性：

1. **预约合同认定与违约赔偿（解释第 6–8 条 ↔ 民法典第 495 条）**：区分意向书、预约合同与本约合同，
   刻画第 8 条第 2 款对民法典第 495 条赔偿数额空白的二阶填补（有约定从约定，无约定依内容完备程度
   与本约条件成就程度酌定，开放裁量保留为 `judicialCalibrationPending`）。
2. **情势变更与不可抗力的规范边界（解释第 32 条 ↔ 民法典第 533、590 条）**：证成第 32 条第 4 款
   事先排除条款绝对无效不变性、第 32 条第 2 款“仅请求变更时法院不得解除”的救济锁定约束，以及第 32 条第 1 款但书
   （大宗商品、股票、期货等高波动风险资产排除适用情势变更）与民法典第 590 条不可抗力免责路径的精确分流。
3. **债务加入人追偿权与保证人追偿权的术语相对性（解释第 51 条 ↔ 民法典第 552、700 条及担保解释第 36 条）**：
   忠实按解释第 51 条全文建模（填补民法典第 552 条对债务加入人内部追偿的沉默），证成约定追偿、无约定不当得利追偿、
   “明知/应知损害债务人利益”的追偿阻却及第 51 条第 2 款债务人抗辩扣减守恒，并与民法典第 700 条保证人法定追偿权
   证出同事实分歧定理（杜绝将“债务加入人”与“保证人”混同）。
4. **违约金 30% 调整参考线与定金罚则联动（解释第 64–65、67–68 条 ↔ 民法典第 585–588 条）**：
   直接复用 `LiquidatedDamagesAdjustment` 与 `ContractDeposit` 的精确整数分/五分之一分算术，证明 130% 精准 1 分相变、
   第 67 条非定金名目阻却与默认违约定金、第 68 条第 1 款双方根本违约与单方轻微违约的不对称规则、第 68 条第 2 款
   部分履行按未履行比例适用定金罚则的精确守恒与目的落空整体罚则悬崖，以及第 68 条第 3 款不可抗力阻却定金罚则。

计量口径：金额统一以自然数“分”（`fen`，1 元 = 100 分）表示；定金按比例核验统一采用精确整数交叉相乘或
五分之一分单位（`fifthFen`），零浮点、零截断误差。事实查明与个案自由裁量均显性留作外部输入。
-/

namespace CnLaw.Semantics.ContractGeneralInterpCore

open CnLaw

/-! ## 零、语料与法条段落锚点核验 -/

private def located (sec : Sec) (paragraph : Nat) : Bool :=
  (TextPosition.ofPath? Generated.corpusDigest? sec [paragraph]).isSome

/-- 本模块所引合同编通则解释、民法典合同编及担保制度解释全部条文段落均锚定仓库已验语料摘要。 -/
theorem sources_exist :
    located Generated.CivilCodeContractGeneralInterp.sec_6 1 = true ∧
    located Generated.CivilCodeContractGeneralInterp.sec_6 2 = true ∧
    located Generated.CivilCodeContractGeneralInterp.sec_6 3 = true ∧
    located Generated.CivilCodeContractGeneralInterp.sec_7 1 = true ∧
    located Generated.CivilCodeContractGeneralInterp.sec_8 1 = true ∧
    located Generated.CivilCodeContractGeneralInterp.sec_8 2 = true ∧
    located Generated.CivilCodeContractGeneralInterp.sec_32 1 = true ∧
    located Generated.CivilCodeContractGeneralInterp.sec_32 2 = true ∧
    located Generated.CivilCodeContractGeneralInterp.sec_32 4 = true ∧
    located Generated.CivilCodeContractGeneralInterp.sec_51 1 = true ∧
    located Generated.CivilCodeContractGeneralInterp.sec_51 2 = true ∧
    located Generated.CivilCodeContractGeneralInterp.sec_64 3 = true ∧
    located Generated.CivilCodeContractGeneralInterp.sec_65 2 = true ∧
    located Generated.CivilCodeContractGeneralInterp.sec_65 3 = true ∧
    located Generated.CivilCodeContractGeneralInterp.sec_67 1 = true ∧
    located Generated.CivilCodeContractGeneralInterp.sec_68 1 = true ∧
    located Generated.CivilCodeContractGeneralInterp.sec_68 2 = true ∧
    located Generated.CivilCodeContractGeneralInterp.sec_68 3 = true ∧
    located Generated.CivilCodeContracts.sec_495 1 = true ∧
    located Generated.CivilCodeContracts.sec_495 2 = true ∧
    located Generated.CivilCodeContracts.sec_533 1 = true ∧
    located Generated.CivilCodeContracts.sec_552 1 = true ∧
    located Generated.CivilCodeContracts.sec_585 2 = true ∧
    located Generated.CivilCodeContracts.sec_586 2 = true ∧
    located Generated.CivilCodeContracts.sec_587 1 = true ∧
    located Generated.CivilCodeContracts.sec_588 1 = true ∧
    located Generated.CivilCodeContracts.sec_590 1 = true ∧
    located Generated.CivilCodeContracts.sec_700 1 = true ∧
    located Generated.CivilCodeSecurityInterp.sec_36 1 = true := by
  decide

/-! ## 一、预约合同认定与违约赔偿（解释第 6–8 条 ↔ 民法典第 495 条） -/

/-- 合同编通则解释第 6 条下的交易文件成立形态（严格限定本解释作用域）。 -/
inductive PreliminaryDocStage where
  /-- 仅表达交易意向的意向书或备忘录，未成立预约合同（第 6 条第 2 款）。 -/
  | letterOfIntent
  /-- 成立预约合同（第 6 条第 1 款）。 -/
  | preliminaryContract
  /-- 已具备本约主要内容且无须另行订立或已接受履行，直接成立本约合同（第 6 条第 3 款）。 -/
  | mainContract
  deriving DecidableEq, Repr

/-- 解释第 6 条三款所涉外部查明要素。 -/
structure PreliminaryFormationFacts where
  /-- 是否约定在将来一定期限内订立合同，或为担保将来订立合同而交付定金。 -/
  hasFutureCommitmentOrDeposit : Bool
  /-- 能否确定将来所要订立合同的主体、标的等内容。 -/
  partiesAndSubjectIdentifiable : Bool
  /-- 是否已就本约标的、数量、价款或报酬等主要内容达成合意（符合解释第 3 条第 1 款）。 -/
  mainTermsComplete : Bool
  /-- 是否明确约定在将来一定期限内另行订立合同。 -/
  explicitFutureContractClause : Bool
  /-- 当事人一方是否已实施履行行为且为对方接受。 -/
  performanceAccepted : Bool
  deriving DecidableEq, Repr

/-- 解释第 6 条：区分意向书、预约合同与本约合同。 -/
def classifyPreliminaryStage (f : PreliminaryFormationFacts) : PreliminaryDocStage :=
  if f.mainTermsComplete && (!f.explicitFutureContractClause || f.performanceAccepted) then
    .mainContract
  else if f.hasFutureCommitmentOrDeposit && f.partiesAndSubjectIdentifiable then
    .preliminaryContract
  else
    .letterOfIntent

/-- 解释第 7 条：预约合同生效后不履行订立本约义务的两种形态。 -/
inductive PreliminaryBreachMode where
  | noBreach
  | refusalToConclude
  | badFaithNegotiation
  deriving DecidableEq, Repr

/-- 解释第 8 条第 2 款：预约违约赔偿结论。 -/
inductive PreliminaryDamagesVerdict where
  /-- 文件非预约合同（意向书无预约违约责任；本约适用本约违约责任体系）。 -/
  | outsidePreliminaryRegime (stage : PreliminaryDocStage)
  /-- 预约合同有效但未构成第 7 条违约行为。 -/
  | noBreach
  /-- 当事人已约定预约违约损失赔偿数额，依第 8 条第 2 款前段从其约定（单位：分）。 -/
  | agreedDamages (fen : Nat)
  /-- 当事人未约定赔偿数额，依第 8 条第 2 款后段由法院综合完备程度与本约条件成就程度酌定。 -/
  | judicialCalibrationPending
  deriving DecidableEq, Repr

/-- 解释第 7、8 条综合判定：填补《民法典》第 495 条第 2 款对预约违约赔偿标准的空白。 -/
def evalPreliminaryDamages (f : PreliminaryFormationFacts) (breach : PreliminaryBreachMode)
    (agreedDamagesFen : Option Nat) : PreliminaryDamagesVerdict :=
  match classifyPreliminaryStage f with
  | .preliminaryContract =>
    match breach with
    | .noBreach => .noBreach
    | .refusalToConclude | .badFaithNegotiation =>
      match agreedDamagesFen with
      | some fen => .agreedDamages fen
      | none => .judicialCalibrationPending
  | stage => .outsidePreliminaryRegime stage

/-- 解释第 6 条第 3 款：本约主要内容完备且一方已实施履行并被对方接受的，即便约定了将来另行签约，仍直接认定本约成立。 -/
theorem art6_accepted_performance_upgrades_to_main (f : PreliminaryFormationFacts)
    (hMain : f.mainTermsComplete = true) (hPerf : f.performanceAccepted = true) :
    classifyPreliminaryStage f = .mainContract := by
  simp [classifyPreliminaryStage, hMain, hPerf]

/-- 解释第 6 条第 2 款：未具备本约主要内容且欠缺将来订约合意或主体/标的难以确定的，仅构成意向书，不成立预约合同。 -/
theorem art6_intent_letter_excluded (f : PreliminaryFormationFacts)
    (hNotMain : f.mainTermsComplete = false)
    (hMissing : f.hasFutureCommitmentOrDeposit = false ∨ f.partiesAndSubjectIdentifiable = false) :
    classifyPreliminaryStage f = .letterOfIntent := by
  rcases hMissing with h | h <;> simp [classifyPreliminaryStage, hNotMain, h]

/-- 解释第 8 条第 2 款前段：预约成立且发生第 7 条违约时，当事人已约定赔偿数额的，直接按约定金额支持。 -/
theorem art8_agreed_damages_preempt_calibration (f : PreliminaryFormationFacts)
    (b : PreliminaryBreachMode) (fen : Nat)
    (hStage : classifyPreliminaryStage f = .preliminaryContract)
    (hBreach : b ≠ .noBreach) :
    evalPreliminaryDamages f b (some fen) = .agreedDamages fen := by
  cases b with
  | noBreach => exact absurd rfl hBreach
  | refusalToConclude => simp [evalPreliminaryDamages, hStage]
  | badFaithNegotiation => simp [evalPreliminaryDamages, hStage]

/-- 解释第 8 条第 2 款后段对民法典第 495 条的空白填补与边界对照：
预约成立但未约定赔偿额时进入法定酌定通道，而仅构成意向书时直接退出预约违约赔偿体系。 -/
theorem art8_fills_art495_and_separates_intent_letter (fPrelim fIntent : PreliminaryFormationFacts)
    (hPrelim : classifyPreliminaryStage fPrelim = .preliminaryContract)
    (hIntent : classifyPreliminaryStage fIntent = .letterOfIntent) :
    evalPreliminaryDamages fPrelim .badFaithNegotiation none = .judicialCalibrationPending ∧
    evalPreliminaryDamages fIntent .badFaithNegotiation none =
      .outsidePreliminaryRegime .letterOfIntent := by
  simp [evalPreliminaryDamages, hPrelim, hIntent]

/-- 解释第 6–8 条具体算例：同份认购文件在缺标的信息（意向书）、具备预约要件（约定 50,000 元赔偿 vs 未约定）
及已接受履行（升级为本约）四种状态下的分流结果。 -/
theorem art6_art8_stage_boundary_concrete :
    let intentDoc : PreliminaryFormationFacts := ⟨true, false, false, true, false⟩
    let prelimDoc : PreliminaryFormationFacts := ⟨true, true, false, true, false⟩
    let mainDoc : PreliminaryFormationFacts := ⟨true, true, true, true, true⟩
    classifyPreliminaryStage intentDoc = .letterOfIntent ∧
    classifyPreliminaryStage prelimDoc = .preliminaryContract ∧
    classifyPreliminaryStage mainDoc = .mainContract ∧
    evalPreliminaryDamages intentDoc .refusalToConclude (some 5_000_000) =
      .outsidePreliminaryRegime .letterOfIntent ∧
    evalPreliminaryDamages prelimDoc .refusalToConclude (some 5_000_000) =
      .agreedDamages 5_000_000 ∧
    evalPreliminaryDamages prelimDoc .badFaithNegotiation none =
      .judicialCalibrationPending ∧
    evalPreliminaryDamages mainDoc .refusalToConclude (some 5_000_000) =
      .outsidePreliminaryRegime .mainContract := by
  decide

/-! ## 二、情势变更与不可抗力的规范边界（解释第 32 条 ↔ 民法典第 533、590 条） -/

/-- 解释第 32 条第 1 款但书：合同标的的市场波动属性。 -/
inductive ContractAssetProfile where
  /-- 一般合同标的。 -/
  | ordinaryContract
  /-- 市场属性活跃、长期以来价格波动较大的大宗商品。 -/
  | activeVolatileCommodity
  /-- 股票、期货等风险投资型金融产品。 -/
  | riskFinancialInstrument
  deriving DecidableEq, Repr

/-- 解释第 32 条第 2 款：双方就情势变更向法院提出的请求方向组合。 -/
inductive HardshipRequestPattern where
  /-- 未向法院提出变更或解除请求。 -/
  | noCourtRequest
  /-- 当事人仅请求变更合同（未请求解除）。 -/
  | modifyOnly
  /-- 仅请求解除合同。 -/
  | terminateOnly
  /-- 一方请求变更合同，对方请求解除合同（交叉请求）。 -/
  | splitModifyAndTerminate
  deriving DecidableEq, Repr

/-- 解释第 32 条与《民法典》第 533 条情势变更案件输入。 -/
structure ChangeOfCircumstancesCase where
  /-- 合同成立后基础条件是否发生订立合同时无法预见的、不属于商业风险的重大变化。 -/
  unforeseeableNonCommercialChange : Bool
  /-- 继续履行合同对于当事人一方是否明显不公平。 -/
  manifestlyUnfair : Bool
  /-- 合同标的资产属性（第 32 条第 1 款但书）。 -/
  assetProfile : ContractAssetProfile
  /-- 受不利影响方是否已与对方在合理期限内重新协商且协商不成（民法典第 533 条第 1 款）。 -/
  renegotiationFailed : Bool
  /-- 当事人是否事先约定排除民法典第 533 条适用（第 32 条第 4 款）。 -/
  hasPriorExclusionClause : Bool
  /-- 当事人向法院提出的请求组合（第 32 条第 2 款）。 -/
  requestPattern : HardshipRequestPattern
  deriving DecidableEq, Repr

/-- 解释第 32 条下的情势变更裁判权限边界。 -/
inductive HardshipJurisdictionOutcome where
  /-- 不构成民法典第 533 条重大变化或明显不公平要件。 -/
  | thresholdNotMet
  /-- 落入解释第 32 条第 1 款但书，排除适用情势变更。 -/
  | excludedActiveMarketAsset
  /-- 尚未满足合理期限内重新协商不成的前置程序，或未向法院起诉请求。 -/
  | proceduralStepMissing
  /-- 依第 32 条第 2 款前段，法院仅可判决变更合同，不得解除合同。 -/
  | courtMayOnlyModify
  /-- 依第 32 条第 2 款后段，法院结合实际根据公平原则判决变更或者解除合同。 -/
  | courtMayModifyOrTerminate
  /-- 依民法典第 533 条，法院审查是否判决解除合同。 -/
  | courtMayReviewTermination
  deriving DecidableEq, Repr

/-- 解释第 32 条情势变更综合判定（第 32 条第 4 款事先排除条款依法无效，不阻却适用）。 -/
def evalChangeOfCircumstances (c : ChangeOfCircumstancesCase) : HardshipJurisdictionOutcome :=
  if !(c.unforeseeableNonCommercialChange && c.manifestlyUnfair) then
    .thresholdNotMet
  else
    match c.assetProfile with
    | .activeVolatileCommodity | .riskFinancialInstrument => .excludedActiveMarketAsset
    | .ordinaryContract =>
      if !c.renegotiationFailed then
        .proceduralStepMissing
      else
        match c.requestPattern with
        | .noCourtRequest => .proceduralStepMissing
        | .modifyOnly => .courtMayOnlyModify
        | .splitModifyAndTerminate => .courtMayModifyOrTerminate
        | .terminateOnly => .courtMayReviewTermination

/-- 解释第 32 条第 4 款绝对无效不变性：当事人事先约定排除民法典第 533 条适用的，该约定无效，
不改变情势变更审查的任何实体或程序结果。 -/
theorem art32_prior_exclusion_clause_invalid (c : ChangeOfCircumstancesCase) :
    evalChangeOfCircumstances { c with hasPriorExclusionClause := true } =
    evalChangeOfCircumstances { c with hasPriorExclusionClause := false } := rfl

/-- 解释第 32 条第 1 款但书悬崖：即便发生不可预见的非商业风险剧变且继续履行明显不公平，
只要标的属于大宗商品或股票、期货等风险投资型金融产品，即依法排除适用情势变更。 -/
theorem art32_active_market_bars_hardship (c : ChangeOfCircumstancesCase)
    (hChange : c.unforeseeableNonCommercialChange = true)
    (hUnfair : c.manifestlyUnfair = true)
    (hMarket : c.assetProfile = .activeVolatileCommodity ∨
      c.assetProfile = .riskFinancialInstrument) :
    evalChangeOfCircumstances c = .excludedActiveMarketAsset := by
  rcases hMarket with h | h <;> simp [evalChangeOfCircumstances, hChange, hUnfair, h]

/-- 解释第 32 条第 2 款前段锁定定理：符合情势变更实质与协商前提、当事人仅请求变更合同时，
法院权限严格限定于 `.courtMayOnlyModify`，依法不得径行解除合同。 -/
theorem art32_modify_only_forbids_termination (c : ChangeOfCircumstancesCase)
    (hChange : c.unforeseeableNonCommercialChange = true)
    (hUnfair : c.manifestlyUnfair = true)
    (hOrd : c.assetProfile = .ordinaryContract)
    (hNeg : c.renegotiationFailed = true)
    (hReq : c.requestPattern = .modifyOnly) :
    evalChangeOfCircumstances c = .courtMayOnlyModify ∧
    evalChangeOfCircumstances c ≠ .courtMayModifyOrTerminate ∧
    evalChangeOfCircumstances c ≠ .courtMayReviewTermination := by
  simp [evalChangeOfCircumstances, hChange, hUnfair, hOrd, hNeg, hReq]

/-- 解释第 32 条第 2 款后段：一方请求变更、对方请求解除时，法院可依公平原则择一判决变更或解除。 -/
theorem art32_split_request_allows_fair_choice (c : ChangeOfCircumstancesCase)
    (hChange : c.unforeseeableNonCommercialChange = true)
    (hUnfair : c.manifestlyUnfair = true)
    (hOrd : c.assetProfile = .ordinaryContract)
    (hNeg : c.renegotiationFailed = true)
    (hReq : c.requestPattern = .splitModifyAndTerminate) :
    evalChangeOfCircumstances c = .courtMayModifyOrTerminate := by
  simp [evalChangeOfCircumstances, hChange, hUnfair, hOrd, hNeg, hReq]

/-- 解释第 32 条与《民法典》第 590 条（`ForceMajeureExemption`）路径分流见证：
同一大宗商品合同遭遇外部不可抗力致全部不能履行时，民法典第 590 条不设“活跃市场商品”排除而给予全部免责，
但解释第 32 条第 1 款但书则严格排除适用情势变更。 -/
theorem art32_vs_art590_active_market_divergence :
    let hardshipCase : ChangeOfCircumstancesCase :=
      ⟨true, true, .activeVolatileCommodity, true, true, .modifyOnly⟩
    let fmCase : ForceMajeureExemption.ForceMajeureInput :=
      { impact := .total
        delayBefore := false
        specialLawException := false
        liabilityFen := some 1_000_000
        forceMajeureDay := some 100
        noticeDay := some 100
        noticeDeadline := some 101
        proofDay := some 105
        proofDeadline := some 110 }
    evalChangeOfCircumstances hardshipCase = .excludedActiveMarketAsset ∧
    ForceMajeureExemption.exemptionTier fmCase = .fullExemption ∧
    ForceMajeureExemption.exemptAmountFen fmCase = some 1_000_000 := by
  decide

/-! ## 三、债务加入人追偿权与保证人追偿权的术语相对性（解释第 51 条 ↔ 民法典第 552、700 条） -/

/-- 解释第 51 条第 1 款：加入债务的第三人与原债务人之间关于追偿权的约定状态（限定债务加入作用域）。 -/
inductive DebtJoinerRecourseBasis where
  /-- 与债务人明确约定了追偿权。 -/
  | agreedWithDebtor
  /-- 未与债务人约定追偿权（转依不当得利等规则判断）。 -/
  | noAgreement
  deriving DecidableEq, Repr

/-- 解释第 51 条：债务加入人履行债务后向原债务人追偿的裁判结论。 -/
inductive DebtJoinerRecourseOutcome where
  /-- 尚未向债权人实际履行债务，不产生追偿数额。 -/
  | noPaymentPerformed
  /-- 依第 51 条第 1 款前段及第 2 款，按约定追偿并在扣除债务人对债权人的抗辩后支持（单位：分）。 -/
  | contractualRecourse (fen : Nat)
  /-- 依第 51 条第 1 款后段及第 2 款，在已履行范围内按不当得利规则扣除抗辩后支持（单位：分）。 -/
  | unjustEnrichmentRecourse (fen : Nat)
  /-- 落入第 51 条第 1 款但书：未约定追偿权且明知或应知加入债务损害债务人利益，追偿权被阻却。 -/
  | barredByKnownHarm
  deriving DecidableEq, Repr

/-- 解释第 51 条第 1、2 款：债务加入人向原债务人追偿金额与依据判定（单位：分）。
第 2 款允许原债务人就其对债权人享有的抗辩（如已清偿、抵销、债权无效部分 `debtorDefenseFen`）
向加入债务的第三人主张，从而等额扣减可追偿余额。 -/
def evalArt51JoinerRecourse (paidFen debtorDefenseFen : Nat)
    (basis : DebtJoinerRecourseBasis) (knownHarmToDebtor : Bool) : DebtJoinerRecourseOutcome :=
  if paidFen = 0 then
    .noPaymentPerformed
  else
    let netFen := paidFen - debtorDefenseFen
    match basis with
    | .agreedWithDebtor => .contractualRecourse netFen
    | .noAgreement =>
      if knownHarmToDebtor then
        .barredByKnownHarm
      else
        .unjustEnrichmentRecourse netFen

/-- 抽取解释第 51 条下债务加入人可获支持的追偿金额（单位：分）。 -/
def art51RecoverableFen (paidFen debtorDefenseFen : Nat)
    (basis : DebtJoinerRecourseBasis) (knownHarmToDebtor : Bool) : Nat :=
  match evalArt51JoinerRecourse paidFen debtorDefenseFen basis knownHarmToDebtor with
  | .contractualRecourse fen => fen
  | .unjustEnrichmentRecourse fen => fen
  | .noPaymentPerformed | .barredByKnownHarm => 0

/-- 《民法典》第 700 条对照模型（限定保证人作用域）：保证人承担保证责任后，除当事人另有约定外，
依法享有法定追偿权并在扣除债务人对债权人抗辩后向债务人追偿；不适用解释第 51 条第 1 款的
“未约定追偿权 + 明知损害利益”不当得利但书。 -/
def art700GuarantorRecoverableFen (paidFen debtorDefenseFen : Nat)
    (recourseWaivedByAgreement : Bool) : Nat :=
  if recourseWaivedByAgreement then 0 else paidFen - debtorDefenseFen

/-- 联动《民法典》第 552 条（`DebtAssumption.allocate` 与 `Balance.payShared`）至解释第 51 条：
第三人经有效债务加入并就连带债务部分向债权人实际履行 `byThirdFen` 后，直接计算其向原债务人的可追偿结论。 -/
def joinPaymentRecourse (debt scope byOriginalFen byThirdFen debtorDefenseFen : Nat)
    (route : DebtAssumption.Route) (reply : DebtAssumption.Response)
    (basis : DebtJoinerRecourseBasis) (knownHarmToDebtor : Bool) :
    Option DebtJoinerRecourseOutcome := do
  let bal ← DebtAssumption.allocate debt scope route reply
  let _ ← bal.payShared byOriginalFen byThirdFen
  return evalArt51JoinerRecourse byThirdFen debtorDefenseFen basis knownHarmToDebtor

/-- 解释第 51 条第 2 款抗辩扣减守恒定理：在非但书阻却情形下，只要原债务人抗辩数额不超过已履行金额，
加入人可追偿数额与债务人抗辩扣减额之和恒等于加入人实际履行金额。 -/
theorem art51_recourse_defense_conservation (paidFen defenseFen : Nat)
    (basis : DebtJoinerRecourseBasis) (knownHarm : Bool)
    (hDef : defenseFen ≤ paidFen)
    (hNotBarred : basis = .agreedWithDebtor ∨ knownHarm = false) :
    art51RecoverableFen paidFen defenseFen basis knownHarm + defenseFen = paidFen := by
  by_cases hp : paidFen = 0
  · subst hp
    have hd : defenseFen = 0 := by omega
    subst hd
    simp [art51RecoverableFen, evalArt51JoinerRecourse]
  · rcases hNotBarred with rfl | rfl
    · simp [art51RecoverableFen, evalArt51JoinerRecourse, hp]
      omega
    · cases basis <;> simp [art51RecoverableFen, evalArt51JoinerRecourse, hp] <;> omega

/-- 解释第 51 条第 2 款抗辩单调性：债务人对债权人享有的抗辩数额越大，债务加入人的可追偿金额越不增加。 -/
theorem art51_debtor_defense_monotone (paidFen d1 d2 : Nat)
    (basis : DebtJoinerRecourseBasis) (knownHarm : Bool) (h : d1 ≤ d2) :
    art51RecoverableFen paidFen d2 basis knownHarm ≤
      art51RecoverableFen paidFen d1 basis knownHarm := by
  by_cases hp : paidFen = 0
  · simp [art51RecoverableFen, evalArt51JoinerRecourse, hp]
  · cases basis <;> cases knownHarm <;>
      simp [art51RecoverableFen, evalArt51JoinerRecourse, hp] <;> omega

/-- 解释第 51 条第 1 款但书阻却定理：未约定追偿权且明知或应知加入债务损害债务人利益时，
即便加入人已全额履行正数债务，其追偿请求仍被完全阻却（可追偿额恒为 0）。 -/
theorem art51_known_harm_bars_unagreed_recourse (paidFen defenseFen : Nat) (hPos : 0 < paidFen) :
    evalArt51JoinerRecourse paidFen defenseFen .noAgreement true = .barredByKnownHarm ∧
    art51RecoverableFen paidFen defenseFen .noAgreement true = 0 := by
  have hne : paidFen ≠ 0 := by omega
  simp [evalArt51JoinerRecourse, art51RecoverableFen, hne]

/-- 法律术语相对性核心分歧定理（债务加入人 vs 保证人）：
在同一履行金额与抗辩条件下（`defenseFen < paidFen`），若无特别追偿约定且存在“明知损害债务人利益”情节，
依《民法典》第 700 条承担保证责任的保证人仍享有正数法定追偿权，而依解释第 51 条第 1 款加入债务的第三人
追偿额归零——因此不得将“债务加入”与“保证”抽象为同一追偿类型。 -/
theorem art51_joiner_vs_art700_guarantor_divergence (paidFen defenseFen : Nat)
    (hNet : defenseFen < paidFen) :
    art51RecoverableFen paidFen defenseFen .noAgreement true = 0 ∧
    0 < art700GuarantorRecoverableFen paidFen defenseFen false ∧
    art51RecoverableFen paidFen defenseFen .noAgreement true <
      art700GuarantorRecoverableFen paidFen defenseFen false := by
  have hne : paidFen ≠ 0 := by omega
  simp [art51RecoverableFen, evalArt51JoinerRecourse, art700GuarantorRecoverableFen, hne]
  omega

/-- 联动《担保制度解释》第 36 条（`CreditSupport`）、《民法典》第 552 条（`DebtAssumption`）与
合同编通则解释第 51 条的端到端具体算例：
100,000 元债务中第三人直接加入 40,000 元并向债权人实际清偿 40,000 元，债务人对债权人享有 5,000 元抗辩：
有约定追偿或善意无约定追偿均可追偿 35,000 元；未约定且明知损害债务人利益则追偿归零；
而同类难辨增信承诺文件依担保制度解释第 36 条第 3 款归入保证（`.deemSurety`）而非债务加入。 -/
theorem art51_bridge_to_debt_assumption_and_security_concrete :
    joinPaymentRecourse 10_000_000 4_000_000 0 4_000_000 500_000
      .directJoin .silence .agreedWithDebtor true = some (.contractualRecourse 3_500_000) ∧
    joinPaymentRecourse 10_000_000 4_000_000 0 4_000_000 500_000
      .directJoin .silence .noAgreement false = some (.unjustEnrichmentRecourse 3_500_000) ∧
    joinPaymentRecourse 10_000_000 4_000_000 0 4_000_000 500_000
      .directJoin .silence .noAgreement true = some .barredByKnownHarm ∧
    art700GuarantorRecoverableFen 4_000_000 500_000 false = 3_500_000 ∧
    CreditSupport.classify ⟨"差额补足承诺", true, true⟩ = .deemSurety ∧
    CreditSupport.classify ⟨"债务加入承诺", false, true⟩ = .debtAccession := by
  decide

/-! ## 四、违约金 30% 调整参考线与定金罚则联动（解释第 64–65、67–68 条 ↔ 民法典第 585–588 条） -/

/-- 解释第 67 条：定金名目与约定类型。 -/
inductive EarnestClauseForm where
  /-- 留置金、担保金、保证金、订约金、押金、订金等非定金名目；`explicitEarnestNature` 表示是否明确约定定金性质。 -/
  | nonDepositLabel (explicitEarnestNature : Bool)
  /-- 明确约定定金性质，但未约定定金类型或约定不明（第 67 条第 1 款后段默认违约定金）。 -/
  | earnestUnspecifiedSubtype
  /-- 明确约定为违约定金。 -/
  | breachEarnest
  /-- 明确约定为立约定金（第 67 条第 2 款）。 -/
  | preliminaryEarnest
  /-- 明确约定为解约定金（第 67 条第 4 款）。 -/
  | rescissionEarnest
  deriving DecidableEq, Repr

/-- 解释第 67 条识别后的有效定金类型。 -/
inductive EffectiveEarnestKind where
  | breachEarnest
  | preliminaryEarnest
  | rescissionEarnest
  deriving DecidableEq, Repr

/-- 解释第 67 条第 1、2、4 款：定金名目识别与默认违约定金归类。 -/
def classifyEarnestClause (form : EarnestClauseForm) : Option EffectiveEarnestKind :=
  match form with
  | .nonDepositLabel false => none
  | .nonDepositLabel true => some .breachEarnest
  | .earnestUnspecifiedSubtype => some .breachEarnest
  | .breachEarnest => some .breachEarnest
  | .preliminaryEarnest => some .preliminaryEarnest
  | .rescissionEarnest => some .rescissionEarnest

/-- 解释第 68 条第 1 款：当事人在本案中的违约严重程度。 -/
inductive BreachSeverity where
  | none
  | minor
  | fundamental
  deriving DecidableEq, Repr

/-- 解释第 67 条第 1 款与第 68 条第 1、3 款：定金罚则适用资格综合核验。
须满足：构成有效定金条款、非因不可抗力致合同不能履行（联动 `ForceMajeureExemption.hasForceMajeure`）、
对方构成致使不能实现合同目的的根本违约，且主张方本身未构成根本违约（轻微违约不阻却）。 -/
def earnestPenaltyEligible (form : EarnestClauseForm)
    (claimantBreach counterpartyBreach : BreachSeverity)
    (fm : ForceMajeureExemption.ForceMajeureInput) : Bool :=
  (classifyEarnestClause form).isSome &&
  !(ForceMajeureExemption.hasForceMajeure fm) &&
  (counterpartyBreach == .fundamental) &&
  (claimantBreach != .fundamental)

/-- 解释第 68 条第 2 款：部分履行被接受时定金罚则的精确分子（统一分母为 `5 * totalPart` 分，
复用 `ContractDeposit.effectiveDepositFifthFen` 的 20% 有效定金上限，零舍入误差）：
- 若未履行部分致使不能实现合同目的（`unperformedDefeatsPurpose = true`），仍按合同整体适用定金罚则；
- 否则仅按未履行部分所占比例 `(totalPart - performedPart) / totalPart` 适用定金罚则。 -/
def art68ProportionalPenaltyNum (principalFen deliveredFen performedPart totalPart : Nat)
    (unperformedDefeatsPurpose : Bool) : Nat :=
  let eff := ContractDeposit.effectiveDepositFifthFen principalFen deliveredFen
  if unperformedDefeatsPurpose then
    eff * totalPart
  else
    eff * (totalPart - performedPart)

/-- 解释第 68 条第 2 款：已履行并被接受部分所释放的定金罚则分子（统一分母 `5 * totalPart` 分）。 -/
def art68PerformedReleasedNum (principalFen deliveredFen performedPart _totalPart : Nat)
    (unperformedDefeatsPurpose : Bool) : Nat :=
  let eff := ContractDeposit.effectiveDepositFifthFen principalFen deliveredFen
  if unperformedDefeatsPurpose then
    0
  else
    eff * performedPart

/-- 解释第 65 条第 2 款 30% 调整参考线的精确 1 分相变定理（联动 `LiquidatedDamagesAdjustment`）：
对任意整十损失基数 `10 * k` 分，恰好 130%（`13 * k` 分）不触发过高认定，
仅高出 1 分（`13 * k + 1` 分）即严格触发第 65 条第 2 款一般过高认定基准；
同时第 64 条第 3 款保证合同“禁止调整违约金”条款本身不改变可裁决数额。 -/
theorem art65_exact_thirty_percent_phase_transition (k : Nat)
    (inp : LiquidatedDamagesAdjustment.LdAdjustmentInput) :
    LiquidatedDamagesAdjustment.isExcessiveLd (13 * k) (10 * k) = false ∧
    LiquidatedDamagesAdjustment.isExcessiveLd (13 * k + 1) (10 * k) = true ∧
    LiquidatedDamagesAdjustment.adjustedLdReferenceFen { inp with noAdjustmentClause := true } =
      LiquidatedDamagesAdjustment.adjustedLdReferenceFen { inp with noAdjustmentClause := false } := by
  refine ⟨?_, ?_, LiquidatedDamagesAdjustment.art64_exclusion_alone_does_not_change_award inp⟩
  · simp [LiquidatedDamagesAdjustment.isExcessiveLd]
    omega
  · simp [LiquidatedDamagesAdjustment.isExcessiveLd]
    omega

/-- 解释第 67 条第 1 款：仅写明押金/订金/保证金等非定金名目且未约定定金性质的，不适用定金罚则；
已约定定金性质但未约定定金类型的，默认归类为违约定金。 -/
theorem art67_label_and_default_breach_earnest :
    classifyEarnestClause (.nonDepositLabel false) = none ∧
    classifyEarnestClause .earnestUnspecifiedSubtype = some .breachEarnest := ⟨rfl, rfl⟩

/-- 解释第 68 条第 1 款违约不对称定理：
双方均构成根本违约时，任一方主张定金罚则均不获支持；但一方仅有轻微违约、对方构成根本违约时，
轻微违约方主张适用定金罚则仍依法受支持。 -/
theorem art68_mutual_fundamental_bars_but_minor_preserves (form : EarnestClauseForm)
    (fm : ForceMajeureExemption.ForceMajeureInput)
    (hValid : (classifyEarnestClause form).isSome = true)
    (hNoFm : ForceMajeureExemption.hasForceMajeure fm = false) :
    earnestPenaltyEligible form .fundamental .fundamental fm = false ∧
    earnestPenaltyEligible form .minor .fundamental fm = true := by
  simp [earnestPenaltyEligible, hValid, hNoFm]

/-- 解释第 68 条第 2 款部分履行比例罚则守恒定理：
在已履行份额 `performedPart ≤ totalPart` 前提下，无论是否导致合同目的落空，
可适用定金罚则分子与已履行释放分子之和恒等于有效定金整体分子 `effectiveDepositFifthFen * totalPart`。 -/
theorem art68_proportional_penalty_conserved (principalFen deliveredFen performedPart totalPart : Nat)
    (defeatsPurpose : Bool) (hLe : performedPart ≤ totalPart) :
    art68ProportionalPenaltyNum principalFen deliveredFen performedPart totalPart defeatsPurpose +
      art68PerformedReleasedNum principalFen deliveredFen performedPart totalPart defeatsPurpose =
      ContractDeposit.effectiveDepositFifthFen principalFen deliveredFen * totalPart := by
  cases defeatsPurpose with
  | true =>
    simp [art68ProportionalPenaltyNum, art68PerformedReleasedNum]
  | false =>
    simp only [art68ProportionalPenaltyNum, art68PerformedReleasedNum, Bool.false_eq_true, ↓reduceIte]
    rw [← Nat.mul_add, Nat.sub_add_cancel hLe]

/-- 解释第 68 条第 2 款目的落空悬崖定理：
只要存在正有效定金且已履行部分 `0 < performedPart ≤ totalPart`，未履行部分是否致使合同目的不能实现
将使定金罚则产生严格跃变，差额恰为已履行部分对应的有效定金分子 `effective * performedPart`。 -/
theorem art68_purpose_defeat_whole_vs_proportional_cliff
    (principalFen deliveredFen performedPart totalPart : Nat)
    (hEff : 0 < ContractDeposit.effectiveDepositFifthFen principalFen deliveredFen)
    (hPerfPos : 0 < performedPart) (hLe : performedPart ≤ totalPart) :
    art68ProportionalPenaltyNum principalFen deliveredFen performedPart totalPart false <
      art68ProportionalPenaltyNum principalFen deliveredFen performedPart totalPart true := by
  simp only [art68ProportionalPenaltyNum, Bool.false_eq_true, ↓reduceIte]
  have hSub : totalPart - performedPart < totalPart := by omega
  exact Nat.mul_lt_mul_of_pos_left hSub hEff

/-- 解释第 68 条第 3 款不可抗力阻却定理：因不可抗力致使合同不能履行的（存在不可抗力发生日），
非违约方主张适用定金罚则恒不获支持。 -/
theorem art68_force_majeure_bars_earnest_penalty (form : EarnestClauseForm)
    (claimantBreach counterpartyBreach : BreachSeverity)
    (fm : ForceMajeureExemption.ForceMajeureInput)
    (hFm : ForceMajeureExemption.hasForceMajeure fm = true) :
    earnestPenaltyEligible form claimantBreach counterpartyBreach fm = false := by
  simp [earnestPenaltyEligible, hFm]

/-- 解释第 64–65、67–68 条综合算例：
1. 损失 100,000 元（10,000,000 分）：违约金 130,000.00 元未超过 30% 参考线，130,000.01 元触发过高认定；
2. 合同标的 100,000 元、实交定金 25,000 元（依民法典第 586 条第 2 款有效定金封顶于 20,000 元即 10,000,000 五分之一分）：
   已履行 60%（60/100）且未致目的落空时，按 40% 适用定金罚则（分子 400,000,000，对应 8,000 元）；
   若剩余 40% 未履行致合同目的落空，则按整体 100% 适用（分子 1,000,000,000，对应 20,000 元）；
3. 押金未约定定金性质、双方根本违约、以及发生不可抗力时，定金罚则均被阻却；轻微违约方对抗根本违约方则保留资格。 -/
theorem art64_art68_integrated_remedy_concrete :
    let noFm : ForceMajeureExemption.ForceMajeureInput :=
      ⟨.total, false, false, none, none, none, none, none, none⟩
    let withFm : ForceMajeureExemption.ForceMajeureInput :=
      { noFm with forceMajeureDay := some 100 }
    LiquidatedDamagesAdjustment.isExcessiveLd 13_000_000 10_000_000 = false ∧
    LiquidatedDamagesAdjustment.isExcessiveLd 13_000_001 10_000_000 = true ∧
    earnestPenaltyEligible (.nonDepositLabel false) .none .fundamental noFm = false ∧
    earnestPenaltyEligible .earnestUnspecifiedSubtype .minor .fundamental noFm = true ∧
    earnestPenaltyEligible .breachEarnest .fundamental .fundamental noFm = false ∧
    earnestPenaltyEligible .breachEarnest .none .fundamental withFm = false ∧
    art68ProportionalPenaltyNum 10_000_000 2_500_000 60 100 false = 400_000_000 ∧
    art68ProportionalPenaltyNum 10_000_000 2_500_000 60 100 true = 1_000_000_000 := by
  decide

end CnLaw.Semantics.ContractGeneralInterpCore
