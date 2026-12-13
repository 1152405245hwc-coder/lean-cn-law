import CnLaw.Generated.CorpusDigests
import CnLaw.Generated.Social.LaborContractLaw
import CnLaw.Generated.Social.LaborDisputeInterp1
import CnLaw.Generated.Social.LaborDisputeInterp2
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.TextPosition
import CnLaw.Semantics.Social.LaborContract.Noncompete
import CnLaw.Semantics.Social.LaborContract.NoncompeteCompensation

/-!
# 《劳动争议司法解释（一）》竞业限制核心规则与《劳动合同法》主法联动核验

本模块依据《最高人民法院关于审理劳动争议案件适用法律问题的解释（一）》
（法释〔2020〕26号，2020年12月29日发布，2021年1月1日起施行，逐字语料见
`corpus/labor_dispute_interp1.md`）第 36–40 条，直接联动《中华人民共和国劳动合同法》
（2012年12月28日修正，2013年7月1日起施行，`corpus/labor_contract_law.md`）第 23–24 条，
并已核查《劳动争议司法解释（二）》（法释〔2025〕12号，2025年9月1日起施行，
`corpus/labor_dispute_interp2.md` 第 13–15、21 条，确认第 36–40 条持续有效且新增知悉接触门槛），
同时复用既有 `NoncompeteCompensation` 与 `LaborNoncompete` 模块，证成以下五大主法与司法解释联动结论：

1. **主法人员范围、二年期限上限与解释（二）知悉接触门控（《劳动合同法》第 23–24 条 + 解释（二）第 13 条）**：
   证成竞业限制期限超过 24 个月的超限部分剥离守恒（24 个月全额有效 vs 25 个月截断 1 个月），
   以及非保密岗位人员直接排除、名义负保密岗位但实际未知悉/接触商业秘密或知识产权保密事项者依解释（二）第 13 条
   可请求确认条款不生效的联动门控。
2. **默认 30% 月均工资与最低工资双底线（解释（一）第 36 条 ↔ 《劳动合同法》第 23 条）**：
   填补《劳动合同法》第 23 条第 2 款未写明“约定竞业限制但未约定经济补偿标准时如何处理”的立法空白。
   采用 `1/120` 分精确整数单位（零舍入误差），证成最低工资底线严格支配 30% 月均工资的精确充要条件为
   **离职前 12 个月总工资严格低于当地月最低工资的 40 倍**（即月均工资低于最低工资的 `10/3` 倍），
   同时遵循反隐藏冲突铁律，显性证成“双方约定了极低补偿额（低于最低工资）”时文义维持约定与参照第 36 条
   兜底重定之间的真实司法解释分歧（`interpretiveGap`）。
3. **三个月未付补偿的劳动者解除权与未约定补偿情形文本沉默（解释（一）第 38 条）**：
   桥接 `NoncompeteCompensation.article38Request`，证成 2 个月与 3 个月精确边界及“因用人单位原因”归责门控；
   同时依据反隐藏冲突铁律，揭示第 38 条原文写明“约定了竞业限制**和经济补偿**”，在“仅约定竞业限制、未约定补偿
   （第 36 条场景）且用人单位 3 个月未付”情形下，严格文义口径与目的扩张口径存在 `DisagreeOn` 解释分歧。
4. **用人单位单方解除与额外支付 3 个月补偿的剩余期限成本倒挂悬崖（解释（一）第 39 条 ↔ 《劳动合同法》第 24 条）**：
   完整建模此前未形式化的解释（一）第 39 条第 1、2 款：
   - 当剩余竞业限制期限 `≥ 3` 个月时，单方解除比履满全期严格节省 `(剩余月数 - 3)` 个月补偿，且文义口径与
     剩余期限封顶口径结果完全一致；
   - **关键结构悬崖**：当剩余期限仅剩 `1` 或 `2` 个月时，严格按第 39 条第 2 款文义额外支付 3 个月补偿，
     将导致提前解除的总支出**严格高于**不解除而履满全期的总支出（在 24 个月满期协议第 22/23 个月解除时
     总付月数甚至达到 25/26 个月，超过《劳动合同法》第 24 条 24 个月法定上限！），与按剩余期限封顶的实务裁判口径
     形成精确 `DisagreeOn` 分歧（`interpretiveGap`）。
5. **支付违约金后继续履行竞业限制（解释（一）第 40 条）**：
   证成劳动者违约支付违约金并不消灭用人单位在剩余期限内要求继续履行竞业限制义务的请求权。

计量口径：金额以自然数“分”（`fen`，1 元 = 100 分）或 `1/120` 分（`units120`，使得前 12 个月总工资的 30%
精确等于 `3 * twelveMonthWageFen`，零除法截断误差）计；期限统一以精确自然数“月”计。
-/

namespace CnLaw.Semantics.LaborDisputeInterpCore

open CnLaw

/-! ## 零、语料与法条段落锚点核验 -/

private def located (sec : Sec) (paragraph : Nat) : Bool :=
  (TextPosition.ofPath? Generated.corpusDigest? sec [paragraph]).isSome

/-- 本模块所引劳动争议司法解释（一）、（二）与《劳动合同法》条文全部锚定仓库已验语料摘要。 -/
theorem sources_exist :
    located Generated.LaborDisputeInterp1.sec_36 1 = true ∧
    located Generated.LaborDisputeInterp1.sec_36 2 = true ∧
    located Generated.LaborDisputeInterp1.sec_37 1 = true ∧
    located Generated.LaborDisputeInterp1.sec_38 1 = true ∧
    located Generated.LaborDisputeInterp1.sec_39 1 = true ∧
    located Generated.LaborDisputeInterp1.sec_39 2 = true ∧
    located Generated.LaborDisputeInterp1.sec_40 1 = true ∧
    located Generated.LaborContractLaw.sec_23 1 = true ∧
    located Generated.LaborContractLaw.sec_23 2 = true ∧
    located Generated.LaborContractLaw.sec_24 1 = true ∧
    located Generated.LaborContractLaw.sec_24 2 = true ∧
    located Generated.LaborDisputeInterp2.sec_13 1 = true ∧
    located Generated.LaborDisputeInterp2.sec_15 1 = true ∧
    located Generated.LaborDisputeInterp2.sec_21 1 = true := by
  decide

/-! ## 一、《劳动合同法》第 23–24 条人员范围、24 个月上限与解释（二）第 13 条联动 -/

/-- 《劳动合同法》第 24 条第 1 款竞业限制人员范围分类。 -/
inductive NoncompeteRole where
  /-- 高级管理人员。 -/
  | seniorExecutive
  /-- 高级技术人员。 -/
  | seniorTechnician
  /-- 其他负有保密义务的人员。 -/
  | otherConfidentialityStaff
  /-- 非上述三类之一般劳动者（法定不得适用竞业限制）。 -/
  | generalNonConfidentialStaff
  deriving DecidableEq, Repr

/-- 《劳动合同法》第 24 条第 1 款人员适格判定。 -/
def art24SubjectEligible : NoncompeteRole → Bool
  | .generalNonConfidentialStaff => false
  | _ => true

/-- 《劳动合同法》第 24 条第 2 款法定最高竞业限制期限（24 个月）。 -/
def art24MaxMonths : Nat := 24

/-- 依《劳动合同法》第 24 条第 2 款截断后的有效竞业限制月数。 -/
def art24EffectiveMonths (agreedMonths : Nat) : Nat :=
  min agreedMonths art24MaxMonths

/-- 超过《劳动合同法》第 24 条第 2 款 24 个月法定上限的无效超限月数。 -/
def art24InvalidExcessMonths (agreedMonths : Nat) : Nat :=
  agreedMonths - art24MaxMonths

/-- 联动《劳动合同法》第 24 条第 1 款与《劳动争议司法解释（二）》第 13 条第 1 款（`LaborNoncompete`）：
人员适格且实际知悉/接触商业秘密或知识产权保密事项时，竞业限制条款方具实质生效基础。 -/
def noncompeteSubstantivelyActive (role : NoncompeteRole) (clause : LaborNoncompete.Clause) : Bool :=
  art24SubjectEligible role && clause.exposed

/-- 《劳动合同法》第 24 条第 2 款期限拆分守恒与 24/25 个月精确边界定理：
任意约定期限恒等于法定有效月数与超限无效月数之和；24 个月全额有效，25 个月有效 24 个月且剥离 1 个月。 -/
theorem art24_term_cap_conserved_and_boundary (agreedMonths : Nat) :
    art24EffectiveMonths agreedMonths + art24InvalidExcessMonths agreedMonths = agreedMonths ∧
    art24EffectiveMonths agreedMonths ≤ 24 ∧
    art24EffectiveMonths 24 = 24 ∧
    art24EffectiveMonths 25 = 24 ∧
    art24InvalidExcessMonths 25 = 1 := by
  unfold art24EffectiveMonths art24InvalidExcessMonths art24MaxMonths
  omega

/-- 联动《劳动合同法》第 24 条第 1 款与解释（二）第 13 条：
非保密岗位人员直接排除；即便是名义高级技术人员，若未知悉且未接触任何商业秘密与知识产权保密事项，
条款不具实质生效基础，且劳动者请求确认不生效时 `LaborNoncompete.support` 恒返回 `.nonEffect`。 -/
theorem art24_and_interp2_art13_exposure_gate (months : Nat) (clause : LaborNoncompete.Clause) :
    noncompeteSubstantivelyActive .generalNonConfidentialStaff clause = false ∧
    let unexposed : LaborNoncompete.Clause := ⟨months, ⟨false, false⟩, ⟨false, false⟩⟩
    noncompeteSubstantivelyActive .seniorTechnician unexposed = false ∧
    LaborNoncompete.support unexposed ⟨true, false⟩ false = .nonEffect := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [noncompeteSubstantivelyActive, art24SubjectEligible, LaborNoncompete.Clause.exposed,
      LaborNoncompete.Exposure.any]
  · exact LaborNoncompete.unexposed_any_term months false false

/-! ## 二、解释（一）第 36 条 30% 月均工资与最低工资双底线及低约定额解释张力 -/

/-- 解释（一）第 36 条第 1、2 款默认按月经济补偿精确数值（单位：`1/120` 分，零舍入误差）：
- 前 12 个月总工资 `twelveMonthWageFen`（分）的月均 30% 精确等于 `3 * twelveMonthWageFen`（1/120 分）；
- 劳动合同履行地月最低工资标准 `localMinWageFen`（分）精确等于 `120 * localMinWageFen`（1/120 分）；
- 二者取较大值即落实第 36 条第 2 款最低工资兜底。 -/
def art36DefaultMonthlyUnits (twelveMonthWageFen localMinWageFen : Nat) : Nat :=
  max (3 * twelveMonthWageFen) (120 * localMinWageFen)

/-- 桥接既有 `NoncompeteCompensation.monthly`：本模块第 36 条默认双底线函数与全国未约定补偿入口逐点恒等。 -/
theorem art36_bridges_noncompete_compensation (twelveMonthWageFen localMinWageFen : Nat) :
    NoncompeteCompensation.monthly .national .absent twelveMonthWageFen localMinWageFen =
      some (art36DefaultMonthlyUnits twelveMonthWageFen localMinWageFen) := by
  unfold NoncompeteCompensation.monthly art36DefaultMonthlyUnits
  rw [Nat.mul_comm localMinWageFen 120]

/-- 解释（一）第 36 条双底线支配定理：默认月补偿恒同时不低于前 12 个月月均工资的 30% 与当地月最低工资标准。 -/
theorem art36_dominates_both_floors (twelveMonthWageFen localMinWageFen : Nat) :
    3 * twelveMonthWageFen ≤ art36DefaultMonthlyUnits twelveMonthWageFen localMinWageFen ∧
    120 * localMinWageFen ≤ art36DefaultMonthlyUnits twelveMonthWageFen localMinWageFen := by
  unfold art36DefaultMonthlyUnits
  omega

/-- 解释（一）第 36 条最低工资兜底触发的精确交叉点定理：
当地月最低工资标准严格高于前 12 个月月均工资 30%，**当且仅当**前 12 个月总工资严格低于
当地月最低工资标准的 40 倍（即月均工资低于最低工资的 `10/3` 倍）；
在 `40 * minWage` 处恰为临界平衡点，低 1 分由最低工资兜底，高 1 分由 30% 月均工资支配。 -/
theorem art36_minimum_wage_crossover_iff (twelveMonthWageFen localMinWageFen : Nat) :
    (3 * twelveMonthWageFen < 120 * localMinWageFen ↔
      twelveMonthWageFen < 40 * localMinWageFen) ∧
    art36DefaultMonthlyUnits (40 * localMinWageFen) localMinWageFen = 120 * localMinWageFen ∧
    art36DefaultMonthlyUnits (40 * localMinWageFen + 1) localMinWageFen =
      120 * localMinWageFen + 3 := by
  unfold art36DefaultMonthlyUnits
  omega

/-- 解释（一）第 36 条单调性：前 12 个月总工资或当地最低工资标准不减时，默认月补偿单调不减。 -/
theorem art36_monotone_in_wages_and_min_wage (w1 w2 m1 m2 : Nat)
    (hw : w1 ≤ w2) (hm : m1 ≤ m2) :
    art36DefaultMonthlyUnits w1 m1 ≤ art36DefaultMonthlyUnits w2 m2 := by
  unfold art36DefaultMonthlyUnits
  omega

/-- 解释（一）第 36 条低额约定补偿的解释张力（反隐藏冲突显性化，`interpretiveGap`）：
第 36 条原文以“未约定……经济补偿”为适用前提。当用人单位与劳动者虽有约定、但约定月补偿 `agreedFen`
严格低于当地最低工资标准（`agreedFen < localMinWageFen`）时：
- 文义维持有效约定（`NoncompeteCompensation.AmountClause.valid agreedFen`）仅支持 `120 * agreedFen`；
- 司法实务认定约定显失公平/无效而转引第 36 条兜底（`.setAsideWithFallback`）则支持 `art36DefaultMonthlyUnits`，
  后者严格大于前者。 -/
theorem art36_low_agreed_amount_divergence (agreedFen twelveMonthWageFen localMinWageFen : Nat)
    (hLow : agreedFen < localMinWageFen) :
    NoncompeteCompensation.monthly .national (.valid agreedFen) twelveMonthWageFen localMinWageFen =
      some (agreedFen * 120) ∧
    NoncompeteCompensation.monthly .national .setAsideWithFallback twelveMonthWageFen localMinWageFen =
      some (art36DefaultMonthlyUnits twelveMonthWageFen localMinWageFen) ∧
    agreedFen * 120 < art36DefaultMonthlyUnits twelveMonthWageFen localMinWageFen := by
  refine ⟨rfl, ?_, ?_⟩
  · unfold NoncompeteCompensation.monthly art36DefaultMonthlyUnits
    rw [Nat.mul_comm localMinWageFen 120]
  · unfold art36DefaultMonthlyUnits
    omega

/-! ## 三、解释（一）第 38 条三个月未付补偿解除权与未约定补偿文本沉默 -/

/-- 解释（一）第 38 条适用范围的两种解释口径（反隐藏冲突并列建模）：
- `literalAgreedCompOnly`：严格依第 38 条“约定了竞业限制和经济补偿”文义，要求原合同明确约定补偿；
- `teleologicalIncludesArt36Default`：目的扩张，将已依第 36 条确定法定默认补偿的竞业限制纳入第 38 条解除权。 -/
inductive Art38ScopeReading where
  | literalAgreedCompOnly
  | teleologicalIncludesArt36Default
  deriving DecidableEq, Repr

/-- 解释（一）第 38 条劳动者解除竞业限制约定请求权判定。 -/
def evalArt38Rescission (reading : Art38ScopeReading)
    (validNoncompete agreedCompensation employerCaused : Bool) (unpaidMonths : Nat) : Bool :=
  let compGate := match reading with
    | .literalAgreedCompOnly => agreedCompensation
    | .teleologicalIncludesArt36Default => true
  validNoncompete && compGate && employerCaused && decide (3 ≤ unpaidMonths)

/-- 当双方明确约定了经济补偿（`agreedCompensation = true`）时，两种解释口径结果完全一致，
且与既有 `NoncompeteCompensation.article38Request` 逐点恒等。 -/
theorem art38_bridges_existing_when_comp_agreed (reading : Art38ScopeReading)
    (validNoncompete employerCaused : Bool) (unpaidMonths : Nat) :
    evalArt38Rescission reading validNoncompete true employerCaused unpaidMonths =
      NoncompeteCompensation.article38Request validNoncompete employerCaused unpaidMonths := by
  cases reading <;> cases validNoncompete <;> cases employerCaused <;>
    simp [evalArt38Rescission, NoncompeteCompensation.article38Request]

/-- 解释（一）第 38 条 2/3 个月精确边界与用人单位归责门控定理：
1. 未付满 2 个月不触发解除权；
2. 未付满 3 个月但非因用人单位原因（例如劳动者拒绝提供收款账户）不触发解除权；
3. 约定有效且因用人单位原因满 3 个月未付，解除请求成立。 -/
theorem art38_three_month_exact_boundary_and_attribution (reading : Art38ScopeReading)
    (validNoncompete employerCaused : Bool) :
    evalArt38Rescission reading validNoncompete true employerCaused 2 = false ∧
    evalArt38Rescission reading validNoncompete true false 3 = false ∧
    evalArt38Rescission reading true true true 3 = true := by
  cases reading <;> cases validNoncompete <;> cases employerCaused <;> decide

/-- 解释（一）第 38 条未约定补偿场景的解释对比定理（内核 `CnLaw.Interpretation.DisagreeOn`）：
在合同约定竞业限制但未约定经济补偿（第 36 条场景）、劳动合同已解除且因用人单位原因 3 个月未支付任何补偿时，
严格文义口径与目的扩张口径给出截然相反的解除权结论
（本条系司法解释适用范围之法学复核议题，专题阶段暂不作为自动扫雷缺陷条目入库，以免误归为主法第 38 条）。 -/
theorem art38_omitted_compensation_interpretive_divergence :
    CnLaw.Interpretation.DisagreeOn
      (fun unpaidMonths : Nat => 3 ≤ unpaidMonths)
      (fun m => evalArt38Rescission .literalAgreedCompOnly true false true m = true)
      (fun m => evalArt38Rescission .teleologicalIncludesArt36Default true false true m = true) := by
  refine ⟨3, Nat.le_refl 3, Or.inr ⟨by decide, by decide⟩⟩

/-! ## 四、解释（一）第 39 条单方解除与额外 3 个月补偿的剩余期限成本倒挂悬崖（含第 40 条） -/

/-- 解释（一）第 39 条第 2 款额外支付 3 个月经济补偿在剩余期限不足 3 个月时的两种解释口径：
- `literalAlwaysThreeMonths`：严格依第 39 条第 2 款文义，解除时一律额外支付 3 个月补偿；
- `cappedAtRemainingTerm`：实务限缩口径，额外支付月数不超过协议尚余有效竞业限制月数（防止超过原定或 24 个月总上限）。 -/
inductive Art39ExtraMonthsReading where
  | literalAlwaysThreeMonths
  | cappedAtRemainingTerm
  deriving DecidableEq, Repr

/-- 解释（一）第 39 条第 1、2 款：在法定有效竞业限制期限（受《劳动合同法》第 24 条 24 个月封顶）内，
已履行 `elapsedMonths` 个月时用人单位单方请求解除竞业限制协议，返回需额外支付的补偿月数。
若协议已届满（`art24EffectiveMonths agreedMonths ≤ elapsedMonths`），返回 `none`（失效封闭）。 -/
def art39ExtraMonths (reading : Art39ExtraMonthsReading) (agreedMonths elapsedMonths : Nat) :
    Option Nat :=
  let eff := art24EffectiveMonths agreedMonths
  if elapsedMonths < eff then
    match reading with
    | .literalAlwaysThreeMonths => some 3
    | .cappedAtRemainingTerm => some (min 3 (eff - elapsedMonths))
  else
    none

/-- 用人单位在第 `elapsedMonths` 个月单方解除时，已履行月数与额外支付月数合计总应付月数。 -/
def art39TotalPaidMonths (reading : Art39ExtraMonthsReading) (agreedMonths elapsedMonths : Nat) :
    Option Nat :=
  (art39ExtraMonths reading agreedMonths elapsedMonths).map (elapsedMonths + ·)

/-- 解释（一）第 39 条总应付金额（单位：`1/120` 分）：将合计月数乘以按月补偿基数 `monthlyUnits`。 -/
def art39TotalPayoutUnits (reading : Art39ExtraMonthsReading)
    (agreedMonths elapsedMonths monthlyUnits : Nat) : Option Nat :=
  (art39TotalPaidMonths reading agreedMonths elapsedMonths).map (· * monthlyUnits)

/-- 解释（一）第 39 条届满失效封闭定理：有效竞业限制期已届满后，不再适用第 39 条“在竞业限制期限内”解除规则。 -/
theorem art39_expired_agreement_fail_closed (reading : Art39ExtraMonthsReading)
    (agreedMonths elapsedMonths : Nat)
    (hExp : art24EffectiveMonths agreedMonths ≤ elapsedMonths) :
    art39ExtraMonths reading agreedMonths elapsedMonths = none ∧
    art39TotalPaidMonths reading agreedMonths elapsedMonths = none := by
  have hNotLt : ¬ elapsedMonths < art24EffectiveMonths agreedMonths := by omega
  simp [art39ExtraMonths, art39TotalPaidMonths, hNotLt]

/-- 解释（一）第 39 条剩余期限 `≥ 3` 个月时双口径一致与成本节省定理：
只要剩余有效月数不少于 3 个月（`elapsedMonths + 3 ≤ art24EffectiveMonths agreedMonths`）：
1. 严格文义口径与剩余期限封顶口径结果完全一致，总应付月数均为 `elapsedMonths + 3`；
2. 单方提前解除的总应付金额不超过履满全期，且与履满全期之差恰为 `(剩余月数 - 3) * monthlyUnits`。 -/
theorem art39_at_least_three_remaining_agrees_and_saves
    (agreedMonths elapsedMonths monthlyUnits : Nat)
    (hRem : elapsedMonths + 3 ≤ art24EffectiveMonths agreedMonths) :
    let eff := art24EffectiveMonths agreedMonths
    art39TotalPaidMonths .literalAlwaysThreeMonths agreedMonths elapsedMonths =
      some (elapsedMonths + 3) ∧
    art39TotalPaidMonths .cappedAtRemainingTerm agreedMonths elapsedMonths =
      some (elapsedMonths + 3) ∧
    (elapsedMonths + 3) * monthlyUnits + (eff - elapsedMonths - 3) * monthlyUnits =
      eff * monthlyUnits := by
  have hLt : elapsedMonths < art24EffectiveMonths agreedMonths := by omega
  have hMin : min 3 (art24EffectiveMonths agreedMonths - elapsedMonths) = 3 := by omega
  refine ⟨?_, ?_, ?_⟩
  · simp [art39TotalPaidMonths, art39ExtraMonths, hLt]
  · simp [art39TotalPaidMonths, art39ExtraMonths, hLt, hMin]
  · rw [← Nat.add_mul]
    congr 1
    omega

/-- 解释（一）第 39 条核心结构悬崖：剩余期限不足 3 个月（1 或 2 个月）时的成本倒挂与突破 24 个月上限！
当 `0 < eff - elapsedMonths < 3` 且月补偿为正（`0 < monthlyUnits`）时：
1. 按第 39 条第 2 款严格文义额外支付 3 个月，提前解除总支出 `(elapsedMonths + 3) * monthlyUnits`
   **严格大于**不解除而履满全期的总支出 `eff * monthlyUnits`（提前放行反比继续限制更贵！）；
2. 若原约定已满《劳动合同法》第 24 条 24 个月上限（`agreedMonths = 24`）且在第 22 或 23 个月解除，
   文义口径总支付月数达 25 或 26 个月，严格超出 24 个月法定最长竞业限制期；
3. 按剩余期限封顶口径则恒等于全期总支出 `eff * monthlyUnits`，从而与文义口径构成精确分歧。 -/
theorem art39_short_remaining_term_cost_inversion
    (agreedMonths elapsedMonths monthlyUnits : Nat)
    (hLt : elapsedMonths < art24EffectiveMonths agreedMonths)
    (hShort : art24EffectiveMonths agreedMonths < elapsedMonths + 3)
    (hUnit : 0 < monthlyUnits) :
    let eff := art24EffectiveMonths agreedMonths
    art39TotalPayoutUnits .literalAlwaysThreeMonths agreedMonths elapsedMonths monthlyUnits =
      some ((elapsedMonths + 3) * monthlyUnits) ∧
    art39TotalPayoutUnits .cappedAtRemainingTerm agreedMonths elapsedMonths monthlyUnits =
      some (eff * monthlyUnits) ∧
    eff * monthlyUnits < (elapsedMonths + 3) * monthlyUnits := by
  have hMin : min 3 (art24EffectiveMonths agreedMonths - elapsedMonths) =
      art24EffectiveMonths agreedMonths - elapsedMonths := by omega
  have hAdd : elapsedMonths + (art24EffectiveMonths agreedMonths - elapsedMonths) =
      art24EffectiveMonths agreedMonths := by omega
  refine ⟨?_, ?_, ?_⟩
  · simp [art39TotalPayoutUnits, art39TotalPaidMonths, art39ExtraMonths, hLt]
  · simp [art39TotalPayoutUnits, art39TotalPaidMonths, art39ExtraMonths, hLt, hMin, hAdd]
  · exact Nat.mul_lt_mul_of_pos_right hShort hUnit

/-- 解释（一）第 39 条双口径对比定理（内核 `CnLaw.Interpretation.DisagreeOn`）：
在 24 个月竞业限制协议已履行 22 个月（仅剩 2 个月）时，严格文义额外 3 个月口径与剩余期限封顶口径
对“总支付月数是否不超过 24 个月”给出相反结论
（本条系司法解释剩余期限适用边界之法学复核议题，专题阶段暂不作为自动扫雷缺陷条目入库，以免误归为主法第 39 条）。 -/
theorem art39_short_remaining_interpretive_divergence :
    CnLaw.Interpretation.DisagreeOn
      (fun elapsed : Nat => elapsed < art24EffectiveMonths 24)
      (fun elapsed =>
        art39TotalPaidMonths .literalAlwaysThreeMonths 24 elapsed = some 24)
      (fun elapsed =>
        art39TotalPaidMonths .cappedAtRemainingTerm 24 elapsed = some 24) := by
  refine ⟨22, by decide, Or.inr ⟨by decide, by decide⟩⟩

/-- 解释（一）第 40 条：劳动者违反竞业限制约定并支付违约金后，用人单位要求继续履行竞业限制义务的资格判定。
支付违约金不消灭剩余有效期限内的继续履行义务（同时联动解释（二）第 15 条返还已付补偿另案核验）。 -/
def art40ContinuedPerformanceSupported (validNoncompete breachPenaltyPaid : Bool)
    (agreedMonths elapsedMonths : Nat) : Bool :=
  let _ := breachPenaltyPaid
  validNoncompete && decide (elapsedMonths < art24EffectiveMonths agreedMonths)

/-- 解释（一）第 40 条违约金不替代继续履行定理：
只要竞业限制协议有效且尚在法定 24 个月有效期限内，劳动者是否已支付违约金不影响用人单位请求继续履行的权利。 -/
theorem art40_breach_penalty_does_not_extinguish_continued_performance
    (agreedMonths elapsedMonths : Nat) (hRem : elapsedMonths < art24EffectiveMonths agreedMonths) :
    art40ContinuedPerformanceSupported true true agreedMonths elapsedMonths = true ∧
    art40ContinuedPerformanceSupported true false agreedMonths elapsedMonths = true := by
  simp [art40ContinuedPerformanceSupported, hRem]

/-- 综合具体算例（覆盖《劳动合同法》第 23–24 条及解释（一）第 36、38、39、40 条全部关键边界）：
1. 第 24 条：约定 30 个月竞业限制依法截断为 24 个月、剥离 6 个月；
2. 第 36 条：当地月最低工资 2,500 元（250,000 分），精确交叉点为前 12 个月总工资 100,000 元（10,000,000 分）：
   - 前 12 个月总工资 99,999.99 元（9,999,999 分）时，30% 为 `29,999,997` 单位，由最低工资 `30,000,000` 单位兜底；
   - 前 12 个月总工资 100,000.01 元（10,000,001 分）时，由 30% 月均工资 `30,000,003` 单位支配；
3. 第 38 条：已约定补偿时 2 个月未付不可解除、3 个月因单位原因未付可解除；未约定补偿时文义口径 `false` vs 目的口径 `true`；
4. 第 39 条：24 个月协议于第 6 个月解除共付 9 个月（省 15 个月），第 21 个月解除共付 24 个月（持平），
   第 22 个月解除按文义共付 25 个月（突破 24 个月上限且比履满全期多付 1 个月！）vs 封顶口径 24 个月；
5. 第 40 条：第 10 个月违约并支付违约金后，仍须在剩余期限内继续履行。 -/
theorem labor_dispute_interp_integrated_concrete :
    art24EffectiveMonths 30 = 24 ∧
    art24InvalidExcessMonths 30 = 6 ∧
    art36DefaultMonthlyUnits 9_999_999 250_000 = 30_000_000 ∧
    art36DefaultMonthlyUnits 10_000_000 250_000 = 30_000_000 ∧
    art36DefaultMonthlyUnits 10_000_001 250_000 = 30_000_003 ∧
    evalArt38Rescission .literalAgreedCompOnly true true true 2 = false ∧
    evalArt38Rescission .literalAgreedCompOnly true true true 3 = true ∧
    evalArt38Rescission .literalAgreedCompOnly true false true 3 = false ∧
    evalArt38Rescission .teleologicalIncludesArt36Default true false true 3 = true ∧
    art39TotalPaidMonths .literalAlwaysThreeMonths 24 6 = some 9 ∧
    art39TotalPaidMonths .literalAlwaysThreeMonths 24 21 = some 24 ∧
    art39TotalPaidMonths .literalAlwaysThreeMonths 24 22 = some 25 ∧
    art39TotalPaidMonths .cappedAtRemainingTerm 24 22 = some 24 ∧
    art39TotalPaidMonths .literalAlwaysThreeMonths 24 24 = none ∧
    art40ContinuedPerformanceSupported true true 24 10 = true := by
  decide

end CnLaw.Semantics.LaborDisputeInterpCore
