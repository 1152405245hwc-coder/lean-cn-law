import CnLaw.Generated.CivilCommercial.CivilCodeFamily
import CnLaw.Generated.CivilCommercial.CivilCodeFamilyInterp1
import CnLaw.Generated.CivilCommercial.CivilCodeGeneral
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.TextPosition
import CnLaw.Semantics.CivilCommercial.Family.ChildSupportRatio
import CnLaw.Semantics.CivilCommercial.Family.HiddenCommonPropertyPenalty
import CnLaw.Semantics.CivilCommercial.Family.SpousalJointDebt

/-!
# 《婚姻家庭编解释（一）》核心可执行语义与民法典主法联动核验

本模块依据《最高人民法院关于适用〈中华人民共和国民法典〉婚姻家庭编的解释（一）》
（法释〔2020〕22号，2020年12月25日通过，2021年1月1日起施行，逐字语料见
`corpus/civil_code_family_interp1.md`）第 33–36、49、53、83–84 条，并已核查
《婚姻家庭编解释（二）》（法释〔2025〕1号，2025年2月1日起施行，`corpus/civil_code_family_interp2.md`）
确认上述条款持续有效、未被废止；同时直接联动《中华人民共和国民法典》（2021年1月1日起施行，
`corpus/civil_code_family.md` 与 `corpus/civil_code_general.md`）第 188、1060、1064、1085、1092 条，
并桥接既有 `ChildSupportRatio`、`HiddenCommonPropertyPenalty` 与 `SpousalJointDebt` 模块，
证成以下三大核心规范联动与结构边界：

1. **子女抚养费比例标准、三子女结构性挤压与年龄截止边界（解释第 49、53 条 ↔ 民法典第 1085 条）**：
   填补民法典第 1085 条“由人民法院判决”缺乏数值比例基准的空白，复用 `ChildSupportRatio` 精确交叉相乘核验，
   证成单子女 20%–30% 与多子女 50% 上限的结构互动：2 名子女按每人 20%（合计 40%）可行而按每人 30%（合计 60%）
   必然破顶；当子女人数 `≥ 3` 且月收入为正时，**在一般 50% 总额上限内数学上不可能使每名子女均达到单子女 20% 下限**
   （结构性政策平衡 `constructiveLeave`，须由第 49 条第 4 款特殊情况条款调节）；同时刻画第 53 条 16 周岁与 18 周岁
   给付期限双阈值。
2. **离婚后隐藏/侵占共同财产 3 年诉讼时效、20 年最长保护期张力与遗漏财产非时效分流（解释第 83–84 条 ↔ 民法典第 1092、188 条）**：
   直接补齐 `HiddenCommonPropertyPenalty` 显性留白的解释第 84 条 3 年（36 个月）发现起算时效，证明第 36 个月与
   第 37 个月的精确边界；严格遵循反隐藏冲突铁律，借助 `CnLaw.Interpretation.DisagreeOn` 并列建模“仅依第 84 条
   从发现之日起算 3 年”与“叠加民法典第 188 条第 2 款自权利受损（离婚）之日起 20 年（240 个月）最长保护期”两种口径，
   证成离婚 20 年后方才发现隐藏财产时的真实法学解释分歧（`interpretiveGap`）；并对照第 83 条普通遗漏未分割财产
   在 3 年期限届满后仍可主张分割的制度不对称。
3. **夫妻共同债务共签/家事代理边界与婚前、离婚、丧偶延展规则（解释第 33–36 条 ↔ 民法典第 1060、1064 条）**：
   桥接 `SpousalJointDebt.assess`（民法典第 1064 条 + 解释第 34 条排除规则），补全：
   - 民法典第 1060 条第 2 款：夫妻内部对日常家事代理权的限制**不得对抗善意相对人**（善意相对人不变性 vs 恶意相对人阻却）；
   - 解释第 33 条：婚前个人债务原则上排除共同债务，仅在债权人举证用于婚后家庭共同生活时转化（婚前一日 vs 婚后一日举证倒置悬崖）；
   - 解释第 35 条：离婚协议或生效裁判对共同债务的内部划分**不得对抗外部债权人**，且一方超额清偿后向另一方内部追偿
     精确满足“内部应担份额 + 内部追偿额 = 实际清偿额”守恒；
   - 解释第 36 条：夫妻一方死亡时，生存一方仍须就婚姻存续期间共同债务对外承担清偿责任。

计量口径：金额以自然数“分”（`fen`，1 元 = 100 分）表示；诉讼时效与最长保护期以精确自然数“月”
（3 年 = 36 个月，20 年 = 240 个月，消除闰年折算模糊）表示；个案日历闰日与事实举证由外部提供。
-/

namespace CnLaw.Semantics.MarriageInterpCore

open CnLaw

/-! ## 零、语料与法条段落锚点核验 -/

private def located (sec : Sec) (paragraph : Nat) : Bool :=
  (TextPosition.ofPath? Generated.corpusDigest? sec [paragraph]).isSome

/-- 本模块所引婚姻家庭编解释（一）与民法典总则编、婚姻家庭编条文均锚定仓库已验语料摘要。 -/
theorem sources_exist :
    located Generated.CivilCodeFamilyInterp1.sec_33 1 = true ∧
    located Generated.CivilCodeFamilyInterp1.sec_34 1 = true ∧
    located Generated.CivilCodeFamilyInterp1.sec_34 2 = true ∧
    located Generated.CivilCodeFamilyInterp1.sec_35 1 = true ∧
    located Generated.CivilCodeFamilyInterp1.sec_35 2 = true ∧
    located Generated.CivilCodeFamilyInterp1.sec_36 1 = true ∧
    located Generated.CivilCodeFamilyInterp1.sec_49 2 = true ∧
    located Generated.CivilCodeFamilyInterp1.sec_49 3 = true ∧
    located Generated.CivilCodeFamilyInterp1.sec_49 4 = true ∧
    located Generated.CivilCodeFamilyInterp1.sec_53 1 = true ∧
    located Generated.CivilCodeFamilyInterp1.sec_53 2 = true ∧
    located Generated.CivilCodeFamilyInterp1.sec_83 1 = true ∧
    located Generated.CivilCodeFamilyInterp1.sec_84 1 = true ∧
    located Generated.CivilCodeFamily.sec_1060 1 = true ∧
    located Generated.CivilCodeFamily.sec_1060 2 = true ∧
    located Generated.CivilCodeFamily.sec_1064 1 = true ∧
    located Generated.CivilCodeFamily.sec_1064 2 = true ∧
    located Generated.CivilCodeFamily.sec_1085 1 = true ∧
    located Generated.CivilCodeFamily.sec_1092 1 = true ∧
    located Generated.CivilCodeGeneral.sec_188 1 = true ∧
    located Generated.CivilCodeGeneral.sec_188 2 = true := by
  decide

/-! ## 一、子女抚养费比例边界、三子女压缩悬崖与给付期限（解释第 49、53 条 ↔ 民法典第 1085 条） -/

/-- 解释第 49 条第 2 款两子女对照定理：
对任意正整元月收入 `100 * k` 分（`k > 0`），负担 2 名子女时：
- 每人按单子女下限 20% 合计 `40 * k` 分，符合 50% 一般上限；
- 每人按单子女上限 30% 合计 `60 * k` 分，严格突破 50% 一般上限（须援引第 49 条第 4 款特殊情况）。 -/
theorem art49_two_children_twenty_feasible_thirty_infeasible (k : Nat) (hk : 0 < k) :
    ChildSupportRatio.withinMultiChildCap (100 * k) (2 * (20 * k)) = true ∧
    ChildSupportRatio.withinMultiChildCap (100 * k) (2 * (30 * k)) = false := by
  simp [ChildSupportRatio.withinMultiChildCap]
  omega

/-- 解释第 49 条第 2 款三子女结构性挤压定理（`constructiveLeave` 政策上限数学刻画）：
对任意正数月总收入 `incomeFen > 0` 及子女人数 `childCount ≥ 3`，只要每名子女分得的抚养费 `perChildFen`
均不低于单子女一般下限 20%（`incomeFen * 20 ≤ perChildFen * 100`），则总抚养费 `childCount * perChildFen`
必然严格超过月总收入 50% 的一般总额上限（`withinMultiChildCap = false`）。
即：三孩及以上家庭无法在不突破 50% 总上限的前提下为每名子女维持单子女 20% 基线。 -/
theorem art49_three_child_per_child_compression (childCount incomeFen perChildFen : Nat)
    (hChildren : 3 ≤ childCount) (hInc : 0 < incomeFen)
    (hPerChildFloor : incomeFen * 20 ≤ perChildFen * 100) :
    ChildSupportRatio.withinMultiChildCap incomeFen (childCount * perChildFen) = false := by
  simp only [ChildSupportRatio.withinMultiChildCap, decide_eq_false_iff_not, Nat.not_le]
  have hMul : 3 * (perChildFen * 100) ≤ childCount * (perChildFen * 100) :=
    Nat.mul_le_mul_right (perChildFen * 100) hChildren
  have hFloor3 : 3 * (incomeFen * 20) ≤ 3 * (perChildFen * 100) :=
    Nat.mul_le_mul_left 3 hPerChildFloor
  have hAssoc : childCount * perChildFen * 100 = childCount * (perChildFen * 100) :=
    Nat.mul_assoc childCount perChildFen 100
  rw [hAssoc]
  omega

/-- 桥接 `ChildSupportRatio.evalChildSupport` 与给付方自留底线守恒：
凡依第 49 条第 2、3 款判定为符合一般比例（`.withinGeneralRatio`）的方案，
无论是单子女（20%–30%）还是多子女（≤50%），均满足收入拆分守恒且给付方自留不低于抚养费总额。 -/
theorem art49_general_ratio_preserves_payer_subsistence (c : ChildSupportRatio.ChildSupportCase)
    (inc sup : Nat)
    (hInc : c.monthlyBaseIncomeFen = some inc)
    (hSup : c.proposedSupportFen = some sup)
    (hOk : ChildSupportRatio.evalChildSupport c = .withinGeneralRatio) :
    sup + ChildSupportRatio.retainedIncomeFen inc sup = inc ∧
    sup ≤ ChildSupportRatio.retainedIncomeFen inc sup := by
  have hMulti : ChildSupportRatio.withinMultiChildCap inc sup = true := by
    unfold ChildSupportRatio.evalChildSupport at hOk
    by_cases hZero : (c.childCount == 0) = true
    · simp [hZero] at hOk
    · simp only [hZero, hInc, hSup] at hOk
      cases hSp : c.hasSpecialCircumstance
      · simp only [hSp, Bool.false_eq_true, ↓reduceIte] at hOk
        by_cases hOne : (c.childCount == 1) = true
        · simp only [hOne, ↓reduceIte] at hOk
          cases hSingle : ChildSupportRatio.withinSingleChildRange inc sup
          · simp [hSingle] at hOk
          · exact ChildSupportRatio.art49_single_child_within_multi_cap inc sup hSingle
        · simp only [hOne] at hOk
          cases hM : ChildSupportRatio.withinMultiChildCap inc sup
          · simp [hM] at hOk
          · rfl
      · simp [hSp] at hOk
  exact ⟨ChildSupportRatio.art49_income_split_conserved inc sup hMulti,
    ChildSupportRatio.art49_payer_retains_at_least_half inc sup hMulti⟩

/-- 解释第 53 条：子女抚养费给付期限审查结论。 -/
inductive Art53DurationVerdict where
  /-- 未满 16 周岁，或已满 16 周岁不满 18 周岁但未同时具备劳动自给条件：父母仍负一般给付义务。 -/
  | supportContinues
  /-- 已满 16 周岁不满 18 周岁，以其劳动收入为主要生活来源且能维持当地一般生活水平：父母可停止给付（第 53 条第 2 款）。 -/
  | earlyCessationPermitted
  /-- 年满 18 周岁且无不能独立生活情形：一般给付期限届满（第 53 条第 1 款）。 -/
  | generalExpiryAtEighteen
  /-- 年满 18 周岁但属于不能独立生活的成年子女（如尚在校接受高中及其以下学历教育或丧失劳动能力等）：可依法继续主张。 -/
  | extendedForDependentAdult
  deriving DecidableEq, Repr

/-- 解释第 53 条给付期限判定（年龄以已满周岁计）。 -/
def evalArt53Duration (ageYears : Nat)
    (laborIncomePrimary meetsLocalLivingStandard unableToLiveIndependently : Bool) :
    Art53DurationVerdict :=
  if ageYears < 16 then
    .supportContinues
  else if ageYears < 18 then
    if laborIncomePrimary && meetsLocalLivingStandard then
      .earlyCessationPermitted
    else
      .supportContinues
  else if unableToLiveIndependently then
    .extendedForDependentAdult
  else
    .generalExpiryAtEighteen

/-- 解释第 53 条 16 周岁与 18 周岁双阈值充要定理：
1. 未满 16 周岁即便有劳动收入，父母亦不得依第 53 条第 2 款停止给付；
2. 已满 16 周岁不满 18 周岁允许提前停止给付，当且仅当“以劳动收入为主要生活来源”与“能维持当地一般生活水平”兼具；
3. 年满 18 周岁一般期限届满，但不能独立生活的成年子女不因此直接丧失救济通道。 -/
theorem art53_age_sixteen_and_eighteen_boundaries (age : Nat) (p m dep : Bool) :
    (age < 16 → evalArt53Duration age p m dep = .supportContinues) ∧
    (16 ≤ age → age < 18 →
      (evalArt53Duration age p m dep = .earlyCessationPermitted ↔ p = true ∧ m = true)) ∧
    (18 ≤ age → evalArt53Duration age p m false = .generalExpiryAtEighteen ∧
      evalArt53Duration age p m true = .extendedForDependentAdult) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h16
    simp [evalArt53Duration, h16]
  · intro hGe16 hLt18
    have hNot16 : ¬ age < 16 := by omega
    cases p <;> cases m <;> simp [evalArt53Duration, hNot16, hLt18]
  · intro hGe18
    have hNot16 : ¬ age < 16 := by omega
    have hNot18 : ¬ age < 18 := by omega
    simp [evalArt53Duration, hNot16, hNot18]

/-! ## 二、离婚后隐藏财产 3 年诉讼时效、20 年最长保护期张力与遗漏财产分流（解释第 83–84 条） -/

/-- 解释第 84 条 3 年诉讼时效期间（精确月数：36 个月）。 -/
def art84LimitationMonths : Nat := 36

/-- 《民法典》第 188 条第 2 款 20 年最长权利保护期间（精确月数：240 个月）。 -/
def art188LongStopMonths : Nat := 240

/-- 解释第 84 条与《民法典》第 188 条第 2 款衔接的两种合法法学解释口径（反隐藏冲突并列建模）：
- `art84DiscoveryThreeYearOnly`：仅依解释第 84 条文义从发现之日起算 3 年普通时效；
- `withArt188TwentyYearLongStop`：同时适用民法典第 188 条第 2 款，自离婚（权利受损）之日起满 20 年
  且未经法院依特殊情况决定延长时不再受保护。 -/
inductive Art84LongStopReading where
  | art84DiscoveryThreeYearOnly
  | withArt188TwentyYearLongStop
  deriving DecidableEq, Repr

/-- 离婚后再次分割夫妻共同财产案件输入（联动 `HiddenCommonPropertyPenalty`）。 -/
structure PostDivorceRedivisionCase where
  /-- 离婚月份序号。 -/
  divorceMonth : Nat
  /-- 发现涉案财产的月份序号（`none` 表示尚未发现）。 -/
  discoveryMonth : Option Nat
  /-- 向人民法院起诉的月份序号。 -/
  filingMonth : Nat
  /-- 是否构成《民法典》第 1092 条六类隐藏/转移/挥霍/伪造债务等侵占行为。 -/
  misconduct : HiddenCommonPropertyPenalty.MisconductProfile
  /-- 涉案财产是否确属离婚时未涉及分割的夫妻共同财产（用于解释第 83 条对照）。 -/
  isOmittedCommonProperty : Bool
  /-- 若超过 20 年最长保护期，法院是否依民法典第 188 条第 2 款特殊情况决定延长。 -/
  courtExtendedLongStop : Bool
  deriving DecidableEq, Repr

/-- 解释第 84 条与《民法典》第 1092 条联动：隐藏/侵占共同财产再次分割之诉的时效与诉权结论。 -/
inductive Art84SuitVerdict where
  /-- 尚未发现、非离婚后发现、起诉早于发现或不存在第 1092 条六类侵占行为：不具备第 1092 条诉权。 -/
  | noArticle1092Claim
  /-- 已过解释第 84 条自发现之日起 3 年（36 个月）诉讼时效（对方提出时效抗辩时丧失胜诉权）。 -/
  | timeBarredByArt84ThreeYear
  /-- 已过《民法典》第 188 条第 2 款自离婚之日起 20 年（240 个月）最长保护期且未获法院延长。 -/
  | timeBarredByArt188LongStop
  /-- 满足第 1092 条实体诉权要件且在诉讼时效期内，可请求再次分割并适用少分或不分惩罚。 -/
  | timelyActionableWithPenalty
  deriving DecidableEq, Repr

/-- 将本模块案件投影为 `HiddenCommonPropertyPenalty.PostDivorceCase`（同时间轴月份序号桥接）。 -/
def PostDivorceRedivisionCase.toArt1092Case (c : PostDivorceRedivisionCase) :
    HiddenCommonPropertyPenalty.PostDivorceCase :=
  { divorceDay := c.divorceMonth
    discoveryDay := c.discoveryMonth
    discoveredMisconduct := c.misconduct
    discoveredPropertyFen := none }

/-- 解释第 84 条时效核验（按所选解释口径 `reading` 判定）。 -/
def evalArt84RedivisionSuit (reading : Art84LongStopReading) (c : PostDivorceRedivisionCase) :
    Art84SuitVerdict :=
  if !HiddenCommonPropertyPenalty.canSueForRedivision c.toArt1092Case then
    .noArticle1092Claim
  else
    match c.discoveryMonth with
    | none => .noArticle1092Claim
    | some disc =>
      if c.filingMonth < disc then
        .noArticle1092Claim
      else if disc + art84LimitationMonths < c.filingMonth then
        .timeBarredByArt84ThreeYear
      else
        match reading with
        | .art84DiscoveryThreeYearOnly => .timelyActionableWithPenalty
        | .withArt188TwentyYearLongStop =>
          if c.divorceMonth + art188LongStopMonths < c.filingMonth && !c.courtExtendedLongStop then
            .timeBarredByArt188LongStop
          else
            .timelyActionableWithPenalty

/-- 解释第 83 条对照：离婚时未涉及分割的普通遗漏夫妻共同财产，起诉请求分割不适用第 84 条 3 年侵占惩罚时效。 -/
def evalArt83OmittedPropertyDivision (c : PostDivorceRedivisionCase) : Bool :=
  c.isOmittedCommonProperty && decide (c.divorceMonth < c.filingMonth)

/-- 解释第 84 条 3 年（36 个月）精确边界定理：
凡具备第 1092 条诉权（离婚后发现且存在六类侵占行为之一），在发现后第 36 个月末起诉仍属及时，
延后 1 个月（第 37 个月）即严格触发第 84 条诉讼时效届满。 -/
theorem art84_three_year_exact_boundary (c : PostDivorceRedivisionCase) (disc : Nat)
    (hDisc : c.discoveryMonth = some disc)
    (hAfter : c.divorceMonth < disc)
    (hMisc : HiddenCommonPropertyPenalty.hasPropertyMisconduct c.misconduct = true) :
    evalArt84RedivisionSuit .art84DiscoveryThreeYearOnly { c with filingMonth := disc + 36 } =
      .timelyActionableWithPenalty ∧
    evalArt84RedivisionSuit .art84DiscoveryThreeYearOnly { c with filingMonth := disc + 37 } =
      .timeBarredByArt84ThreeYear := by
  constructor
  · simp [evalArt84RedivisionSuit, PostDivorceRedivisionCase.toArt1092Case,
      HiddenCommonPropertyPenalty.canSueForRedivision, hDisc, hAfter, hMisc,
      art84LimitationMonths]
  · simp [evalArt84RedivisionSuit, PostDivorceRedivisionCase.toArt1092Case,
      HiddenCommonPropertyPenalty.canSueForRedivision, hDisc, hAfter, hMisc,
      art84LimitationMonths]

/-- 桥接 `HiddenCommonPropertyPenalty`：若原主法第 1092 条诉权不成立（未发现、非离婚后发现或无六类行为），
无论采何种解释口径，解释第 84 条均返回 `.noArticle1092Claim`。 -/
theorem art84_requires_art1092_claim (reading : Art84LongStopReading)
    (c : PostDivorceRedivisionCase)
    (hNo : HiddenCommonPropertyPenalty.canSueForRedivision c.toArt1092Case = false) :
    evalArt84RedivisionSuit reading c = .noArticle1092Claim := by
  simp [evalArt84RedivisionSuit, hNo]

/-- 反隐藏冲突核心对比定理（使用内核 `CnLaw.Interpretation.DisagreeOn`）：
解释第 84 条仅写明“诉讼时效期间为三年，从当事人发现之日起计算”，未明文排除或重申《民法典》第 188 条第 2 款的
20 年最长保护期。当另一方在离婚 20 年零 1 个月后方发现对方隐匿财产并立即于 6 个月内起诉（且未获法院特别延长）时，
两种合法解释方案给出相反结论：单纯第 84 条口径支持起诉，而叠加第 188 条第 2 款口径予以阻却
（本条系司法解释与民法典衔接之法学复核议题，专题阶段暂不作为自动扫雷缺陷条目入库，以免误归为主法第 84 条）。 -/
theorem art84_vs_art188_long_stop_divergence :
    CnLaw.Interpretation.DisagreeOn
      (fun c : PostDivorceRedivisionCase =>
        HiddenCommonPropertyPenalty.canSueForRedivision c.toArt1092Case = true)
      (fun c => evalArt84RedivisionSuit .art84DiscoveryThreeYearOnly c = .timelyActionableWithPenalty)
      (fun c => evalArt84RedivisionSuit .withArt188TwentyYearLongStop c = .timelyActionableWithPenalty) := by
  refine ⟨{ divorceMonth := 10
            discoveryMonth := some 260
            filingMonth := 266
            misconduct := HiddenCommonPropertyPenalty.singleMisconductProfile .conceal
            isOmittedCommonProperty := true
            courtExtendedLongStop := false }, ?_, Or.inl ⟨?_, ?_⟩⟩
  · decide
  · decide
  · decide

/-- 解释第 83 条与第 84 条不对称定理：
同一离婚后未分割财产，若在发现隐藏行为满 40 个月后起诉：
依第 84 条主张第 1092 条惩罚性再次分割已过 3 年时效，但若按第 83 条以离婚时未涉及共同财产请求普通分割，
仍保留分割诉权（体现惩罚性时效与普通共有物分割权之边界）。 -/
theorem art83_omitted_property_survives_after_art84_expiry (c : PostDivorceRedivisionCase) (disc : Nat)
    (hDisc : c.discoveryMonth = some disc)
    (hAfter : c.divorceMonth < disc)
    (hMisc : HiddenCommonPropertyPenalty.hasPropertyMisconduct c.misconduct = true)
    (hOmit : c.isOmittedCommonProperty = true)
    (hLate : disc + 36 < c.filingMonth) :
    evalArt84RedivisionSuit .art84DiscoveryThreeYearOnly c = .timeBarredByArt84ThreeYear ∧
    evalArt83OmittedPropertyDivision c = true := by
  have hCan : HiddenCommonPropertyPenalty.canSueForRedivision c.toArt1092Case = true := by
    simp [PostDivorceRedivisionCase.toArt1092Case, HiddenCommonPropertyPenalty.canSueForRedivision,
      hDisc, hAfter, hMisc]
  have hNotLt : ¬ c.filingMonth < disc := by omega
  have hDivLt : c.divorceMonth < c.filingMonth := by omega
  constructor
  · simp [evalArt84RedivisionSuit, hCan, hDisc, hNotLt, art84LimitationMonths, hLate]
  · simp [evalArt83OmittedPropertyDivision, hOmit, hDivLt]

/-! ## 三、夫妻共同债务共签/家事代理边界与婚前/离婚/丧偶延展（解释第 33–36 条 ↔ 民法典第 1060、1064 条） -/

/-- 夫妻债务形成时点及民法典第 1060、1064 条与解释第 33 条事实结构。 -/
inductive MaritalDebtFormation where
  /-- 解释第 33 条：一方婚前所负个人债务；`usedForPostMaritalLife` 记录债权人是否证明用于婚后家庭共同生活。 -/
  | preMarital (usedForPostMaritalLife : SpousalJointDebt.EvidenceStatus)
  /-- 婚姻关系存续期间所负债务：复用 `SpousalJointDebt.Article1064Facts`，并增补民法典第 1060 条第 2 款
  夫妻内部家事代理限制与相对人善意要件。 -/
  | duringMarriage
      (facts : SpousalJointDebt.Article1064Facts)
      (internalAgencyRestriction : Bool)
      (counterpartyGoodFaith : Bool)
  deriving DecidableEq

/-- 夫妻共同债务综合认定结论（联动民法典第 1060、1064 条及解释第 33–34 条）。 -/
inductive MaritalDebtVerdict where
  | jointDebtSupported
  | personalDebtOnly
  | excludedByArt34 (ground : SpousalJointDebt.Article34Ground)
  | reviewPending
  deriving DecidableEq

/-- 解释第 33–34 条与《民法典》第 1060、1064 条共同债务判定入口：
1. 解释第 34 条（恶意串通虚构债务或赌博吸毒等违法犯罪债务）绝对优先排除；
2. 解释第 33 条：婚前债务须债权人证明用于婚后家庭共同生活方转化共同债务；
3. 婚内日常家事代理债务受民法典第 1060 条第 2 款约束：夫妻内部限制仅可对抗非善意相对人，不得对抗善意相对人；
4. 其余婚内共签、事后追认及超日常举证路径直接委托 `SpousalJointDebt.assess`。 -/
def evalMaritalDebt (formation : MaritalDebtFormation) (art34 : SpousalJointDebt.Article34Review) :
    MaritalDebtVerdict :=
  match art34 with
  | .applies g => .excludedByArt34 g
  | .unresolved => .reviewPending
  | .noExclusion =>
    match formation with
    | .preMarital .proven => .jointDebtSupported
    | .preMarital .notProven => .personalDebtOnly
    | .preMarital .pending => .reviewPending
    | .duringMarriage .individualDailyNeeds true false => .personalDebtOnly
    | .duringMarriage facts _ _ =>
      match SpousalJointDebt.assess facts .noExclusion with
      | .supported => .jointDebtSupported
      | .basisNotEstablished => .personalDebtOnly
      | .excluded g => .excludedByArt34 g
      | .evidencePending | .needsScopeUnresolved | .article34Unresolved => .reviewPending

/-- 解释第 35 条第 1 款：离婚协议或生效法律文书对共同债务作内部划分后，债权人对外仍可向任一方主张全额共同债务。 -/
def art35ExternalClaimFen (isJointDebt : Bool) (totalDebtFen _divorceShareAFen : Nat) : Nat :=
  if isJointDebt then totalDebtFen else 0

/-- 解释第 35 条第 2 款：一方就夫妻共同债务对外实际清偿 `paidFen` 后，超出离婚协议或裁判确定其内部应担份额
`divorceShareAFen` 的部分，有权向另一方追偿（单位：分）。 -/
def art35InternalRecourseFen (isJointDebt : Bool) (paidFen divorceShareAFen : Nat) : Nat :=
  if isJointDebt then paidFen - divorceShareAFen else 0

/-- 解释第 36 条：夫或妻一方死亡的，生存一方就婚姻关系存续期间夫妻共同债务仍应对外承担清偿责任（单位：分）。 -/
def art36SurvivingSpouseLiabilityFen (isDuringMarriageJointDebt : Bool) (totalDebtFen : Nat) : Nat :=
  if isDuringMarriageJointDebt then totalDebtFen else 0

/-- 《民法典》第 1060 条第 2 款善意相对人保护不变性定理：
婚姻存续期间一方以个人名义为家庭日常生活需要所负债务，只要相对人为善意（`counterpartyGoodFaith = true`），
无论夫妻内部是否约定限制家事代理权，对外均构成夫妻共同债务；反之，若存在内部限制且相对人非善意，
则不构成共同债务。 -/
theorem art1060_internal_restriction_vs_good_faith :
    evalMaritalDebt (.duringMarriage .individualDailyNeeds true true) .noExclusion =
      .jointDebtSupported ∧
    evalMaritalDebt (.duringMarriage .individualDailyNeeds false true) .noExclusion =
      .jointDebtSupported ∧
    evalMaritalDebt (.duringMarriage .individualDailyNeeds true false) .noExclusion =
      .personalDebtOnly := ⟨rfl, rfl, rfl⟩

/-- 《民法典》第 1064 条共签与超日常举证边界（直接桥接 `SpousalJointDebt.assess`）：
夫妻共同签名直接成立共同债务，而个人名义超出日常生活需要且三项举证均未成立时仅属个人债务。 -/
theorem art1064_joint_signature_vs_beyond_daily_bridge (restrict gf : Bool) :
    evalMaritalDebt (.duringMarriage (.commonIntent .jointSignature) restrict gf) .noExclusion =
      .jointDebtSupported ∧
    evalMaritalDebt
      (.duringMarriage (.individualBeyondDailyNeeds ⟨.notProven, .notProven, .notProven⟩) restrict gf)
      .noExclusion = .personalDebtOnly := by
  cases restrict <;> cases gf <;> simp [evalMaritalDebt, SpousalJointDebt.assess]

/-- 解释第 33 条婚前债务举证倒置悬崖：
债权人未证明债务用于家庭共同生活（`.notProven`）时，婚前所负债务属个人债务；
而同一笔家庭日常生活需要债务若发生于婚内（且相对人善意），无需债权人另行举证即属共同债务。 -/
theorem art33_premarital_vs_during_marriage_burden_cliff :
    evalMaritalDebt (.preMarital .notProven) .noExclusion = .personalDebtOnly ∧
    evalMaritalDebt (.preMarital .proven) .noExclusion = .jointDebtSupported ∧
    evalMaritalDebt (.duringMarriage .individualDailyNeeds false true) .noExclusion =
      .jointDebtSupported := ⟨rfl, rfl, rfl⟩

/-- 解释第 35 条对外效力独立性与对内追偿守恒定理：
1. 无论离婚协议或裁判将共同债务内部如何划分（`shareA` 取任意值），债权人对外可主张的全额恒等于 `totalDebtFen`；
2. 只要一方对外实际清偿 `paidFen` 不低于其内部应担份额 `shareA`，则其内部应担份额与向另一方追偿额之和
   恒等于实际清偿总额 `paidFen`。 -/
theorem art35_external_independence_and_internal_recourse_conserved
    (totalDebtFen shareA1 shareA2 paidFen : Nat) (hOver : shareA1 ≤ paidFen) :
    art35ExternalClaimFen true totalDebtFen shareA1 =
      art35ExternalClaimFen true totalDebtFen shareA2 ∧
    shareA1 + art35InternalRecourseFen true paidFen shareA1 = paidFen := by
  constructor
  · rfl
  · simp [art35InternalRecourseFen]
    omega

/-- 解释第 36 条生存配偶清偿责任不消灭定理：婚姻存续期间共同债务在一方死亡后，生存一方仍须对外承担全额清偿责任。 -/
theorem art36_death_preserves_joint_debt_liability (totalDebtFen : Nat) :
    art36SurvivingSpouseLiabilityFen true totalDebtFen = totalDebtFen := rfl

/-- 综合具体算例（覆盖解释第 33–36、49、53、83–84 条全部关键边界）：
1. 第 49 条：月收入 10,000 元，3 名子女每人按 20%（2,000 元）合计 6,000 元突破 50% 上限（5,000 元）；
2. 第 53 条：15 岁即使务工仍须继续给付，16 岁劳动自给且达当地水平可停付，18 岁一般届满；
3. 第 84 条 vs 第 188 条 vs 第 83 条：第 10 月离婚、第 260 月（20 年零 10 月后）发现隐藏财产并于第 266 月起诉，
   单纯第 84 条口径支持而叠加 20 年最长保护期口径阻却；第 20 月发现而第 57 月（满 37 月）起诉时，
   第 84 条时效届满但第 83 条普通遗漏财产分割仍为真；
4. 第 35 条：100,000 元夫妻共同债务离婚协议约定甲承担 30,000 元、乙承担 70,000 元，债权人仍可向甲主张全额
   100,000 元；甲实付 80,000 元后，可向乙内部追偿 50,000 元。 -/
theorem marriage_interp_integrated_concrete :
    ChildSupportRatio.withinMultiChildCap 1_000_000 (3 * 200_000) = false ∧
    ChildSupportRatio.withinMultiChildCap 1_000_000 (2 * 200_000) = true ∧
    evalArt53Duration 15 true true false = .supportContinues ∧
    evalArt53Duration 16 true true false = .earlyCessationPermitted ∧
    evalArt53Duration 18 false false false = .generalExpiryAtEighteen ∧
    evalArt84RedivisionSuit .art84DiscoveryThreeYearOnly
      ⟨10, some 260, 266, HiddenCommonPropertyPenalty.singleMisconductProfile .conceal, true, false⟩ =
      .timelyActionableWithPenalty ∧
    evalArt84RedivisionSuit .withArt188TwentyYearLongStop
      ⟨10, some 260, 266, HiddenCommonPropertyPenalty.singleMisconductProfile .conceal, true, false⟩ =
      .timeBarredByArt188LongStop ∧
    evalArt84RedivisionSuit .art84DiscoveryThreeYearOnly
      ⟨10, some 20, 57, HiddenCommonPropertyPenalty.singleMisconductProfile .conceal, true, false⟩ =
      .timeBarredByArt84ThreeYear ∧
    evalArt83OmittedPropertyDivision
      ⟨10, some 20, 57, HiddenCommonPropertyPenalty.singleMisconductProfile .conceal, true, false⟩ = true ∧
    art35ExternalClaimFen true 10_000_000 3_000_000 = 10_000_000 ∧
    art35InternalRecourseFen true 8_000_000 3_000_000 = 5_000_000 := by
  decide

end CnLaw.Semantics.MarriageInterpCore
