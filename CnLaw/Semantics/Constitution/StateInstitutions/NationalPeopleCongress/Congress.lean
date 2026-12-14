import CnLaw.Semantics.Constitution.Editions
import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Shared.QuantityCriteria
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers

/-!
# 形式化范围：中华人民共和国宪法第59—61条及第62条第七项（2018年文本）
- 第59条第一、二款：代表选出单位、少数民族适当名额及选举主持机关；配套2020年选举法第18条最低名额。
- 第60条第一、二款：通常届期、选举期限、非常情况延期及结束后的选举期限。
- 第61条第一、二款：临时召集条件及主持机关；第62条第七项：选举国家监察委员会主任的机关。
法源：https://www.cac.gov.cn/2018-03/22/c_1122572643.htm

## 法定比例、历月期限与证据边界
第59条第一款的代表选出单位是明列组成；少数民族“适当名额”使用外部认定，不由配套选举法一席最低要求直接推出。
第60条通常选举截止为届满两个月以前；非常情况延任的投票以常委会全体组成人员为分母，须达到三分之二以上。
非常情况结束后的选举期限按一年计算，日期由既有公历组件验证，不能把历月或历年用固定天数替代。
第61条临时召集与第64条修宪提议虽同有五分之一，但行为、分母和适用情境各自独立；主席团须在该次会议产生。
模型的布尔参数表示已经核定的事件与事实，缺日期使用 Option，未知事实不以猜测补齐。
全称定理刻画延期门槛、临时召集代表提议条件；边界算例说明恰达比例和低于比例的区别，而非证明某次会议程序合法。
-/
namespace CnLaw.Semantics.Constitution.Congress

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.ComparisonConditions CnLaw.TimePeriod

/-! ## 共用类型（非独立法律判断） -/

/-- 第59条第一款列举的代表选出单位。代表具体名额、选举资格与程序另依法律确定。 -/
@[legal_model, legal_non_action] inductive ElectingUnit where
  | province | autonomousRegion | municipality | specialAdministrativeRegion | armedForces
  deriving DecidableEq, Repr

/-- 主持全国人大代表选举、召集会议、选举国家监察委员会主任的机关。 -/
@[legal_model, legal_action] inductive Function where
  | presideDeputyElection | conveneSession | electSessionPresidium | electSupervisionDirector
  deriving DecidableEq, Repr

/-! ## 第59条第一款：代表选出单位及少数民族适当名额 -/


/-- 仅保留第59条第一款五类选出代表的单位，其全国代表名额、实际选出及相关选举资格另行核对。 -/
@[legal_model] def electingUnits : List ElectingUnit :=
  [.province, .autonomousRegion, .municipality, .specialAdministrativeRegion, .armedForces]

/-- 第59条第一款第二句。调用方提供全部少数民族及对每一民族的外部认定；缺证时保留待定。
Group 由调用者表示需要考察的少数民族群体；全称要求每个群组获外部适当性认定。模型未确定具体名额，空群组输入也不证明现实代表性完备。 -/
@[legal_model] def minorityRepresentationSupported {Group : Type} (assessment : Group → FactStatus) : Prop :=
  ∀ group, assessment group = .established


def electingUnitsReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := (constitutionFamily.source .amended2018 (.ordinary 59) "1" "全国人民代表大会由省、自治区、直辖市、特别行政区和军队选出的代表组成。各少数民族都应当有适当名额的代表。")
  methods := [.literal]
  conclusion := "列举的单位分别为省、自治区、直辖市、特别行政区和军队。"
  scopeNote := "仅确定代表选出单位种类，不决定详细名额、资格和选举程序。"

@[legal_model] def electingUnitsModelBinding :=
  CnLaw.LegalModel.mk electingUnitsReading (electingUnits)

@[legal_model] def electingUnitMapping : CnLaw.LegalModel.EnumerationMapping electingUnitsModelBinding :=
  { entries := [("省",[.province]), ("自治区",[.autonomousRegion]), ("直辖市",[.municipality]), ("特别行政区",[.specialAdministrativeRegion]), ("军队",[.armedForces])] }


/-- 文义与体系解释：法定最低线不等同于开放的适当性判断。 -/
def minorityRepresentationReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := (constitutionFamily.source .amended2018 (.ordinary 59) "1" "各少数民族都应当有适当名额的代表。")
  methods := [.literal,.systematic]
  conclusion := "适当名额是开放要求；配套法的有条件最低线不能单独推出总体适当。"
  scopeNote := "全国人大代表；配套法仅在相应版本适用且人口特少资格成立时提供最低线。"
  supporting := [⟨({ provision := ⟨.registered "cn_02_002","2020-10-17",(.ordinary 18),"1"⟩, quotation := "人口特少的民族，至少应有代表一人。" } : CnLaw.LawSource.SourceText), .companionNorm,
    "2020年选举法第18条的人口特少民族最低名额；不是适当名额的充分解释。"⟩]
  assumptions := ["模型仅消费逐群组的适当性认定，不以最低一席代替该认定。"]
  externalFacts := ["群组及其人口资格、实际席位、适当性认定和配套法的适用日期。"]

/-- 公共数量机制只核对人数、单位和口径，并消费针对该人数的外部认定。
本条不由最低一席推出适当，也不在这里自行给“适当”确定统一人数。 -/
@[legal_model] def minoritySeatCriterion : CnLaw.LegalModel (QuantityCriterion (Option CnLaw.Semantics.ComparisonConditions.QuantityFinding)) :=
  ⟨minorityRepresentationReading,
    .qualitative .count ⟨"本民族全国人大代表名额", "按本条适用解释核定的代表人数"⟩ reportedQuantity⟩

@[legal_model] def minoritySeatAssessment (sample : QuantitySample)
    (finding : Option CnLaw.Semantics.ComparisonConditions.QuantityFinding) : FactStatus :=
  assessQuantity (some minoritySeatCriterion.expected) sample finding

@[legal_model] def minoritySeatAssessmentBinding :
    CnLaw.LegalModel (QuantitySample → Option CnLaw.Semantics.ComparisonConditions.QuantityFinding → FactStatus) :=
  ⟨minorityRepresentationReading,minoritySeatAssessment⟩

/-- 无认定时，不论给出多少席位都不能自动推出适当；有数值不等于有解释依据。 -/
example (sample : QuantitySample) : minoritySeatAssessment sample none = .undetermined := by
  by_cases h : sample.unit = minoritySeatCriterion.expected.unit ∧
      sample.basis = minoritySeatCriterion.expected.basis
  all_goals
    dsimp only [minoritySeatAssessment,minoritySeatCriterion,assessQuantity,
      QuantityCriterion.unit,QuantityCriterion.basis,reportedQuantity] at *
    simp [h]

/-- 用单一抽象群组检查本条认定接口，不预设现实群组名册或适当名额。 -/
@[legal_model] def minorityRepresentationBinding : CnLaw.LegalModel (FactStatus → Prop) :=
  ⟨minorityRepresentationReading, fun assessment => minorityRepresentationSupported (fun _ : _root_.Unit => assessment)⟩

/-! ### 模型回归 -/

-- 军队属于第59条明列的代表选出单位，但此例不确定其名额。
example : electingUnits.contains .armedForces = true := by decide
-- 单一群组认定未知不能满足全部群组适当名额要求，不从未知推导适当。
example : ¬ minorityRepresentationSupported (fun _ : _root_.Unit => .undetermined) := by
  intro h
  cases h ()

/-! ## 第59条第二款、第61条第一二款、第62条第七项：共同机关职权模型 -/


/-- 将各条明示动作映射至承担机关：代表选举主持与会议召集归常委会，主席团和国家监察委员会主任选举归全国人大。 -/
@[legal_model] def Function.holder : Function → OrgId
  | .presideDeputyElection | .conveneSession => npcscOrgId
  | .electSessionPresidium | .electSupervisionDirector => npcOrgId


def institutionFunctionsReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := (constitutionFamily.source .amended2018 (.ordinary 59) "2" "全国人民代表大会代表的选举由全国人民代表大会常务委员会主持。")
  methods := [.literal]
  conclusion := "常委会主持代表选举、召集全国人大会议；全国人大选举主席团和国家监察委员会主任。"
  scopeNote := "分别限于各条明列的行为和机关，不推定相同机关拥有其他职权。"
  supporting := [⟨(constitutionFamily.source .amended2018 (.ordinary 61) "1" "全国人民代表大会会议每年举行一次，由全国人民代表大会常务委员会召集。如果全国人民代表大会常务委员会认为必要，或者有五分之一以上的全国人民代表大会代表提议，可以临时召集全国人民代表大会会议。"),.relatedProvision,"会议召集主体。"⟩, ⟨(constitutionFamily.source .amended2018 (.ordinary 61) "2" "全国人民代表大会举行会议的时候，选举主席团主持会议。"),.relatedProvision,"主席团选举。"⟩, ⟨(constitutionFamily.source .amended2018 (.ordinary 62) "1.7" "（七）选举国家监察委员会主任；"),.relatedProvision,"国家监察委员会主任选举。"⟩]

@[legal_model] def institutionFunctionsModelBinding :=
  CnLaw.LegalModel.mk institutionFunctionsReading (Function.holder)

@[legal_model] def institutionFunctions : CnLaw.LegalModel (List Function) :=
  CnLaw.LegalModel.mk institutionFunctionsReading [.presideDeputyElection,.conveneSession,.electSessionPresidium,.electSupervisionDirector]

@[legal_model] def institutionFunctionMapping : CnLaw.LegalModel.EnumerationMapping institutionFunctions :=
  { entries := [("代表的选举由全国人民代表大会常务委员会主持",[.presideDeputyElection]), ("全国人民代表大会常务委员会召集",[.conveneSession]), ("选举主席团主持会议",[.electSessionPresidium]), ("选举国家监察委员会主任",[.electSupervisionDirector])] }


/-! ### 模型回归 -/

-- 常委会主持全国人大代表选举这一机关关系。
example : Function.presideDeputyElection.holder = npcscOrgId := rfl
-- 国家监察委员会主任由全国人大选举，和选举主持权区分。
example : Function.electSupervisionDirector.holder = npcOrgId := rfl

/-! ## 第60条第一款：通常届期 -/


/-- 第60条第一款的通常届期，以年计。第二款的非常情况延任见下文。 -/
@[legal_model] def ordinaryTermYears : Nat := 5


def congressTermReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := (constitutionFamily.source .amended2018 (.ordinary 60) "1" "全国人民代表大会每届任期五年。")
  methods := [.literal]
  conclusion := "全国人大通常每届任期五年。"
  scopeNote := "届期长度，不断言实际起止日或排除法定延长。"

@[legal_model] def congressTermModelBinding :=
  CnLaw.LegalModel.mk congressTermReading (ordinaryTermYears)

/-! ### 模型回归 -/

-- 通常届期的量为五年；不排除已核定的法定延任。
example : ordinaryTermYears = 5 := rfl

/-! ## 第60条第二款：通常选举期限、非常情况延任及结束后选举 -/


/-- 第60条第二款通常选举。届满日和选举完成日由调用方提供。模型从届满日倒推两个日历月，遇月末截取，含截止日。
expiry 为本届届满日期，completed 为下届选举完成日；从届满倒推两个公历月，月末截取是显式计算约定。非法日期返回 none。 -/
@[legal_model] def ordinaryElectionTimely (expiry completed : Ymd) : Option Bool := do
  let cutoff ← expiry.subMonthsClamped? 2
  guard completed.valid
  return completed.le cutoff

/-- 赞成票以全体常委会组成人员为分母，包括未出席者。 -/
@[legal_model] def extensionVoteBound (members : Nat) : Bound :=
  ⟨.ge, 2 * members, .count, ⟨"常委会全体组成人员", "赞成票乘三与全体人数乘二比较"⟩⟩

/-- 推迟选举并延长本届任期的事实条件是非常情况确实导致选举无法进行。
exceptionPreventsElection 表示非常情况已导致不能选举；yes 和 members 分别为赞成票及全体组成人员，先检查正分母及合法票数，再按三比二整数交叉相乘计算。 -/
@[legal_model] def mayExtendTerm (actor : OrgId) (exceptionPreventsElection : Bool) (yes members : Nat) : Bool :=
  actor == npcscOrgId && exceptionPreventsElection && members > 0 && yes ≤ members &&
    (extensionVoteBound members).holds (3 * yes)

/-- 日期计算约定：不计非常情况结束当天，一年期限末日计入，遇月末按日历截取。节假日顺延与非常情况何时结束另行判断。
ended 是非常情况结束日，elected 是选举完成日；排除结束当日，包含一年届满日，采用公历同日截取规则。无有效日期返回 none。 -/
@[legal_model] def electionAfterEmergency (ended elected : Ymd) : Option Bool := do
  let deadline ← ended.addYearsClamped? 1
  guard elected.valid
  return ended.lt elected && elected.le deadline


def ordinaryElectionReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := (constitutionFamily.source .amended2018 (.ordinary 60) "2" "全国人民代表大会任期届满的两个月以前，全国人民代表大会常务委员会必须完成下届全国人民代表大会代表的选举。")
  methods := [.literal]
  conclusion := "下届代表选举须在本届届满两个月以前完成；期限含截止日，按日历月而非固定天数。"
  scopeNote := "通常情形，非第二款非常情况的延任路径。"
  assumptions := ["由届满日倒推两个月，月末截取；其他日历调整未作判断。"]
  externalFacts := ["实际届满日和选举完成日。"]

@[legal_model] def ordinaryElectionBinding : CnLaw.LegalModel (Ymd → Ymd → Option Bool) :=
  ⟨ordinaryElectionReading, ordinaryElectionTimely⟩


def extensionVoteReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := (constitutionFamily.source .amended2018 (.ordinary 60) "2" "全国人民代表大会任期届满的两个月以前，全国人民代表大会常务委员会必须完成下届全国人民代表大会代表的选举。如果遇到不能进行选举的非常情况，由全国人民代表大会常务委员会以全体组成人员的三分之二以上的多数通过，可以推迟选举，延长本届全国人民代表大会的任期。在非常情况结束后一年内，必须完成下届全国人民代表大会代表的选举。")
  methods := [.literal]
  conclusion := "非常情况导致选举不能进行、常委会全体成员三分之二以上通过时，才可推迟选举并延长届期。"
  scopeNote := "分母为全体组成人员，门槛包含恰好三分之二；不混入会议出席门槛。"
  externalFacts := ["非常情况确实阻止选举；全体成员数及实际赞成票。"]
  assumptions := ["人数为正且赞成数不超过全体；以交叉相乘精确比较。"]

@[legal_model] def extensionVoteModelBinding :=
  CnLaw.LegalModel.mk extensionVoteReading ((extensionVoteBound, mayExtendTerm))

def electionAfterEmergencyReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := extensionVoteReading.source
  methods := [.literal]
  conclusion := "在非常情况结束后一年内必须完成下届代表选举。"
  scopeNote := "非常情况结束后至一年期限，非通常两个月截止日。"
  assumptions := ["不计结束当天，一年期限末日计入，月末截取；未判断节假日顺延。"]
  externalFacts := ["非常情况实际结束日及选举完成日。"]

@[legal_model] def electionAfterEmergencyModelBinding :=
  CnLaw.LegalModel.mk electionAfterEmergencyReading (electionAfterEmergency)

/-- 对任意机关、事实布尔值及票数展开延任判断，证明它与机关正确、确实不能选举、计数有效及三比二不等式等价。 -/
theorem mayExtendTerm_iff (actor : OrgId) (blocked : Bool) (yes members : Nat) :
    mayExtendTerm actor blocked yes members = true ↔
      actor = npcscOrgId ∧ blocked = true ∧ 0 < members ∧ yes ≤ members ∧ 2 * members ≤ 3 * yes := by
  simp [mayExtendTerm, extensionVoteBound, Bound.holds, and_assoc]
  intros; exact decide_eq_true_iff

/-! ### 模型回归 -/

-- 全体三名组成人员赞成二名且非常情况阻止选举，达到延任门槛。
example : mayExtendTerm npcscOrgId true 2 3 = true := by decide
-- 即使全体赞成，如果非常情况导致无法选举的前提不成立，也不能援用延任。
example : mayExtendTerm npcscOrgId false 3 3 = false := by decide

/-- 延任包含恰好三分之二；全体人数不变，少一票即不满足。
机关与不能选举前提已由上面的全称等价定理验证，不再逐项重复算例。 -/
example : mayExtendTerm npcscOrgId true 8 12 = true ∧
    mayExtendTerm npcscOrgId true 7 12 = false := by decide

/-- 通常选举用两个公历月，非六十个固定日；闰年月末截取后，截止当天计入。
异常日期不是逾期事实，而是无法计算；这与已知有效日期晚一天的 false 分开。 -/
example : ordinaryElectionTimely ⟨2024,4,30⟩ ⟨2024,2,29⟩ = some true ∧
    ordinaryElectionTimely ⟨2024,4,30⟩ ⟨2024,3,1⟩ = some false ∧
    ordinaryElectionTimely ⟨2024,4,30⟩ ⟨2023,2,29⟩ = none := by decide

/-- 非常情况结束日是另一独立起点。按已明示的计算约定，结束当天不计入，
闰年二月二十九日的一年期限截到翌年二月二十八日，末日仍可完成选举。
这些计算不判断非常情况何时结束或节假日是否另有顺延规则。 -/
example : electionAfterEmergency ⟨2024,2,29⟩ ⟨2024,2,29⟩ = some false ∧
    electionAfterEmergency ⟨2024,2,29⟩ ⟨2025,2,28⟩ = some true ∧
    electionAfterEmergency ⟨2024,2,29⟩ ⟨2025,3,1⟩ = some false := by decide

/-! ## 第61条第一款：临时会议（法源见上文共同机关职权） -/


/-- 第61条第一、二款的两条临时召集路径。输入人数为已核定的全体代表数及提议人数。
本谓词只确认召集条件，不断言会议已经召开。 -/
@[legal_model] def extraordinaryGround (committeeDeemsNecessary : Bool) (proposers total : Nat) : Prop :=
  committeeDeemsNecessary = true ∨ (0 < total ∧ proposers ≤ total ∧ total ≤ 5 * proposers)

def extraordinarySessionReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := (constitutionFamily.source .amended2018 (.ordinary 61) "1" "全国人民代表大会会议每年举行一次，由全国人民代表大会常务委员会召集。如果全国人民代表大会常务委员会认为必要，或者有五分之一以上的全国人民代表大会代表提议，可以临时召集全国人民代表大会会议。")
  methods := [.literal]
  conclusion := "常委会认为必要或五分之一以上代表提议，任一路径均可触发临时召集。"
  scopeNote := "仅临时会议的召集依据。"
  assumptions := ["代表数为正数，提议人数不超过全体人数；用整数乘法表达五分之一以上。"]
  externalFacts := ["常委会必要性认定、实际代表人数及提议人数。"]

@[legal_model] def extraordinarySessionModelBinding :=
  CnLaw.LegalModel.mk extraordinarySessionReading (extraordinaryGround)

/-- 仅对常委会未提出时的代表比例路径化简，说明代表提议条件与相应整数不等式一致；不是临时会议已经召集的证明。 -/
theorem proposalGround_iff (proposers total : Nat) :
    extraordinaryGround false proposers total ↔
      0 < total ∧ proposers ≤ total ∧ total ≤ 5 * proposers := by
  simp [extraordinaryGround]

/-! ### 模型回归 -/

-- 十名全体代表中二人提议，恰好满足五分之一。
example : extraordinaryGround false 2 10 := by rw [proposalGround_iff]; decide
-- 十名中一人低于五分之一且没有常委会必要性路径。
example : ¬ extraordinaryGround false 1 10 := by rw [proposalGround_iff]; decide

/-! ## 第61条第二款：主席团主持本次会议（法源见上文共同机关职权） -/


/-- 第61条第二款。主席团须由正在举行会议的全国人大选出，主持本次会议。
须由全国人大在举行本次会议时选出的主席团主持；三个输入条件均描述具体会议，而非一般主席团身份。 -/
@[legal_model] def presidiumMayChair (elector : OrgId) (inSession electedForSession : Bool) : Bool :=
  elector == Function.electSessionPresidium.holder && inSession && electedForSession

def presidiumReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := (constitutionFamily.source .amended2018 (.ordinary 61) "2" "全国人民代表大会举行会议的时候，选举主席团主持会议。")
  methods := [.literal]
  conclusion := "举行会议时，由全国人大选举主席团主持该次会议。"
  scopeNote := "该次全国人大会议，不能外推到其他会议。"
  externalFacts := ["正在举行会议及主席团为本次会议而选出。"]

@[legal_model] def presidiumModelBinding :=
  CnLaw.LegalModel.mk presidiumReading (presidiumMayChair)

/-- 第61条所称主席团是该次会议选出的组织类别，而非跨会议同一具名机关。 -/
@[legal_model] def presidiumType : OrgType := ⟨"prc.npc.session_presidium"⟩

@[legal_model] def presidiumIdentity : CnLaw.LegalModel OrgType :=
  ⟨{ source := presidiumModelBinding.reading.source
     methods := [.literal]
     conclusion := "全国人大举行会议时选举主席团主持该次会议。"
     scopeNote := "不同次会议的主席团不是凭名称认定的同一个实际组织。" }, presidiumType⟩

@[legal_model, legal_organization] def presidiumNames : IdentityNames presidiumIdentity :=
  ⟨["主席团"], by decide, by decide, by decide, false, []⟩

/-! ### 模型回归 -/

-- 全国人大正在举行会议且主席团就本次会由其选出，满足主持条件。
example : presidiumMayChair npcOrgId true true = true := by decide
-- 没有本次开会事实，即使选举条件输入为真也不能认定该次主持符合条文。
example : presidiumMayChair npcOrgId false true = false := by decide

/-! ## 共享动作概念的本条解释适配
只提供该法律语境下的动作词义成分，不改变主体、对象、程序及外部事实条件。 -/

@[legal_model] def congressFunctionConcepts : CnLaw.LegalModel (Function → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk institutionFunctionsReading
    (fun
      | .presideDeputyElection => [.preside,.elect]
      | .conveneSession => [.convene]
      | .electSessionPresidium => [.elect]
      | .electSupervisionDirector => [.elect])


/-! ## 第59条：代表组成、开放名额及法律保留的结构化对照
代表来源为封闭的五类明列来源；少数民族适当名额则是普遍要求，
其实际满足须由外部事实和适用解释证明。两者不使用同一数值模型。 -/

open CnLaw.LegalModel
open CnLaw.Semantics.Shared.ActionVocabulary (Action)

@[norm_projection] def electingUnitsProjection : EnumerationProjection electingUnitsModelBinding :=
  { relation := .composition, paragraphRelations := [.composition,.duty], actor := "全国人民代表大会"
    prerequisites := [], auditModelOmissions := true
    decode := fun text => do
      let body ← text.dropPrefix? "由"
      let units ← body.toString.dropSuffix? "选出的代表组成"
      let parts := units.toString.splitOn "和"
      let [listed, final] := parts | none
      let first ← decodeCoveredClauses "、" electingUnitMapping.decode listed
      let last ← electingUnitMapping.decode final
      return first ++ last }

/-- 适当名额要求不是明确数量；每一少数民族均受要求约束。 -/
@[legal_model, legal_non_action] inductive RepresentationStandard where
  | eachMinority | appropriateness
  deriving DecidableEq

@[legal_model] def minorityStandards : CnLaw.LegalModel (List RepresentationStandard) :=
  ⟨minorityRepresentationBinding.reading,[.eachMinority,.appropriateness]⟩

@[legal_model] def minorityStandardsMapping : EnumerationMapping minorityStandards :=
  { entries := [("各少数民族都",[.eachMinority]),("应当有适当名额的代表",[.appropriateness])] }

@[norm_projection] def minoritySubjectProjection : EnumerationProjection minorityStandards :=
  { relation := .duty, focus := .subject "应当有适当名额的代表"
    prerequisites := []
    decode := fun text => do
      let subject ← minorityStandardsMapping.decode (text ++ "都")
      let standard ← minorityStandardsMapping.decode "应当有适当名额的代表"
      return subject ++ standard }

@[legal_model] def deputyElectionPresider : CnLaw.LegalModel (List Action) :=
  ⟨institutionFunctionsModelBinding.reading,[.preside,.elect]⟩

@[legal_model] def deputyElectionPresiderMapping : EnumerationMapping deputyElectionPresider :=
  { entries := [("代表的选举由全国人民代表大会常务委员会主持",[.preside,.elect])] }

@[norm_projection] def deputyElectionPresiderProjection : EnumerationProjection deputyElectionPresider :=
  { relation := .procedure,actor := "全国人民代表大会常务委员会"
    prerequisites := []
    decode := fun text => do
      guard (text == "主持全国人民代表大会代表的选举")
      deputyElectionPresiderMapping.decode "代表的选举由全国人民代表大会常务委员会主持" }

/-- 第59条第三款的法律保留是两个事项：代表名额与代表产生办法。
不把法律保留本身当作已经给出人数、选举规则或机关的授权。 -/
@[legal_model, legal_non_action] inductive ReservedElectionMatter where
  | deputyNumbers | selectionMethod
  deriving DecidableEq

@[legal_model] def reservedElectionMatters : CnLaw.LegalModel (List ReservedElectionMatter) :=
  ⟨{ source := constitutionFamily.source .amended2018 (.ordinary 59) "3" "全国人民代表大会代表名额和代表产生办法由法律规定。"
     methods := [.literal]
     conclusion := "代表名额和代表产生办法均由法律规定。"
     scopeNote := "具体人数和产生方式另依适用法律，不由本条决定。" },
    [.deputyNumbers,.selectionMethod]⟩

@[legal_model] def reservedElectionMattersMapping : EnumerationMapping reservedElectionMatters :=
  { entries := [("代表名额",[.deputyNumbers]),("代表产生办法",[.selectionMethod])] }

@[norm_projection] def reservedElectionMattersProjection : EnumerationProjection reservedElectionMatters :=
  { relation := .other, actor := "法律"
    prerequisites := [], auditModelOmissions := true
    decode := fun text => do
      let body ← text.dropPrefix? "规定全国人民代表大会"
      decodeCoveredClauses "和" reservedElectionMattersMapping.decode body.toString }


/-- 全国人大的组成关系，五类代表来源的词项逐一核对；
整句映射记录同一组成命题，并非另加第六类来源。 -/
@[legal_model] def deputyComposition : CnLaw.LegalModel (List (OrgId × ElectingUnit)) :=
  ⟨electingUnitsModelBinding.reading,electingUnitsModelBinding.expected.map (fun u => (npcOrgId,u))⟩

@[legal_model] def deputyCompositionMapping : EnumerationMapping deputyComposition :=
  { entries := [("全国人民代表大会由省、自治区、直辖市、特别行政区和军队选出的代表组成",
      [(npcOrgId,.province),(npcOrgId,.autonomousRegion),(npcOrgId,.municipality),
       (npcOrgId,.specialAdministrativeRegion),(npcOrgId,.armedForces)])] }

@[legal_model, legal_organization_use] def deputyCompositionRefs :
    OrganizationReferences deputyCompositionMapping := ⟨fun (org,_) => some (.organization org)⟩

@[norm_projection] def deputyCompositionProjection : EnumerationProjection deputyComposition :=
  { relation := .composition, paragraphRelations := [.composition,.duty], actor := "全国人民代表大会"
    prerequisites := [], auditModelOmissions := true
    decode := fun text => do
      let units ← electingUnitsProjection.decode text
      return units.map (fun u => (npcOrgId,u)) }

/-- 代表选举主持机关从既有职权模型派生，而不是另造同名机关。
整句映射绑定主持机关及选举这一具体事项。 -/
@[legal_model] def electionPresidingActor : CnLaw.LegalModel (List (OrgId × Action)) :=
  ⟨institutionFunctionsModelBinding.reading,[(Function.presideDeputyElection.holder,.preside)]⟩

@[legal_model] def electionPresidingActorMapping : EnumerationMapping electionPresidingActor :=
  { entries := [("全国人民代表大会代表的选举由全国人民代表大会常务委员会主持",[(npcscOrgId,.preside)])] }

@[legal_model, legal_organization_use] def electionPresidingActorRefs :
    OrganizationReferences electionPresidingActorMapping := ⟨fun (org,_) => some (.organization org)⟩

@[norm_projection] def electionPresidingActorProjection : EnumerationProjection electionPresidingActor :=
  { relation := .procedure, actor := "全国人民代表大会常务委员会"
    prerequisites := []
    decode := fun text => do
      guard (text == "主持全国人民代表大会代表的选举")
      electionPresidingActorMapping.decode "全国人民代表大会代表的选举由全国人民代表大会常务委员会主持" }

/-- 第三款中的法律保留统一作用于两个明列事项。 -/
@[legal_model] def reservedElectionRuleMapping : EnumerationMapping reservedElectionMatters :=
  { entries := [("全国人民代表大会代表名额和代表产生办法由法律规定",[.deputyNumbers,.selectionMethod])] }


/-! ## 第60条：期限和表决条件的结构化证据分别核对
通常届期、通常选举截止和非常情况结束后的截止是不同的时钟。
非常情况延任的原文含全体组成人员三分之二以上，现有抽取未结构化该比例，
因此这里保留正式模型及其证明，但不将延任整句标为结构化通过。 -/

@[legal_model] def congressTermQuantity : CnLaw.LegalModel (List (Nat × CnLaw.Semantics.ComparisonConditions.Unit)) :=
  ⟨congressTermModelBinding.reading,[(ordinaryTermYears,.calendarYear)]⟩

@[legal_model] def congressTermQuantityMapping : EnumerationMapping congressTermQuantity :=
  { entries := [("每届任期五年",[(5,.calendarYear)])] }

@[norm_projection] def congressTermQuantityProjection : EnumerationProjection congressTermQuantity :=
  { relation := .procedure, actor := "全国人民代表大会"
    prerequisites := [], proceduralTiming := some "每届", quantityConstraint := some "五年"
    decode := congressTermQuantityMapping.decode }

@[legal_model] def congressTermOrgan : CnLaw.LegalModel (List OrgId) :=
  ⟨congressTermModelBinding.reading,[npcOrgId]⟩

@[legal_model] def congressTermOrganMapping : EnumerationMapping congressTermOrgan :=
  { entries := [("全国人民代表大会",[npcOrgId])] }

@[legal_model, legal_organization_use] def congressTermOrganRefs :
    OrganizationReferences congressTermOrganMapping := ⟨fun org => some (.organization org)⟩

@[norm_projection] def congressTermOrganProjection : EnumerationProjection congressTermOrgan :=
  { relation := .procedure, focus := .subject "每届任期五年"
    prerequisites := [], proceduralTiming := some "每届", quantityConstraint := some "五年"
    decode := congressTermOrganMapping.decode }

/-! ## 第61条：常会周期、临时召集的两条路径及本次主席团 -/

/-- 常会年度一次与召集机关分别建模；临时召集不算作常会周期的改变。 -/
@[legal_model] def annualSessionRule : CnLaw.LegalModel (List (OrgId × Nat × CnLaw.Semantics.ComparisonConditions.Unit)) :=
  ⟨{ source := constitutionFamily.source .amended2018 (.ordinary 61) "1" "全国人民代表大会会议每年举行一次，由全国人民代表大会常务委员会召集。"
     methods := [.literal], conclusion := "普通全国人大会议每年一次，由常委会召集。"
     scopeNote := "非本款随后规定的临时会议；不预设实际召开日期。" },
    [(Function.conveneSession.holder,1,.calendarYear)]⟩

@[legal_model] def annualSessionMapping : EnumerationMapping annualSessionRule :=
  { entries := [("全国人民代表大会会议每年举行一次，由全国人民代表大会常务委员会召集",[(npcscOrgId,1,.calendarYear)])] }

@[legal_model, legal_organization_use] def annualSessionRefs :
    OrganizationReferences annualSessionMapping := ⟨fun (org,_,_) => some (.organization org)⟩

@[norm_projection] def annualSessionProjection : EnumerationProjection annualSessionRule :=
  { relation := .procedure,actor := "全国人民代表大会常务委员会"
    prerequisites := ["全国人民代表大会会议每年举行一次"], proceduralTiming := some "每年"
    decode := fun text => do
      guard (text == "召集全国人民代表大会会议")
      annualSessionMapping.decode "全国人民代表大会会议每年举行一次，由全国人民代表大会常务委员会召集" }

/-- 两个触发条件是析取。比例以全国人大代表为分母而非常委会成员。 -/
@[legal_model, legal_non_action] inductive ExtraSessionTrigger where
  | committeeNecessity
  | deputyRatio (numerator denominator : Nat)
  deriving DecidableEq

@[legal_model] def extraordinaryTriggers : CnLaw.LegalModel (List ExtraSessionTrigger) :=
  ⟨{ (extraordinarySessionModelBinding.reading) with source :=
       (constitutionFamily.source .amended2018 (.ordinary 61) "1" "如果全国人民代表大会常务委员会认为必要，或者有五分之一以上的全国人民代表大会代表提议，可以临时召集全国人民代表大会会议。") },
    [.committeeNecessity,.deputyRatio 1 5]⟩

@[legal_model] def extraordinaryTriggerMapping : EnumerationMapping extraordinaryTriggers :=
  { entries := [("全国人民代表大会常务委员会认为必要",[.committeeNecessity]),
     ("五分之一以上的全国人民代表大会代表提议",[.deputyRatio 1 5])] }

@[norm_projection] def extraordinaryTriggersProjection : EnumerationProjection extraordinaryTriggers :=
  { relation := .procedure, actor := "全国人民代表大会常务委员会"
    prerequisites := ["全国人民代表大会常务委员会认为必要","或者有五分之一以上的全国人民代表大会代表提议"]
    quantityConstraint := some "五分之一以上", auditModelOmissions := true
    decode := fun text => do
      guard (text == "临时召集全国人民代表大会会议")
      let necessity ← extraordinaryTriggerMapping.decode "全国人民代表大会常务委员会认为必要"
      let ratio ← extraordinaryTriggerMapping.decode "五分之一以上的全国人民代表大会代表提议"
      return necessity ++ ratio }

/-- 召集临时会议的权能与触发条件分列；并不因此证明已经召开。 -/
@[legal_model] def extraordinaryConvening : CnLaw.LegalModel (List Action) :=
  ⟨extraordinaryTriggers.reading,[.convene]⟩

@[legal_model] def extraordinaryConveningMapping : EnumerationMapping extraordinaryConvening :=
  { entries := [("可以临时召集全国人民代表大会会议",[.convene])] }

@[norm_projection] def extraordinaryConveningProjection : EnumerationProjection extraordinaryConvening :=
  { relation := .procedure,actor := "全国人民代表大会常务委员会"
    prerequisites := ["全国人民代表大会常务委员会认为必要","或者有五分之一以上的全国人民代表大会代表提议"]
    quantityConstraint := some "五分之一以上"
    decode := fun text => extraordinaryConveningMapping.decode ("可以" ++ text) }

@[legal_model] def presidiumAppointment : CnLaw.LegalModel (List (OrgId × Action × OrgType)) :=
  ⟨presidiumModelBinding.reading,[(Function.electSessionPresidium.holder,.elect,presidiumType)]⟩

@[legal_model] def presidiumAppointmentMapping : EnumerationMapping presidiumAppointment :=
  { entries := [("全国人民代表大会举行会议的时候，选举主席团主持会议",[(npcOrgId,.elect,presidiumType)])] }

@[legal_model, legal_organization_use] def presidiumAppointmentRefs :
    OrganizationReferences presidiumAppointmentMapping := ⟨fun (_,_,org) => some (.organizationType org)⟩

@[norm_projection] def presidiumAppointmentProjection : EnumerationProjection presidiumAppointment :=
  { relation := .procedure, actor := "全国人民代表大会"
    prerequisites := ["全国人民代表大会举行会议的时候"]
    decode := fun text => do
      guard (text == "选举主席团主持会议")
      presidiumAppointmentMapping.decode "全国人民代表大会举行会议的时候，选举主席团主持会议" }


/-- 把“如果……或者……”连同明列的两个触发路径绑定；不是把两项
合并成必须同时满足的合取。结构字段已核对“或者”，执行谓词使用析取。 -/
@[legal_model] def extraordinaryAlternativeMapping : EnumerationMapping extraordinaryTriggers :=
  ⟨[("如果全国人民代表大会常务委员会认为必要，或者有五分之一以上的全国人民代表大会代表提议",
      [.committeeNecessity,.deputyRatio 1 5])],by simp,by simp,by decide,by decide⟩

/-! ### 第60条第二款：两个截止事件和延任条件
用历月和历年区分通常期限与非常情况结束后的期限。延任票数在抽取
条件字段缺失，保留完整法律模型及原文映射，但不登记伪通过投影。 -/
@[legal_model, legal_non_action] inductive ElectionDeadline where
  | beforeExpiry (months : Nat)
  | afterEmergency (years : Nat)
  deriving DecidableEq

@[legal_model] def ordinaryElectionDeadline : CnLaw.LegalModel (List (OrgId × ElectionDeadline)) :=
  ⟨ordinaryElectionBinding.reading,[(npcscOrgId,.beforeExpiry 2)]⟩

@[legal_model] def ordinaryElectionDeadlineMapping : EnumerationMapping ordinaryElectionDeadline :=
  ⟨[("全国人民代表大会任期届满的两个月以前，全国人民代表大会常务委员会必须完成下届全国人民代表大会代表的选举",[(npcscOrgId,.beforeExpiry 2)])],
    by simp,by simp,by decide,by decide⟩

@[legal_model, legal_organization_use] def ordinaryElectionDeadlineRefs :
    OrganizationReferences ordinaryElectionDeadlineMapping := ⟨fun (org,_) => some (.organization org)⟩

@[norm_projection] def ordinaryElectionDeadlineProjection : EnumerationProjection ordinaryElectionDeadline :=
  { relation := .procedure,actor := "全国人民代表大会常务委员会"
    prerequisites := ["全国人民代表大会任期届满的两个月以前"], proceduralTiming := some "任期届满的两个月以前"
    decode := fun text => do
      guard (text == "必须完成下届全国人民代表大会代表的选举")
      ordinaryElectionDeadlineMapping.decode "全国人民代表大会任期届满的两个月以前，全国人民代表大会常务委员会必须完成下届全国人民代表大会代表的选举" }

@[legal_model] def emergencyElectionDeadline : CnLaw.LegalModel (List (OrgId × ElectionDeadline)) :=
  ⟨{ (electionAfterEmergencyModelBinding.reading) with source :=
      (constitutionFamily.source .amended2018 (.ordinary 60) "2" "在非常情况结束后一年内，必须完成下届全国人民代表大会代表的选举。") },
    [(npcscOrgId,.afterEmergency 1)]⟩

/-- 句尾未重复书写常委会，主体来自同款此前明示的完成选举义务机关。
期限与义务来自句尾，不视为表决通过。 -/
@[legal_model] def emergencyElectionDeadlineMapping : EnumerationMapping emergencyElectionDeadline :=
  { entries := [("在非常情况结束后一年内，必须完成下届全国人民代表大会代表的选举",[(npcscOrgId,.afterEmergency 1)])] }

@[legal_model, legal_organization_use] def emergencyElectionDeadlineRefs :
    OrganizationReferences emergencyElectionDeadlineMapping := ⟨fun (org,_) => some (.organization org)⟩

@[norm_projection] def emergencyElectionDeadlineProjection : EnumerationProjection emergencyElectionDeadline :=
  { relation := .procedure, actor := "全国人民代表大会常务委员会"
    prerequisites := ["非常情况结束后一年内"], proceduralTiming := some "非常情况结束后一年内"
    decode := fun text => do
      guard (text == "必须完成下届全国人民代表大会代表的选举")
      emergencyElectionDeadlineMapping.decode "在非常情况结束后一年内，必须完成下届全国人民代表大会代表的选举" }

/-- 延任的前提和比例单独建模；不得从每届五年或非常情况单独推出延任。 -/
@[legal_model, legal_non_action] inductive ExtensionRequirement where
  | impossibleElection
  | qualifiedVote (organ : OrgId) (numerator denominator : Nat)
  deriving DecidableEq

@[legal_model] def extensionRequirements : CnLaw.LegalModel (List ExtensionRequirement) :=
  ⟨{ (extensionVoteModelBinding.reading) with source :=
      (constitutionFamily.source .amended2018 (.ordinary 60) "2" "如果遇到不能进行选举的非常情况，由全国人民代表大会常务委员会以全体组成人员的三分之二以上的多数通过，可以推迟选举，延长本届全国人民代表大会的任期。") },
    [.impossibleElection,.qualifiedVote npcscOrgId 2 3]⟩

@[legal_model] def extensionRequirementsMapping : EnumerationMapping extensionRequirements :=
  { entries := [("如果遇到不能进行选举的非常情况",[.impossibleElection]),
     ("由全国人民代表大会常务委员会以全体组成人员的三分之二以上的多数通过",[.qualifiedVote npcscOrgId 2 3])] }

@[legal_model, legal_organization_use] def extensionRequirementsRefs :
    OrganizationReferences extensionRequirementsMapping := ⟨fun requirement => match requirement with
    | .qualifiedVote org _ _ => some (.organization org)
    | .impossibleElection => none⟩

/-- 延任与推迟选举是两项效果；只有前述条件齐备才可行使。
此映射不声明现有 Norm 已证明表决门槛。 -/
@[legal_model] def extensionConsequences : CnLaw.LegalModel (List Action) :=
  ⟨extensionRequirements.reading,[.postpone,.extend]⟩

@[legal_model] def extensionConsequencesMapping : EnumerationMapping extensionConsequences :=
  { entries := [("可以推迟选举",[.postpone]),("延长本届全国人民代表大会的任期",[.extend])] }

end CnLaw.Semantics.Constitution.Congress
