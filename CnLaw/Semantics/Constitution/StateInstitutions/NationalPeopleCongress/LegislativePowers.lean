import CnLaw.Semantics.Constitution.Editions
import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Kernel.VotingThreshold
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Congress

/-!
# 全国人民代表大会立法职权、修宪提议与表决（宪法第62条第1—3项、第64条）

法源：2018年3月11日修正文本，见 https://www.cac.gov.cn/2018-03/22/c_1122572643.htm。

1. 第62条第1—3项：明确全国人大修改宪法、监督宪法实施、制定与修改基本法律的职权。
   这里的职权归属不是排他性判断；常委会的有关职权另见第67条。
2. 第64条第1款：修宪提议是常委会提出或者五分之一以上代表提议的析取条件；
   通过则另须全体代表三分之二以上赞成。两者不能相互替代。
3. 第64条第2款：法律和其他议案须全体代表过半数通过，恰好一半不满足。

计数口径：total 为全体代表数而非实到代表数，yes 为赞成票；
通过整数乘法表示法定比例，避免整数除法截断。模型拒绝零分母及超过总人数的票数。
不判断会议出席门槛、具体基本法律性质、代表资格、票数真实性、程序其他要求或议案生效。
原文与解释绑定是可追溯的建模依据，不代表已取得法定有权解释。

## 计算及可核验的结论
第64条第一款的提议是机关提出与代表比例条件的析取，通过则是另一法律条件；分母均按该条所定全体代表而非出席者。
第二款的过半数为严格不等式，不能改作半数以上。计数口径只有在总数非零且赞成票合法范围时才成立。
当前第一款修宪通过门槛在真实 Norm 的完整引句中保留，但并未成为该记录的结构化通过字段，因此独立对照明确区分引句见证和结构字段。
普通议案的半数边界实际模型变异已由核验发现；不由这些计算得出会议已达到出席要求或议案已经生效。
-/
namespace CnLaw.Semantics.Constitution.LegislativePowers

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 第62条第1—3项：立法及监督职权 -/

/-- 第62条第1—3项明列的行为类别。立法与监督分别建模，不把监督等同制定法律。 -/
@[legal_model, legal_action] inductive Function where
  | amendConstitution | superviseImplementation | enactBasicLaw | amendBasicLaw
  deriving DecidableEq, Repr

/-- 此处识别本条明列的职权主体。第67条另行规定常委会的监督权；议案是否属于基本法律须另行认定。 -/
@[legal_model] def holder (_ : Function) := orgIdOfBody .npc


@[legal_model] def legislativeFunctionsModelBinding :=
  CnLaw.LegalModel.mk
    { source := (constitutionFamily.source .amended2018 62 "1.1" "（一）修改宪法；"), methods := [.literal]
      conclusion := "全国人大修改宪法、监督实施，并制定修改基本法律。"
      scopeNote := "基本法律性质和具体程序须另查。"
      supporting := [⟨(constitutionFamily.source .amended2018 62 "1.2" "（二）监督宪法的实施；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(constitutionFamily.source .amended2018 62 "1.3" "（三）制定和修改刑事、民事、国家机构的和其他的基本法律；"),.relatedProvision,"同一判断所涉独立条文。"⟩] }
    ((holder))

@[legal_model] def legislativeFunctions : CnLaw.LegalModel (List Function) :=
  CnLaw.LegalModel.mk legislativeFunctionsModelBinding.reading [.amendConstitution,.superviseImplementation,.enactBasicLaw,.amendBasicLaw]

@[legal_model] def legislativeFunctionMapping : CnLaw.LegalModel.EnumerationMapping legislativeFunctions :=
  { entries := [("修改宪法",[.amendConstitution]), ("监督宪法的实施",[.superviseImplementation]), ("制定和修改",[.enactBasicLaw,.amendBasicLaw])] }


/-! ## 第64条：修宪提议与不同议案的表决（第一款法源复用） -/

/-! ### 修宪提议 -/

/-- 第64条的修宪提议与临时会议提议虽可复用比例计算，法律事件各异。首项输入指常委会实际提出修宪提议。
常委会提出修宪可满足提议条件，独立代表路径要求总人数正、提议人数合法且五倍提议人数不小于总数；不要求两个路径同时满足。 -/
@[legal_model] def amendmentProposal (committeeProposes : Bool) (deputies total : Nat) : Bool :=
  committeeProposes || (total > 0 && deputies ≤ total && 5 * deputies ≥ total)


@[legal_model] def amendmentProposalModelBinding :=
  CnLaw.LegalModel.mk
    { source := (constitutionFamily.source .amended2018 64 "1" "宪法的修改，由全国人民代表大会常务委员会或者五分之一以上的全国人民代表大会代表提议，并由全国人民代表大会以全体代表的三分之二以上的多数通过。"), methods := [.literal]
      conclusion := "常委会提出或五分之一以上代表提议修宪。"
      scopeNote := "分母为全体代表，提议与表决通过分开。" }
    ((amendmentProposal))

/-! ### 表决通过 -/

/-- 第64条两种表决事项的分类，其通过门槛不同。 -/
@[legal_model, legal_non_action] inductive Motion where
  | constitutionalAmendment | lawOrOtherBill
  deriving DecidableEq, Repr

/-- 只核对人大赞成票门槛。修宪允许恰好三分之二；普通议案须严格超过一半。
机关、票数计数及分母的真实性由调用方核定。
motion 决定严格或包含等号的门槛；actor 须为全国人大，yes 不超过正的 total。模型只核验赞成票规则，不含会议法定人数。 -/
@[legal_model] def adoptedByVote (motion : Motion) (actor : OrgId) (yes total : Nat) : Bool :=
  some actor == orgIdOfBody .npc && total > 0 && yes ≤ total &&
    match motion with
    | .constitutionalAmendment => 3 * yes ≥ 2 * total
    | .lawOrOtherBill => 2 * yes > total


@[legal_model] def adoptionVoteModelBinding :=
  CnLaw.LegalModel.mk
    { source := amendmentProposalModelBinding.reading.source, methods := [.literal]
      conclusion := "修宪须全体代表三分之二以上，法律及其他议案须全体代表过半数。"
      scopeNote := "只核验赞成票法定门槛，不等于会议出席条件或程序合法。"
      supporting := [⟨(constitutionFamily.source .amended2018 64 "2" "法律和其他议案由全国人民代表大会以全体代表的过半数通过。"),.relatedProvision,"同一判断所涉独立条文。"⟩] }
    ((adoptedByVote))

@[legal_model] def motionTypes : CnLaw.LegalModel (List Motion) :=
  CnLaw.LegalModel.mk adoptionVoteModelBinding.reading [.constitutionalAmendment,.lawOrOtherBill]

@[legal_model] def motionTypeMapping : CnLaw.LegalModel.EnumerationMapping motionTypes :=
  { entries := [("宪法的修改",[.constitutionalAmendment]), ("法律和其他议案",[.lawOrOtherBill])] }


/-! ## 共享动作概念的本条解释适配
只提供该法律语境下的动作词义成分，不改变主体、对象、程序及外部事实条件。 -/

@[legal_model] def legislativeFunctionConcepts : CnLaw.LegalModel (Function → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk legislativeFunctionsModelBinding.reading
    (fun
      | .amendConstitution => [.amend]
      | .superviseImplementation => [.supervise,.implement]
      | .enactBasicLaw => [.enact]
      | .amendBasicLaw => [.amend])


/-! ## 第62条第1—3项的实际职权记录与第64条两种表决范围 -/
open CnLaw.LegalModel
open CnLaw.VotingThreshold

@[legal_model] def constitutionalAmendmentPower : CnLaw.LegalModel (List Function) :=
  ⟨legislativeFunctionsModelBinding.reading,[.amendConstitution]⟩

@[legal_model] def constitutionalAmendmentPowerMapping : EnumerationMapping constitutionalAmendmentPower :=
  { entries := [("修改宪法",[.amendConstitution])] }

@[norm_projection] def constitutionalAmendmentPowerProjection : EnumerationProjection constitutionalAmendmentPower :=
  { relation := .authority,actor := "全国人民代表大会",prerequisites := []
    decode := constitutionalAmendmentPowerMapping.decode }

@[legal_model] def superviseConstitutionImplementation : CnLaw.LegalModel (List Function) :=
  ⟨{ source := constitutionFamily.source .amended2018 62 "1.2" "（二）监督宪法的实施；"
     methods := [.literal],conclusion := "全国人大监督宪法实施。"
     scopeNote := "不排除第67条另授予常委会的监督权。" },[.superviseImplementation]⟩

@[legal_model] def superviseConstitutionImplementationMapping : EnumerationMapping superviseConstitutionImplementation :=
  { entries := [("监督宪法的实施",[.superviseImplementation])] }

@[norm_projection] def superviseConstitutionImplementationProjection : EnumerationProjection superviseConstitutionImplementation :=
  { relation := .authority,actor := "全国人民代表大会",prerequisites := []
    decode := superviseConstitutionImplementationMapping.decode }

/-- 其他基本法律仍须属于基本法律；不由兜底词自动认定某一普通法律应
由全国人大制定。实际基本法律性质可能须独立认定。 -/
@[legal_model, legal_non_action] inductive BasicLawClass where
  | criminal | civil | stateInstitutions | otherBasicLaw
  deriving DecidableEq

@[legal_model] def basicLegislationPowers : CnLaw.LegalModel (List (Function × BasicLawClass)) :=
  ⟨{ source := constitutionFamily.source .amended2018 62 "1.3" "（三）制定和修改刑事、民事、国家机构的和其他的基本法律；"
     methods := [.literal],conclusion := "全国人大制定及修改所列基本法律，其他基本法律保留其法定范围。"
     scopeNote := "基本法律性质另查，不把兜底等同于任何法律。" },
    ([BasicLawClass.criminal,.civil,.stateInstitutions,.otherBasicLaw]).flatMap
      (fun target => [(Function.enactBasicLaw,target),(.amendBasicLaw,target)])⟩

@[legal_model] def basicLegislationMapping : EnumerationMapping basicLegislationPowers :=
  { entries := [("制定和修改刑事、民事、国家机构的和其他的基本法律",
    [(.enactBasicLaw,.criminal),(.amendBasicLaw,.criminal),(.enactBasicLaw,.civil),(.amendBasicLaw,.civil),
     (.enactBasicLaw,.stateInstitutions),(.amendBasicLaw,.stateInstitutions),(.enactBasicLaw,.otherBasicLaw),(.amendBasicLaw,.otherBasicLaw)])] }

@[norm_projection] def basicLegislationProjection : EnumerationProjection basicLegislationPowers :=
  { relation := .authority,actor := "全国人民代表大会",prerequisites := [],auditModelOmissions := true
    decode := basicLegislationMapping.decode }

/-- 第62条的统领句确定各项共同机关及职权性质，子项须分别核验。 -/
@[legal_model] def congressPowerIntroduction : CnLaw.LegalModel (List OrgId) :=
  ⟨{ source := constitutionFamily.source .amended2018 62 "1" "全国人民代表大会行使下列职权："
     methods := [.literal],conclusion := "各编号项共同的权能行使主体为全国人大。"
     scopeNote := "具体职权及条件来自各项，不由总句推出其他权限。" },[npcOrgId]⟩

@[legal_model] def congressPowerIntroductionMapping : EnumerationMapping congressPowerIntroduction :=
  { entries := [("全国人民代表大会行使下列职权",[npcOrgId])] }

@[legal_model, legal_organization_use] def congressPowerIntroductionRefs : OrganizationReferences congressPowerIntroductionMapping :=
  ⟨fun organ => some (.organization organ)⟩

@[norm_projection] def congressPowerIntroductionProjection : EnumerationProjection congressPowerIntroduction :=
  { relation := .authority,actor := "全国人民代表大会",prerequisites := [],introductionSuffix := some "行使下列职权："
    decode := fun text => do
      let phrase ← text.dropSuffix? "："
      congressPowerIntroductionMapping.decode phrase.toString }

/-! ### 第64条：分别核验修宪提议、普通议案赞成票及真实 Norm 漏抽
使用共享比例值表达法定门槛，现有 adoptedByVote 仍为独立的全体代表
赞成票判断，不引入出席门槛或任何人数扣减。 -/

@[legal_model, legal_non_action] inductive AmendmentProposer where
  | standingCommittee | deputies (ratio : RatioThreshold)
  deriving DecidableEq

@[legal_model] def amendmentProposerAlternatives : CnLaw.LegalModel (List AmendmentProposer) :=
  ⟨amendmentProposalModelBinding.reading,[.standingCommittee,.deputies ⟨1,5,.atLeast⟩]⟩

@[legal_model] def amendmentProposerMapping : EnumerationMapping amendmentProposerAlternatives :=
  { entries := [("宪法的修改，由全国人民代表大会常务委员会或者五分之一以上的全国人民代表大会代表提议",
    [.standingCommittee,.deputies ⟨1,5,.atLeast⟩])]
    termsPresent := by simp }

@[norm_projection] def amendmentProposerProjection : EnumerationProjection amendmentProposerAlternatives :=
  { relation := .procedure,focus := .subject "提议修改宪法",prerequisites := [],quantityConstraint := some "五分之一以上"
    auditModelOmissions := true,decode := fun text => amendmentProposerMapping.decode ("宪法的修改，由" ++ text ++ "提议") }

/-- 第64条赞成票的法定比例，基数为全体代表。共享计算本身没有法律
分母；这里约定基数恰为全体法定代表数，不能扣减或换成出席人数。 -/
@[legal_model] def adoptionThreshold : Motion → RatioThreshold
  | .constitutionalAmendment => atLeastTwoThirds
  | .lawOrOtherBill => strictHalf

@[legal_model] def adoptionThresholdBinding : CnLaw.LegalModel (Motion → RatioThreshold) :=
  ⟨adoptionVoteModelBinding.reading,adoptionThreshold⟩

theorem adoptedByVote_matches_threshold (motion : Motion) (actor : OrgId) (yes total : Nat) :
    adoptedByVote motion actor yes total =
      (some actor == orgIdOfBody .npc && total > 0 && yes ≤ total &&
        (adoptionThreshold motion).meets yes total) := by
  cases motion <;> simp [adoptedByVote,adoptionThreshold,atLeastTwoThirds,strictHalf,RatioThreshold.meets] <;> rfl

/-- 以全体十二名代表作同一分母，分别核验严格过半与包含等号的三分之二。
这里没有出席人数参数，不能把不足票数用减少出席分母补足。
计数有效性已由通用阈值等价定理覆盖，不再复制通用输入防护算例。 -/
example : adoptedByVote .lawOrOtherBill npcOrgId 6 12 = false ∧
    adoptedByVote .lawOrOtherBill npcOrgId 7 12 = true ∧
    adoptedByVote .constitutionalAmendment npcOrgId 7 12 = false ∧
    adoptedByVote .constitutionalAmendment npcOrgId 8 12 = true := by decide

/-- 提议与通过不能相互替代：常委会路径独立成立，代表路径须达到全体五分之一。
这个算例只检查已核定的提议事实；不将提议成立推出修宪已通过。 -/
example : amendmentProposal true 0 12 = true ∧
    amendmentProposal false 2 12 = false ∧
    amendmentProposal false 3 12 = true := by decide

@[legal_model] def ordinaryMotionVote : CnLaw.LegalModel (List (Motion × RatioThreshold)) :=
  ⟨{ source := constitutionFamily.source .amended2018 64 "2" "法律和其他议案由全国人民代表大会以全体代表的过半数通过。"
     methods := [.literal],conclusion := "法律和其他议案须全体代表过半数通过。"
     scopeNote := "严格超过一半，不含出席人数门槛，不以实到人数替代全体。" },
    [(.lawOrOtherBill,adoptionThreshold .lawOrOtherBill)]⟩

@[legal_model] def ordinaryMotionVoteMapping : EnumerationMapping ordinaryMotionVote :=
  { entries := [("法律和其他议案由全国人民代表大会以全体代表的过半数通过",[(.lawOrOtherBill,⟨1,2,.strictlyMore⟩)])] }

@[norm_projection] def ordinaryMotionVoteProjection : EnumerationProjection ordinaryMotionVote :=
  { relation := .procedure,actor := "全国人民代表大会",prerequisites := [],quantityConstraint := some "过半数"
    decode := fun text => do
      guard (text == "以全体代表的过半数通过法律和其他议案")
      ordinaryMotionVoteMapping.decode "法律和其他议案由全国人民代表大会以全体代表的过半数通过" }

/-- 修宪通过门槛虽在真实引句中明示，当前实际抽取只给出提议路径。
保留独立法源与比例映射，不能用提议投影替代表决通过核验。 -/
@[legal_model] def constitutionalAmendmentVote : CnLaw.LegalModel (List (Motion × RatioThreshold)) :=
  ⟨adoptionThresholdBinding.reading,[(.constitutionalAmendment,adoptionThreshold .constitutionalAmendment)]⟩

@[legal_model] def constitutionalAmendmentVoteMapping : EnumerationMapping constitutionalAmendmentVote :=
  { entries := [("并由全国人民代表大会以全体代表的三分之二以上的多数通过",[(.constitutionalAmendment,⟨2,3,.atLeast⟩)])] }

end CnLaw.Semantics.Constitution.LegislativePowers
