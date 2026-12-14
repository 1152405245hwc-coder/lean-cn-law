import CnLaw.Semantics.Constitution.Editions
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers
import CnLaw.Semantics.Constitution.StateInstitutions.StateCouncil.Organization

/-!
# 全国人大及常委会议案、质询（第72、73条）

2004及2018年文本按身份、程序、会议及相对机关区分议案与质询。
不推定某次质询实际提出或相关程序完成。

## 提案权与质询权的范围
第72条分别规定人大代表及常委会组成人员依法在各自机关职权范围内提出议案。
第73条限定在全国人大会议期间或常委会会议期间依法律程序提出质询；国务院及各部委是明列受质询机关，
受质询者须答复。提出行为与答复义务的法律方向不同，不把受质询机关也作为提出权主体。
会议、身份、程序、实际质询相对机关均须外部核定；形式化不预测答复内容、期限或具体程序。
-/

namespace CnLaw.Semantics.Constitution.MotionsAndQuestions

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority CnLaw.LegalModel

/-! ## 第72条：依权限与程序提出议案 -/

/-- 第72、73条按人大代表或常委会组成人员区分提出动作的身份，不代表同一人拥有两种资格。 -/
@[legal_model, legal_non_action] inductive Capacity where | deputy | committeeMember deriving DecidableEq, Repr

/-- 把提出者身份映射到相应机关，仅供核验提出范围与会期条件，不从机关直接推断现实身份。 -/
@[legal_model] def Capacity.body : Capacity → OrgId
  | .deputy => npcOrgId
  | .committeeMember => npcscOrgId

/-- 本议案是否属于相应机关职权范围、是否符合法定程序，由调用方核验。
withinCompetence 和 procedure 分别表示议案在该机关职权范围内及依照法律程序提出；同时要求输入机关与提出者身份对应。 -/
@[legal_model] def mayPropose (capacity : Capacity) (body : OrgId) (withinCompetence procedure : FactStatus) :=
  FactStatus.all [.ofBool (capacity.body == body), withinCompetence, procedure]


@[legal_model] def proposalBinding :=
  CnLaw.LegalModel.mk
    { source := (constitutionFamily.source .amended2018 72 "1" "全国人民代表大会代表和全国人民代表大会常务委员会组成人员，有权依照法律规定的程序分别提出属于全国人民代表大会和全国人民代表大会常务委员会职权范围内的议案。"), methods := [.literal]
      conclusion := "人大代表及常委会组成人员分别依各自机关职权和法律程序提出议案。"
      scopeNote := "职权范围及依法程序是独立事实条件。" }
    ((mayPropose))

@[legal_model] def proposalCapacities : CnLaw.LegalModel (List Capacity) :=
  CnLaw.LegalModel.mk proposalBinding.reading [.deputy,.committeeMember]

@[legal_model] def proposalCapacityMapping : CnLaw.LegalModel.EnumerationMapping proposalCapacities :=
  { entries := [("全国人民代表大会代表",[.deputy]), ("全国人民代表大会常务委员会组成人员",[.committeeMember])] }


/-! ## 第73条：质询与答复义务 -/

/-- 第73条明列国务院及各部、各委员会，用 other 保留未在本条范围的比较对象。 -/
@[legal_model, legal_non_action] inductive Respondent where
  | stateCouncil | councilMinistry | councilCommission | other
  deriving DecidableEq, Repr

/- other 为不在第73条明列范围的受质询对象。 -/
attribute [legal_auxiliary "不属于本条明列受质询机关的比较标签"] Respondent.other

/-- 第73条以对应会议期间、明列受质询对象及法律程序为共同前提，身份不自动生成权限。 -/
@[legal_model] def mayInterpellate (capacity : Capacity) (sitting : OrgId → FactStatus) (target : Respondent)
    (procedure : FactStatus) :=
  FactStatus.all [sitting capacity.body, .ofBool (target != .other), procedure]

/-- 受质询机关负有答复义务。须查明该机关身份以及本质询案实际向其提出的事实。
实际向哪一机关提出质询是外部事实；只有被质询者与应答者匹配且 addressed 成立，才核验本条对应答义务。 -/
@[legal_model] def mustAnswer (queried respondent : OrgId) (addressed : FactStatus) :=
  (FactStatus.ofBool (queried == respondent)).and addressed


@[legal_model] def interpellationModelBinding :=
  CnLaw.LegalModel.mk
    { source := (constitutionFamily.source .amended2018 73 "1" "全国人民代表大会代表在全国人民代表大会开会期间，全国人民代表大会常务委员会组成人员在常务委员会开会期间，有权依照法律规定的程序提出对国务院或者国务院各部、各委员会的质询案。受质询的机关必须负责答复。"), methods := [.literal]
      conclusion := "人大代表或常委会组成人员在对应会议期间依法向国务院及部委质询，受质询机关必须答复。"
      scopeNote := "会议、程序与本次质询相对机关须核实。" }
    (((mayInterpellate, mustAnswer)))

@[legal_model] def interpellationTargets : CnLaw.LegalModel (List Respondent) :=
  CnLaw.LegalModel.mk interpellationModelBinding.reading [.stateCouncil,.councilMinistry,.councilCommission]

@[legal_model] def interpellationTargetMapping : CnLaw.LegalModel.EnumerationMapping interpellationTargets :=
  { entries := [("国务院或者",[.stateCouncil]), ("国务院各部",[.councilMinistry]), ("各委员会",[.councilCommission])] }


/-- 质询对象的组织名称指向已登记的国务院及部委类别；实际哪个机构
收到质询仍为外部事实。 -/
@[legal_model, legal_organization_use] def interpellationTargetRefs : OrganizationReferences interpellationTargetMapping :=
  ⟨fun
    | .stateCouncil => some (.organization stateCouncilOrgId)
    | .councilMinistry => some (.organizationType CnLaw.Semantics.Constitution.StateCouncil.ministryType)
    | .councilCommission => some (.organizationType CnLaw.Semantics.Constitution.StateCouncil.commissionType)
    | .other => none⟩

/-! ## 实际结构化对照：提出主体、事项、条件与答复义务分别核验 -/

/-- 议案的提出主体必须同时符合各自机关的职权范围及法律程序。
抽取事项与主体独立对照，不以出现「议案」一词推出提出权。 -/
@[legal_model] def proposalScope : CnLaw.LegalModel (List (Capacity × OrgId)) :=
  ⟨proposalBinding.reading,proposalCapacities.expected.map fun c => (c,c.body)⟩

@[legal_model] def proposalScopeMapping : EnumerationMapping proposalScope :=
  { entries := [("全国人民代表大会代表和全国人民代表大会常务委员会组成人员，有权依照法律规定的程序分别提出属于全国人民代表大会和全国人民代表大会常务委员会职权范围内的议案",
        [(.deputy,npcOrgId),(.committeeMember,npcscOrgId)])]
    termsPresent := by simp }

@[norm_projection] def proposalScopeProjection : EnumerationProjection proposalScope :=
  { relation := .right,actor := "全国人民代表大会代表和全国人民代表大会常务委员会组成人员",prerequisites := []
    decode := fun text => proposalScopeMapping.decode ("全国人民代表大会代表和全国人民代表大会常务委员会组成人员，" ++ text),auditModelOmissions := true }

/-- 第一分句的质询权不同于第二分句的答复义务。会期与身份的对应
是前提，而不是所有提出者均须同时参加两种会议。 -/
@[legal_model] def interpellationScope : CnLaw.LegalModel (List Respondent) :=
  ⟨{ source := constitutionFamily.source .amended2018 73 "1" "全国人民代表大会代表在全国人民代表大会开会期间，全国人民代表大会常务委员会组成人员在常务委员会开会期间，有权依照法律规定的程序提出对国务院或者国务院各部、各委员会的质询案。"
     methods := [.literal],conclusion := "对应会议期间依法向明列机关提出质询。"
     scopeNote := "会议和法定程序均须另查；不推出任何机关实际受质询。" },interpellationTargets.expected⟩

@[legal_model] def interpellationScopeMapping : EnumerationMapping interpellationScope :=
  { entries := [("全国人民代表大会代表在全国人民代表大会开会期间，全国人民代表大会常务委员会组成人员在常务委员会开会期间，有权依照法律规定的程序提出对国务院或者国务院各部、各委员会的质询案",[.stateCouncil,.councilMinistry,.councilCommission])]
    termsPresent := by simp }

@[norm_projection] def interpellationScopeProjection : EnumerationProjection interpellationScope :=
  { relation := .right,actor := "全国人民代表大会代表、全国人民代表大会常务委员会组成人员"
    prerequisites := ["在全国人民代表大会开会期间（代表）","在常务委员会开会期间（组成人员）"]
    decode := fun text => do
      let targets ← text.dropPrefix? "依照法律规定的程序提出对"
      let targets ← targets.toString.dropSuffix? "的质询案"
      guard (targets.toString == "国务院或者国务院各部、各委员会")
      interpellationScopeMapping.decode ("全国人民代表大会代表在全国人民代表大会开会期间，全国人民代表大会常务委员会组成人员在常务委员会开会期间，有权" ++ text)
    auditModelOmissions := true }

/-- 收到质询的机关负有答复义务。抽取中的「收到质询案」对应原文
「受质询」，只核验实际受质询这一事实前提，不添加答复期限。 -/
@[legal_model] def answerDuty : CnLaw.LegalModel (List Bool) :=
  ⟨{ source := constitutionFamily.source .amended2018 73 "1" "受质询的机关必须负责答复。"
     methods := [.literal],conclusion := "受质询机关负有答复义务。"
     scopeNote := "须实际受质询；不确定内容、形式或期限。" },
     [mustAnswer stateCouncilOrgId stateCouncilOrgId .established == .established]⟩

@[legal_model] def answerDutyMapping : EnumerationMapping answerDuty :=
  { entries := [("受质询的机关必须负责答复",[true])] }

@[norm_projection] def answerDutyProjection : EnumerationProjection answerDuty :=
  { relation := .duty,actor := "受质询的机关",prerequisites := ["收到质询案"]
    decode := fun text => do
      guard (text == "负责答复")
      answerDutyMapping.decode "受质询的机关必须负责答复" }

end CnLaw.Semantics.Constitution.MotionsAndQuestions
