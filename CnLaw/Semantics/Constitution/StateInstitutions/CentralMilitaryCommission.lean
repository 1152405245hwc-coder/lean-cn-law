import CnLaw.Semantics.Constitution.GeneralPrinciples.StateOrgans
import CnLaw.Semantics.Constitution.Editions
import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeLists
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Personnel
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.StandingCommitteeTerm

/-!
# 中央军事委员会（第93、94条）

第93条分别涉及机关定位、职务组成、主席负责制与届期；第94条明列负责对象。
1982、2004及2018年正文相同；历史正文见证不等于历史抽取核验。

## 法律含义与核验边界
第93条中的领导全国武装力量、主席负责制、委员会组成及届期属于不同规范命题。
组成名单的“主席”是单数职务表述，本模型采用一席的普通文义解释；“若干”只表达未确定数量，不补写人数。
第94条明示主席向全国人大和常委会负责。与国务院第92条明列“负责并报告工作”相比，这里没有把报告义务纳入本条模型；
不据此否定其他法源可能规定报告义务。有关真实人员、人数、任职及具体职权均需外部证据。
回归以主席对人大负责和总理不属于本条责任主体为对照；1982、2004、2018正文见证不等同于旧版结构化数据审核。
-/

namespace CnLaw.Semantics.Constitution.CentralMilitaryCommission

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 第93条第1款：机关定位 -/

/-- 第93条第一款只把领导全国武装力量的机关确定为中央军委；此识别不是对任何具体命令、个人职权或行动条件的授权。 -/
@[legal_model] def leadershipHolder : CommitteeLists.OversightTarget := .militaryCommission


@[legal_model] def militaryLeadershipModelBinding : CnLaw.LegalModel (CommitteeLists.OversightTarget) :=
  ⟨{ source := (constitutionFamily.source .amended2018 (.ordinary 93) "1" "中华人民共和国中央军事委员会领导全国武装力量。"), methods := [.literal]
     conclusion := "中央军委是该条规定的领导机关。"
     scopeNote := "仅机关识别，不推定具体行动权限。" },
   leadershipHolder⟩

/-! ## 第93条第2—5款：组成人员与人数表述 -/

/-- 第93条第二至五款所列的三个职务类别：主席、副主席、委员。类型不含实际任职人，人数另由数量表述记录。 -/
@[legal_model, legal_non_action] inductive Seat where | chair | viceChair | member deriving DecidableEq

/-- 第93条第3—5款的数量表述：一席为单数职务的模型读法，若干不设定具体人数。 -/
@[legal_model, legal_non_action] inductive NumberSpecified where | one | several deriving DecidableEq

/-- 第93条明列主席、副主席和委员三类职务；列表表达组成类型，并非实际在任人员名册。 -/
@[legal_model] def composition : List (Seat × NumberSpecified) :=
  [(.chair,.one),(.viceChair,.several),(.member,.several)]


@[legal_model] def compositionBinding : CnLaw.LegalModel (List (Seat × NumberSpecified)) :=
  ⟨{ source := (constitutionFamily.source .amended2018 (.ordinary 93) "2" "中央军事委员会由下列人员组成："), methods := [.literal]
     conclusion := "条文列主席、副主席若干人、委员若干人；模型将单数主席解释为一席。"
     scopeNote := "职务类别和人数表述，不推定实际人数。"
     supporting := [⟨(constitutionFamily.source .amended2018 (.ordinary 93) "3" "主席，"),.relatedProvision,"主席的单数职务表述。"⟩,
       ⟨(constitutionFamily.source .amended2018 (.ordinary 93) "4" "副主席若干人，"),.relatedProvision,"副主席人数。"⟩,
       ⟨(constitutionFamily.source .amended2018 (.ordinary 93) "5" "委员若干人。"),.relatedProvision,"委员人数。"⟩] },
   composition⟩

/-- 明列三类职务及其数量读法以各子款原文为依据；单数主席不是补写“一人”。 -/
@[legal_model] def compositionMapping : CnLaw.LegalModel.EnumerationMapping compositionBinding :=
  { entries := [("主席，",[(.chair,.one)]), ("副主席若干人",[(.viceChair,.several)]),
      ("委员若干人",[(.member,.several)])] }

/-- 真实组成核验只声明本条实际词义；抽取可省去主席后的逗号。
漏项、错配、换序等一般行为由通用核验回归覆盖，不为本条另造反例。 -/
@[norm_projection] def compositionProjection : CnLaw.LegalModel.EnumerationProjection compositionBinding :=
  { relation := .composition, actor := "中央军事委员会",
    prerequisites := []
    decode := fun text => do
      guard (text.startsWith "由" && text.endsWith "组成")
      ((text.drop 1 |>.dropEnd 2).toString.splitOn "、").mapM fun token => do
        let canonical := if token == "主席" then "主席，" else token
        let [value] ← compositionMapping.decode canonical | none
        return value }

/-! ## 第93条第6款：主席负责制 -/

/-- 主席负责制中的负责职务是中央军委主席；不要与国务院总理负责制混用。 -/
@[legal_model] def responsibleOffice : Personnel.Office := .militaryChair


@[legal_model] def militaryChairResponsibilityModelBinding : CnLaw.LegalModel (Personnel.Office) :=
  ⟨{ source := (constitutionFamily.source .amended2018 (.ordinary 93) "6" "中央军事委员会实行主席负责制。"), methods := [.literal]
     conclusion := "中央军委实行主席负责制。"
     scopeNote := "仅负责职务，不等同于所有具体授权。" },
   responsibleOffice⟩

/-! ## 第93条第7款：任期 -/

/-- 复用届期相等的一般判断，由本条的解释关联确定适用机关。 -/
@[legal_model] abbrev sameTerm := StandingCommitteeTerm.sameTerm


@[legal_model] def militaryTermModelBinding : CnLaw.LegalModel (Nat → Nat → Bool) :=
  ⟨{ source := (constitutionFamily.source .amended2018 (.ordinary 93) "7" "中央军事委员会每届任期同全国人民代表大会每届任期相同。"), methods := [.literal]
     conclusion := "中央军委每届任期同全国人大每届任期相同。"
     scopeNote := "任期相等，不推定个案任期起止。" },
   sameTerm⟩

/-! ## 第94条：负责对象与义务范围 -/

/-- 第94条明列两个负责对象；本条未规定报告工作的义务，其他法源另查。
仅当输入职务为军委主席时返回第94条两项负责对象；其它职务的空名单只表示不由本条明列。 -/
@[legal_model] def answerableTo (office : Personnel.Office) : List OrgId :=
  if office == responsibleOffice then [npcOrgId,npcscOrgId] else []

/-- 负责与报告工作是可区分的义务类型；第94条只明列前者。 -/
@[legal_model, legal_action] inductive Duty where | responsibility | reporting deriving DecidableEq

/- 报告工作为比较用的非本条义务类型，不以第94条的沉默否定其他法源。 -/
attribute [legal_auxiliary "用于区别本条未列的报告工作义务，不是第94条明列"] Duty.reporting

/-- 限定为第94条明文的义务类型。其他法源中的义务另行核对。
在本条列明的负责对象中仅返回负责义务，不返回报告工作义务；受任职、相对机关的实际事实约束。 -/
@[legal_model] def expressDuties (office : Personnel.Office) (recipient : OrgId) : List Duty :=
  if (answerableTo office).contains recipient then [.responsibility] else []


@[legal_model] def responsibilityBinding : CnLaw.LegalModel (List OrgId) :=
  ⟨{ source := (constitutionFamily.source .amended2018 (.ordinary 94) "1" "中央军事委员会主席对全国人民代表大会和全国人民代表大会常务委员会负责。"), methods := [.literal]
     conclusion := "主席对全国人大和常委会负责。"
     scopeNote := "仅第94条明列负责对象。" },
   answerableTo responsibleOffice⟩

@[legal_model] def militaryAccountabilityModelBinding : CnLaw.LegalModel (Personnel.Office → OrgId → List Duty) :=
  ⟨{ source := responsibilityBinding.reading.source, methods := [.literal]
     conclusion := "主席对两个机关负责，本条未明列报告义务。"
     scopeNote := "本条明列义务；其他法源另查。" },
   expressDuties⟩

@[legal_model] def responsibilityMapping : CnLaw.LegalModel.EnumerationMapping responsibilityBinding :=
  { entries := [("全国人民代表大会和", [npcOrgId]), ("全国人民代表大会常务委员会", [npcscOrgId])] }

@[legal_model] def dutyBinding : CnLaw.LegalModel (List Duty) :=
  CnLaw.LegalModel.mk militaryAccountabilityModelBinding.reading
    (expressDuties .militaryChair npcOrgId)
@[legal_model] def dutyMapping : CnLaw.LegalModel.EnumerationMapping dutyBinding :=
  { entries := [("负责", [.responsibility])] }

/-- 负责主体为中央军委主席这一具体职务，不是中央军委整体。 -/
@[legal_model] def accountabilityOffice : LegalModel (List Personnel.Office) :=
  ⟨responsibilityBinding.reading,[responsibleOffice]⟩

@[legal_model] def accountabilityOfficeMapping : LegalModel.EnumerationMapping accountabilityOffice :=
  { entries := [("中央军事委员会主席",[.militaryChair])] }

@[norm_projection] def accountabilityOfficeProjection : LegalModel.EnumerationProjection accountabilityOffice :=
  { relation := .duty
    focus := .subject "对全国人民代表大会和全国人民代表大会常务委员会负责"
    prerequisites := [], decode := accountabilityOfficeMapping.decode }

@[legal_model, legal_organization_use] def responsibilityRefs :
    CnLaw.Organization.OrganizationReferences responsibilityMapping := ⟨fun id => some (.organization id)⟩

/-- “对……负责”是带相对机关的义务；并列要求两个负责对象。
配对的语义值来自既有 expressDuties，不从对象名单推定报告义务。 -/
@[legal_model] def accountabilityRelations : LegalModel (List (OrgId × Duty)) :=
  ⟨responsibilityBinding.reading,
   (answerableTo responsibleOffice).flatMap (fun id => (expressDuties responsibleOffice id).map (fun duty => (id,duty)))⟩

@[legal_model] def accountabilityRelationsMapping : LegalModel.EnumerationMapping accountabilityRelations :=
  { entries := [("对全国人民代表大会和全国人民代表大会常务委员会负责",
    [(npcOrgId,.responsibility),(npcscOrgId,.responsibility)])] }

@[legal_model, legal_organization_use] def accountabilityRelationRefs :
    CnLaw.Organization.OrganizationReferences accountabilityRelationsMapping := ⟨fun pair => some (.organization pair.1)⟩

@[norm_projection] def accountabilityRelationsProjection : LegalModel.EnumerationProjection accountabilityRelations :=
  { relation := .duty, actor := "中央军事委员会主席",
    prerequisites := [], decode := accountabilityRelationsMapping.decode, auditModelOmissions := true }

/-! ## 模型回归 -/

-- 第94条第一正例：军委主席对全国人大承担本条明示负责义务，不增加报告义务。
example : expressDuties .militaryChair npcOrgId = [.responsibility] := by decide

-- 相同相对机关但职务换为总理，不能适用第94条；这不否定总理依其他条款承担责任。
example : expressDuties .premier npcOrgId = [] := by decide

/-! ## 共享动作概念的本条解释适配
只提供该法律语境下的动作词义成分，不改变主体、对象、程序及外部事实条件。 -/

@[legal_model] def militaryDutyActionConcepts : CnLaw.LegalModel (Duty → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk militaryAccountabilityModelBinding.reading
    (fun
      | .responsibility => [.beResponsible]
      | .reporting => [])


/-! ## 第93条: 明列机关、指称范围、组成和届期的实际记录 -/
open CnLaw.Semantics.Shared.ActionVocabulary (Action)

@[legal_model] def militaryLeadershipRelation : CnLaw.LegalModel (List (Action × OrgType)) :=
  ⟨militaryLeadershipModelBinding.reading,[(.lead,StateInstitutions.armedForcesType)]⟩

@[legal_model] def militaryLeadershipRelationMapping : CnLaw.LegalModel.EnumerationMapping militaryLeadershipRelation :=
  { entries := [("领导全国武装力量",[(.lead,StateInstitutions.armedForcesType)])] }

@[norm_projection] def militaryLeadershipRelationProjection : CnLaw.LegalModel.EnumerationProjection militaryLeadershipRelation :=
  { relation := .authority, actor := "中华人民共和国中央军事委员会"
    prerequisites := [], 
    decode := militaryLeadershipRelationMapping.decode }

@[legal_model] def militaryLeadershipActor : CnLaw.LegalModel (List OrgId) :=
  ⟨militaryLeadershipModelBinding.reading,[centralMilitaryCommissionOrgId]⟩

@[legal_model] def militaryLeadershipActorMapping : CnLaw.LegalModel.EnumerationMapping militaryLeadershipActor :=
  { entries := [("中华人民共和国中央军事委员会",[centralMilitaryCommissionOrgId])] }

@[norm_projection] def militaryLeadershipActorProjection : CnLaw.LegalModel.EnumerationProjection militaryLeadershipActor :=
  { relation := .authority, focus := .subject "领导全国武装力量"
    prerequisites := [], 
    decode := militaryLeadershipActorMapping.decode }

@[legal_model] def militaryCompositionHeadingMapping : LegalModel.EnumerationMapping compositionBinding :=
  { entries := [("中央军事委员会由下列人员组成",[(.chair,.one),(.viceChair,.several),(.member,.several)])] }

@[legal_model] def militarySeatChair : CnLaw.LegalModel (List  (Seat × NumberSpecified)) :=
  ⟨{ source := constitutionFamily.source .amended2018 93 "3" "主席，", methods := [.literal]
     conclusion := "本款明列职务和数量读法。"
     scopeNote := "不推定实际任职或具体人数。" },[(.chair,.one)]⟩

@[legal_model] def militarySeatChairMapping : CnLaw.LegalModel.EnumerationMapping militarySeatChair :=
  { entries := [("主席",[(.chair,.one)])] }

@[norm_projection] def militarySeatChairProjection : CnLaw.LegalModel.EnumerationProjection militarySeatChair :=
  { relation := .composition, actor := "中央军事委员会组成人员"
    prerequisites := [], 
    decode := militarySeatChairMapping.decode }

@[legal_model] def militarySeatViceChair : CnLaw.LegalModel (List  (Seat × NumberSpecified)) :=
  ⟨{ source := constitutionFamily.source .amended2018 93 "4" "副主席若干人，", methods := [.literal]
     conclusion := "本款明列职务和数量读法。"
     scopeNote := "不推定实际任职或具体人数。" },[(.viceChair,.several)]⟩

@[legal_model] def militarySeatViceChairMapping : CnLaw.LegalModel.EnumerationMapping militarySeatViceChair :=
  { entries := [("副主席若干人",[(.viceChair,.several)])] }

@[norm_projection] def militarySeatViceChairProjection : CnLaw.LegalModel.EnumerationProjection militarySeatViceChair :=
  { relation := .composition, actor := "中央军事委员会组成人员"
    prerequisites := [], 
    decode := militarySeatViceChairMapping.decode }

@[legal_model] def militarySeatMember : CnLaw.LegalModel (List  (Seat × NumberSpecified)) :=
  ⟨{ source := constitutionFamily.source .amended2018 93 "5" "委员若干人。", methods := [.literal]
     conclusion := "本款明列职务和数量读法。"
     scopeNote := "不推定实际任职或具体人数。" },[(.member,.several)]⟩

@[legal_model] def militarySeatMemberMapping : CnLaw.LegalModel.EnumerationMapping militarySeatMember :=
  { entries := [("委员若干人",[(.member,.several)])] }

@[norm_projection] def militarySeatMemberProjection : CnLaw.LegalModel.EnumerationProjection militarySeatMember :=
  { relation := .composition, actor := "中央军事委员会组成人员"
    prerequisites := [], 
    decode := militarySeatMemberMapping.decode }

@[legal_model] def militaryChairResponsibility : CnLaw.LegalModel (List (OrgId × Personnel.Office)) :=
  ⟨militaryChairResponsibilityModelBinding.reading,[(centralMilitaryCommissionOrgId,responsibleOffice)]⟩

@[legal_model] def militaryChairResponsibilityMapping : CnLaw.LegalModel.EnumerationMapping militaryChairResponsibility :=
  { entries := [("中央军事委员会实行主席负责制",[(centralMilitaryCommissionOrgId,.militaryChair)])] }

@[norm_projection] def militaryChairResponsibilityProjection : CnLaw.LegalModel.EnumerationProjection militaryChairResponsibility :=
  { relation := .other, actor := "中央军事委员会"
    prerequisites := [], 
    decode := fun text => militaryChairResponsibilityMapping.decode ("中央军事委员会" ++ text) }

@[legal_model, legal_non_action] inductive MilitaryTermRule where
  | equalCongressTerm deriving DecidableEq

@[legal_model] def militaryTermEquality : CnLaw.LegalModel (List (OrgId × MilitaryTermRule)) :=
  ⟨militaryTermModelBinding.reading,[(npcOrgId,.equalCongressTerm)]⟩

@[legal_model] def militaryTermEqualityMapping : CnLaw.LegalModel.EnumerationMapping militaryTermEquality :=
  { entries := [("中央军事委员会每届任期同全国人民代表大会每届任期相同",[(npcOrgId,.equalCongressTerm)])] }

@[norm_projection] def militaryTermEqualityProjection : CnLaw.LegalModel.EnumerationProjection militaryTermEquality :=
  { relation := .other, actor := "中央军事委员会"
    prerequisites := [], 
    decode := fun text => militaryTermEqualityMapping.decode ("中央军事委员会" ++ text) }

end CnLaw.Semantics.Constitution.CentralMilitaryCommission
