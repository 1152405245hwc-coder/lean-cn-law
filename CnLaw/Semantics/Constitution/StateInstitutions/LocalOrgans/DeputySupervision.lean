import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.DeputiesAndPowers

/-!
# 地方人大代表的监督与罢免（第102条）

原选举单位与选民两种监督主体由代表所属地区类别分别确定，
罢免须依法定程序且由选出该代表的主体行使。监督并不自动等于罢免。
-/
namespace CnLaw.Semantics.Constitution.LocalOrgans.DeputySupervision

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.LocalOrgans.DeputiesAndPowers

@[legal_model, legal_non_action] inductive Supervisor where
  | originalElectingUnit | electors deriving DecidableEq, Repr

@[legal_model] def supervisionBy (district : District) : Supervisor :=
  if directDistricts.contains district then .electors else .originalElectingUnit

@[legal_model] def indirectSupervision : LegalModel (List District) :=
  ⟨{ source := constitutionFamily.source .amended2018 102 "1"
      "省、直辖市、设区的市的人民代表大会代表受原选举单位的监督；"
     methods := [.literal,.systematic]
     conclusion := "间接选举层级的代表受原选举单位监督。"
     scopeNote := "监督主体及具体选举关系另核，不将监督等同罢免。" },indirectDistricts⟩

@[legal_model] def indirectSupervisionMapping : LegalModel.EnumerationMapping indirectSupervision :=
  { entries := [("省、直辖市、设区的市的人民代表大会代表",[.province,.municipality,.dividedCity])] }

@[norm_projection] def indirectSupervisionProjection : LegalModel.EnumerationProjection indirectSupervision :=
  { relation := .duty
    focus := .subject "受原选举单位的监督", prerequisites := []
    decode := indirectSupervisionMapping.decode, auditModelOmissions := true }

@[legal_model] def indirectSupervisor : LegalModel (List Supervisor) :=
  ⟨indirectSupervision.reading,[supervisionBy .province]⟩

@[legal_model] def indirectSupervisorMapping : LegalModel.EnumerationMapping indirectSupervisor :=
  { entries := [("受原选举单位的监督",[.originalElectingUnit])] }

@[norm_projection] def indirectSupervisorProjection : LegalModel.EnumerationProjection indirectSupervisor :=
  { relation := .duty
    actor := "省、直辖市、设区的市的人民代表大会代表", prerequisites := []
    decode := indirectSupervisorMapping.decode }

@[legal_model] def directSupervision : LegalModel (List District) :=
  ⟨{ indirectSupervision.reading with
     source := constitutionFamily.source .amended2018 102 "1"
       "县、不设区的市、市辖区、乡、民族乡、镇的人民代表大会代表受选民的监督。"
     conclusion := "直接选举层级的代表受选民监督。" },directDistricts⟩

@[legal_model] def directSupervisionMapping : LegalModel.EnumerationMapping directSupervision :=
  { entries := [("县、不设区的市、市辖区、乡、民族乡、镇的人民代表大会代表",
    [.county,.undividedCity,.municipalDistrict,.township,.ethnicTownship,.town])] }

@[norm_projection] def directSupervisionProjection : LegalModel.EnumerationProjection directSupervision :=
  { relation := .duty
    focus := .subject "受选民的监督", prerequisites := []
    decode := directSupervisionMapping.decode, auditModelOmissions := true }

@[legal_model] def directSupervisor : LegalModel (List Supervisor) :=
  ⟨directSupervision.reading,[supervisionBy .county]⟩

@[legal_model] def directSupervisorMapping : LegalModel.EnumerationMapping directSupervisor :=
  { entries := [("受选民的监督",[.electors])] }

@[norm_projection] def directSupervisorProjection : LegalModel.EnumerationProjection directSupervisor :=
  { relation := .duty
    actor := "县、不设区的市、市辖区、乡、民族乡、镇的人民代表大会代表", prerequisites := []
    decode := directSupervisorMapping.decode }

@[legal_model] def supervisionByBinding : LegalModel (District → Supervisor) :=
  ⟨{ indirectSupervision.reading with supporting := [
    ⟨directSupervision.reading.source,.relatedProvision,"直接选举层级。 "⟩] },supervisionBy⟩

/-! ## 第二款：依法罢免由其选出的代表 -/

@[legal_model] def removalActors : LegalModel (List Supervisor) :=
  ⟨{ source := constitutionFamily.source .amended2018 102 "2"
      "地方各级人民代表大会代表的选举单位和选民有权依照法律规定的程序罢免由他们选出的代表。"
     methods := [.literal,.systematic]
     conclusion := "选举单位和选民有权依法罢免由其选出的代表。"
     scopeNote := "实际选举关系及合法罢免程序均须查证。" },[.originalElectingUnit,.electors]⟩

@[legal_model] def removalActorsMapping : LegalModel.EnumerationMapping removalActors :=
  { entries := [("地方各级人民代表大会代表的选举单位和选民",[.originalElectingUnit,.electors])] }

@[norm_projection] def removalActorsProjection : LegalModel.EnumerationProjection removalActors :=
  { relation := .authority
    focus := .subject "依照法律规定的程序罢免由他们选出的代表", prerequisites := []
    decode := removalActorsMapping.decode, auditModelOmissions := true }

/-- 罢免的行权条件为合法程序与该主体确实选出该代表；两个条件不能任意删减。 -/
@[legal_model, legal_non_action] inductive RemovalCondition where
  | statutoryProcedure | ownElectedDeputy deriving DecidableEq, Repr

@[legal_model] def removalConditions : LegalModel (List RemovalCondition) :=
  ⟨removalActors.reading,[.statutoryProcedure,.ownElectedDeputy]⟩

@[legal_model] def removalConditionsMapping : LegalModel.EnumerationMapping removalConditions :=
  { entries := [("有权依照法律规定的程序",[.statutoryProcedure]),
    ("罢免由他们选出的代表",[.ownElectedDeputy])] }

@[norm_projection] def removalConditionsProjection : LegalModel.EnumerationProjection removalConditions :=
  { relation := .authority
    actor := "地方各级人民代表大会代表的选举单位和选民", prerequisites := []
    decode := fun text => do
      let target ← text.dropPrefix? "依照法律规定的程序"
      let procedure ← removalConditionsMapping.decode "有权依照法律规定的程序"
      let own ← removalConditionsMapping.decode target.toString
      return procedure ++ own
    auditModelOmissions := true }

@[legal_model] def removalAuthority (district : District) (actor : Supervisor)
    (electedThisDeputy lawfulProcedure : FactStatus) : FactStatus :=
  if supervisionBy district == actor then FactStatus.and electedThisDeputy lawfulProcedure else .undetermined

@[legal_model] def removalAuthorityBinding : LegalModel (District → Supervisor → FactStatus → FactStatus → FactStatus) :=
  ⟨removalActors.reading,removalAuthority⟩

example :
    removalAuthority .county .originalElectingUnit .established .established = .undetermined ∧
    removalAuthority .county .electors .established .undetermined = .undetermined := by decide

/-! ## 动作语义的显式共享映射

监督的行为方为原选举单位或选民，代表是被监督方；上面的监督对象模型
不代替动作语义。罢免是另一行为，须核其独立程序。
-/
open CnLaw.Semantics.Shared.ActionVocabulary (Action)

@[legal_model] def indirectSupervisionAction : LegalModel (List Action) :=
  ⟨indirectSupervisor.reading,[.supervise]⟩
@[legal_model] def indirectSupervisionActionMapping : LegalModel.EnumerationMapping indirectSupervisionAction :=
  { entries := [("受原选举单位的监督",[.supervise])] }
@[norm_projection] def indirectSupervisionActionProjection : LegalModel.EnumerationProjection indirectSupervisionAction :=
  { relation := .duty, actor := "省、直辖市、设区的市的人民代表大会代表"
    prerequisites := [],decode := indirectSupervisionActionMapping.decode }

@[legal_model] def directSupervisionAction : LegalModel (List Action) :=
  ⟨directSupervisor.reading,[.supervise]⟩
@[legal_model] def directSupervisionActionMapping : LegalModel.EnumerationMapping directSupervisionAction :=
  { entries := [("受选民的监督",[.supervise])] }
@[norm_projection] def directSupervisionActionProjection : LegalModel.EnumerationProjection directSupervisionAction :=
  { relation := .duty, actor := "县、不设区的市、市辖区、乡、民族乡、镇的人民代表大会代表"
    prerequisites := [],decode := directSupervisionActionMapping.decode }

@[legal_model] def removalAction : LegalModel (List Action) :=
  ⟨removalConditions.reading,[.remove]⟩
@[legal_model] def removalActionMapping : LegalModel.EnumerationMapping removalAction :=
  { entries := [("罢免由他们选出的代表",[.remove])] }
@[norm_projection] def removalActionProjection : LegalModel.EnumerationProjection removalAction :=
  { relation := .authority,
    actor := "地方各级人民代表大会代表的选举单位和选民", prerequisites := []
    decode := fun text => do
      let rest ← text.dropPrefix? "依照法律规定的程序"
      removalActionMapping.decode rest.toString }

end CnLaw.Semantics.Constitution.LocalOrgans.DeputySupervision
