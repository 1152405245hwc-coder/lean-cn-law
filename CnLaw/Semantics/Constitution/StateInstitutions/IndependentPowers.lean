import CnLaw.Semantics.Constitution.StateInstitutions.SupervisionJudiciaryOrganization

/-!
# 监察、审判、检察权依法独立行使（第127条第一款、第131及136条）

2018年增设监察机关规则，法院和检察院旧第126、131条分别移到第131、136条。
三类受保护权力均以依法行使为前提。不受干涉不是脱离法律约束；
缺少法定权限证据时不由本条判断外部介入合法或违法。
-/
namespace CnLaw.Semantics.Constitution.IndependentPowers

open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-- 社会团体在本条作为外部组织类别，具体法律定义和登记条件须另核。 -/
@[legal_model] def socialGroupType : OrgType := ⟨"prc.constitution.social_group"⟩

@[legal_model] def socialGroupClass : LegalModel OrgType :=
  ⟨{ source := constitutionFamily.source .amended2018 127 "1"
       "监察委员会依照法律规定独立行使监察权，不受行政机关、社会团体和个人的干涉。"
     methods := [.literal,.systematic]
     conclusion := "社会团体是本条所列不得干涉依法行权的外部组织类别。"
     scopeNote := "不据此确定具体团体的民事法人资格或登记状态。" },socialGroupType⟩

@[legal_model, legal_organization] def socialGroupNames : IdentityNames socialGroupClass :=
  ⟨["社会团体"],by decide,by decide,by decide,false,[]⟩

/-- 自然人与机关或团体分开。行政机关复用已建立的宪法机关类别。 -/
@[legal_model, legal_non_action] inductive Interferer where
  | organization (kind : OrgType) | individual
  deriving DecidableEq, Repr

@[legal_model] def protectedParties : List Interferer :=
  [.organization stateAdministrativeType,.organization socialGroupType,.individual]

@[legal_model] def supervisionInterference : LegalModel (List Interferer) :=
  ⟨socialGroupClass.reading,protectedParties⟩

@[legal_model] def supervisionInterferenceMapping : LegalModel.EnumerationMapping supervisionInterference :=
  { entries := [("行政机关",[.organization stateAdministrativeType]),("社会团体",[.organization socialGroupType]),
    ("个人",[.individual])] }

@[legal_model] def interfererRef : Interferer → Option OrgRef
  | .organization kind => some (.organizationType kind)
  | .individual => none

@[legal_model, legal_organization_use] def supervisionInterferenceRefs :
    OrganizationReferences supervisionInterferenceMapping := ⟨interfererRef⟩

@[norm_projection] def supervisionInterferenceProjection : LegalModel.EnumerationProjection supervisionInterference :=
  { relation := .authority, actor := "监察委员会"
    prerequisites := ["依照法律规定"]
    decode := fun text => do
      let tail ← text.dropPrefix? "依照法律规定独立行使监察权，不受"
      let parties ← tail.toString.dropSuffix? "的干涉"
      LegalModel.decodeCoveredClauses "、" supervisionInterferenceMapping.decode (parties.toString.replace "和" "、")
    variants := [(fun t => t.replace "社会团体和" "",some false)], auditModelOmissions := true }

@[legal_versioned_model] def courtInterferenceVersions :=
  LegalModel.Versioned.fromEditions constitutionFamily (fun (_ : _root_.Unit) => protectedParties) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004] 126 "1"
      "人民法院依照法律规定独立行使审判权，不受行政机关、社会团体和个人的干涉。"
      (fun source => { source := source, methods := [.literal,.historical]
                       conclusion := "依法独立行使审判权，行政机关、社会团体和个人不得干涉。"
                       scopeNote := "依法行使为前提；既有程序监督不自动等于干涉。" }) ()
  ]

/-- 2018年同文位于新条号。两组共享实际模型；现有全仓沿革注册尚不含
宪法该变迁，故不假定跨地址的 versioned 组已通过注册门禁。 -/
@[legal_model] def courtInterference : LegalModel (List Interferer) :=
  ⟨{ source := constitutionFamily.source .amended2018 131 "1" "人民法院依照法律规定独立行使审判权，不受行政机关、社会团体和个人的干涉。"
     methods := [.literal,.historical]
     conclusion := "依法独立行使审判权，行政机关、社会团体和个人不得干涉。"
     scopeNote := "与旧条正文同文；跨条号完整登记仍待核验，不从沿革推断个案职权。"
     supporting := [⟨constitutionFamily.source .amended2004 126 "1" "人民法院依照法律规定独立行使审判权，不受行政机关、社会团体和个人的干涉。",
       .historicalText,"修正前固定正文。 "⟩] },protectedParties⟩

@[legal_model] def courtInterferenceMapping : LegalModel.EnumerationMapping courtInterference :=
  CnLaw.LegalModel.EnumerationMapping.rebind supervisionInterferenceMapping rfl

@[legal_model, legal_organization_use, legal_versioned_mapping courtInterferenceVersions] def courtInterferenceRefs :
    OrganizationReferences courtInterferenceMapping := ⟨interfererRef⟩

@[norm_projection] def courtHistoricalTexts : LegalModel.HistoricalQuotationProjection :=
  LegalModel.HistoricalQuotationProjection.ofModels courtInterferenceVersions.rules

@[legal_versioned_model] def prosecutionInterferenceVersions :=
  LegalModel.Versioned.fromEditions constitutionFamily (fun (_ : _root_.Unit) => protectedParties) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004] 131 "1"
      "人民检察院依照法律规定独立行使检察权，不受行政机关、社会团体和个人的干涉。"
      (fun source => { source := source, methods := [.literal,.historical]
                       conclusion := "依法独立行使检察权，行政机关、社会团体和个人不得干涉。"
                       scopeNote := "依法行使为前提；既有程序监督不自动等于干涉。" }) ()
  ]

/-- 2018年同文位于新条号。两组共享实际模型；现有全仓沿革注册尚不含
宪法该变迁，故不假定跨地址的 versioned 组已通过注册门禁。 -/
@[legal_model] def prosecutionInterference : LegalModel (List Interferer) :=
  ⟨{ source := constitutionFamily.source .amended2018 136 "1" "人民检察院依照法律规定独立行使检察权，不受行政机关、社会团体和个人的干涉。"
     methods := [.literal,.historical]
     conclusion := "依法独立行使检察权，行政机关、社会团体和个人不得干涉。"
     scopeNote := "与旧条正文同文；跨条号完整登记仍待核验，不从沿革推断个案职权。"
     supporting := [⟨constitutionFamily.source .amended2004 131 "1" "人民检察院依照法律规定独立行使检察权，不受行政机关、社会团体和个人的干涉。",
       .historicalText,"修正前固定正文。 "⟩] },protectedParties⟩

@[legal_model] def prosecutionInterferenceMapping : LegalModel.EnumerationMapping prosecutionInterference :=
  CnLaw.LegalModel.EnumerationMapping.rebind supervisionInterferenceMapping rfl

@[legal_model, legal_organization_use, legal_versioned_mapping prosecutionInterferenceVersions] def prosecutionInterferenceRefs :
    OrganizationReferences prosecutionInterferenceMapping := ⟨interfererRef⟩

@[norm_projection] def prosecutionHistoricalTexts : LegalModel.HistoricalQuotationProjection :=
  LegalModel.HistoricalQuotationProjection.ofModels prosecutionInterferenceVersions.rules

@[norm_projection] def courtInterferenceProjection : LegalModel.EnumerationProjection courtInterference :=
  { relation := .authority, actor := "人民法院"
    prerequisites := ["依照法律规定"]
    decode := fun text => do
      let tail ← text.dropPrefix? "依照法律规定独立行使审判权，不受"
      let parties ← tail.toString.dropSuffix? "的干涉"
      LegalModel.decodeCoveredClauses "、" courtInterferenceMapping.decode (parties.toString.replace "和" "、")
    auditModelOmissions := true }

/-- 检察条抽取将禁止干涉独立为另一记录，不把该禁止误当作权力授予。 -/
@[norm_projection] def prosecutionInterferenceProjection : LegalModel.EnumerationProjection prosecutionInterference :=
  { relation := .prohibition, paragraphRelations := [.authority,.prohibition]
    recordSeparators := ["，"]
    focus := .subject "不得干涉人民检察院依照法律规定独立行使检察权"
    prerequisites := ["人民检察院依照法律规定独立行使检察权"]
    decode := fun text => LegalModel.decodeCoveredClauses "、" prosecutionInterferenceMapping.decode (text.replace "和" "、")
    auditModelOmissions := true }

/-- 仅已确认依法行使相应权力且属于法定外部主体时，评价实际干涉事实；
不能从依法行使尚未证实推出干涉合法。 -/
@[legal_model] def interferenceViolation (party : Interferer) (lawfulExercise interference : FactStatus) : FactStatus :=
  if protectedParties.contains party && lawfulExercise == .established then interference else .undetermined

@[legal_model] def supervisionInterferenceViolation : LegalModel (Interferer → FactStatus → FactStatus → FactStatus) :=
  ⟨supervisionInterference.reading,interferenceViolation⟩
@[legal_model] def courtInterferenceViolation : LegalModel (Interferer → FactStatus → FactStatus → FactStatus) :=
  ⟨courtInterference.reading,interferenceViolation⟩
@[legal_model] def prosecutionInterferenceViolation : LegalModel (Interferer → FactStatus → FactStatus → FactStatus) :=
  ⟨prosecutionInterference.reading,interferenceViolation⟩

/-! ## 依法独立行使的权力及禁止干涉的独立语义
权力明确依照法律行使；不受干涉是对外部干涉的限制，不是脱离法律的授权。 -/

@[legal_model, legal_non_action] inductive IndependentAspect where
  | lawfulIndependentExercise (organ : OrgType) (work : SupervisionJudiciaryOrganization.Work)
  | protectionFromInterference
  deriving DecidableEq

@[legal_model] def supervisionIndependentAspects : LegalModel (List IndependentAspect) :=
  ⟨supervisionInterference.reading,[.lawfulIndependentExercise supervisionType .supervisoryWork,.protectionFromInterference]⟩

@[legal_model] def supervisionIndependentAspectsMapping : LegalModel.EnumerationMapping supervisionIndependentAspects :=
  { entries := [("监察委员会依照法律规定独立行使监察权",[.lawfulIndependentExercise supervisionType .supervisoryWork]),
    ("不受行政机关、社会团体和个人的干涉",[.protectionFromInterference])] }

@[norm_projection] def supervisionIndependentAspectsProjection : LegalModel.EnumerationProjection supervisionIndependentAspects :=
  { relation := .authority, actor := "监察委员会"
    prerequisites := ["依照法律规定"], decode := fun text =>
      LegalModel.decodeCoveredClauses "，" supervisionIndependentAspectsMapping.decode ("监察委员会" ++ text),
    auditModelOmissions := true }

@[legal_model] def courtIndependentAspects : LegalModel (List IndependentAspect) :=
  ⟨courtInterference.reading,[.lawfulIndependentExercise peopleCourtType .trialWork,.protectionFromInterference]⟩

@[legal_model] def courtIndependentAspectsMapping : LegalModel.EnumerationMapping courtIndependentAspects :=
  { entries := [("人民法院依照法律规定独立行使审判权",[.lawfulIndependentExercise peopleCourtType .trialWork]),
    ("不受行政机关、社会团体和个人的干涉",[.protectionFromInterference])] }

@[norm_projection] def courtIndependentAspectsProjection : LegalModel.EnumerationProjection courtIndependentAspects :=
  { relation := .authority, actor := "人民法院"
    prerequisites := ["依照法律规定"], decode := fun text =>
      LegalModel.decodeCoveredClauses "，" courtIndependentAspectsMapping.decode ("人民法院" ++ text),
    auditModelOmissions := true }

@[legal_model] def prosecutionExercise : LegalModel (List IndependentAspect) :=
  ⟨{ prosecutionInterference.reading with
      source := constitutionFamily.source .amended2018 136 "1" "人民检察院依照法律规定独立行使检察权",
      supporting := [] },[.lawfulIndependentExercise peopleProcuratorateType .procuratorialWork]⟩

@[legal_model] def prosecutionExerciseMapping : LegalModel.EnumerationMapping prosecutionExercise :=
  { entries := [("人民检察院依照法律规定独立行使检察权",[.lawfulIndependentExercise peopleProcuratorateType .procuratorialWork])] }

@[norm_projection] def prosecutionExerciseProjection : LegalModel.EnumerationProjection prosecutionExercise :=
  { relation := .authority, actor := "人民检察院"
    prerequisites := ["依照法律规定"], decode := fun text =>
      prosecutionExerciseMapping.decode ("人民检察院" ++ text) }

@[legal_model] def prosecutionProtection : LegalModel (List IndependentAspect) :=
  ⟨{ prosecutionInterference.reading with
      source := constitutionFamily.source .amended2018 136 "1" "不受行政机关、社会团体和个人的干涉。",
      supporting := [⟨prosecutionExercise.reading.source,.relatedProvision,"独立依法行使检察权为受保护事项。 "⟩] },
    [.protectionFromInterference]⟩

@[legal_model] def prosecutionProtectionMapping : LegalModel.EnumerationMapping prosecutionProtection :=
  { entries := [("不受行政机关、社会团体和个人的干涉",[.protectionFromInterference])] }

@[norm_projection] def prosecutionProtectionProjection : LegalModel.EnumerationProjection prosecutionProtection :=
  { relation := .prohibition, actor := "行政机关、社会团体和个人"
    prerequisites := ["人民检察院依照法律规定独立行使检察权"], decode := fun text => do
      guard (text == "不得干涉人民检察院依照法律规定独立行使检察权")
      prosecutionProtectionMapping.decode "不受行政机关、社会团体和个人的干涉" }

example : interferenceViolation .individual .established .established = .established ∧
    interferenceViolation .individual .undetermined .established = .undetermined := by decide

end CnLaw.Semantics.Constitution.IndependentPowers
