import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 审判公开及诉讼参与人的保障（第130条）

公开审理的一般义务与法律规定的特别情况例外分别表达，法律例外不自动
等于禁止公开。被告人获得辩护的权利是独立规定，不由审理是否公开决定。
-/
namespace CnLaw.Semantics.Constitution.JudicialProcedures

open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Shared.ActionVocabulary

/-- 一律公开之规则的适用事项、法定例外和法律效果不同。 -/
@[legal_model, legal_non_action] inductive HearingAspect where
  | adjudicatingCase | statutorySpecialException | publicByDefault deriving DecidableEq, Repr

@[legal_model] def hearingAspects : LegalModel (List HearingAspect) :=
  ⟨{ source := constitutionFamily.source .amended2018 130 "1"
      "人民法院审理案件，除法律规定的特别情况外，一律公开进行。"
     methods := [.literal,.systematic]
     conclusion := "人民法院审理案件原则上一律公开，法律规定的特别情况方为例外。"
     scopeNote := "例外是否适用须另核，不将公开义务的排除当作禁止公开。" },
    [.adjudicatingCase,.statutorySpecialException,.publicByDefault]⟩

@[legal_model] def hearingAspectsMapping : LegalModel.EnumerationMapping hearingAspects :=
  { entries := [("审理案件",[.adjudicatingCase]),("除法律规定的特别情况外",[.statutorySpecialException]),
    ("一律公开进行",[.publicByDefault])] }

/-- 原文先写例外，实际结构表达后置例外；两部分都须完整解码。
关系类型和 exc 字段由通用核验核对，不因语序不同而误判。 -/
@[norm_projection] def hearingAspectsProjection : LegalModel.EnumerationProjection hearingAspects :=
  { relation := .procedure, actor := "人民法院"
    prerequisites := [], exceptions := ["法律规定的特别情况"]
    decode := fun text => do
      let rest ← text.dropPrefix? "审理案件"
      let [publicText,exceptText] := rest.toString.splitOn "，但" | none
      let special ← exceptText.dropSuffix? "除外"
      let a ← hearingAspectsMapping.decode "审理案件"
      let b ← hearingAspectsMapping.decode ("除" ++ special.toString ++ "外")
      let c ← hearingAspectsMapping.decode publicText
      return a ++ b ++ c
    auditModelOmissions := true }

@[legal_model] def hearingActor : LegalModel (List OrgType) :=
  ⟨hearingAspects.reading,[peopleCourtType]⟩

@[legal_model] def hearingActorMapping : LegalModel.EnumerationMapping hearingActor :=
  { entries := [("人民法院",[peopleCourtType])] }

@[legal_model, legal_organization_use] def hearingActorRefs :
    OrganizationReferences hearingActorMapping := ⟨fun org => some (.organizationType org)⟩

@[norm_projection] def hearingActorProjection : LegalModel.EnumerationProjection hearingActor :=
  { relation := .procedure
    focus := .subject "审理案件一律公开进行，但法律规定的特别情况除外"
    prerequisites := [], exceptions := ["法律规定的特别情况"], decode := hearingActorMapping.decode }

/-- 仅确认公开义务是否适用。法律特别情况存在时 negated 是本条公开义务
不适用，不构成关于保密或禁止公开的结论。 -/
@[legal_model] def publicHearingRequired (court : OrgType) (hearingCase statutoryException : FactStatus) : FactStatus :=
  if court != peopleCourtType || hearingCase != .established then .undetermined
  else FactStatus.not statutoryException

@[legal_model] def publicHearingBinding : LegalModel (OrgType → FactStatus → FactStatus → FactStatus) :=
  ⟨hearingAspects.reading,publicHearingRequired⟩

/-! ## 被告人获得辩护的独立诉讼权利 -/

@[legal_model, legal_non_action] inductive DefenseBeneficiary where
  | defendant deriving DecidableEq, Repr

@[legal_model] def defenseBeneficiary : LegalModel (List DefenseBeneficiary) :=
  ⟨{ source := constitutionFamily.source .amended2018 130 "1" "被告人有权获得辩护。"
     methods := [.literal,.systematic]
     conclusion := "被告人享有获得辩护的权利。"
     scopeNote := "不从该权利推定具体律师费用、指定辩护的全部条件或案件结果。" },[.defendant]⟩

@[legal_model] def defenseBeneficiaryMapping : LegalModel.EnumerationMapping defenseBeneficiary :=
  { entries := [("被告人",[.defendant])] }

@[norm_projection] def defenseBeneficiaryProjection : LegalModel.EnumerationProjection defenseBeneficiary :=
  { relation := .right,
    focus := .subject "有权获得辩护", prerequisites := [], decode := defenseBeneficiaryMapping.decode }

@[legal_model] def defenseRight : LegalModel (List Action) :=
  ⟨defenseBeneficiary.reading,[.receiveDefense]⟩

@[legal_model] def defenseRightMapping : LegalModel.EnumerationMapping defenseRight :=
  { entries := [("有权获得辩护",[.receiveDefense])] }

@[norm_projection] def defenseRightProjection : LegalModel.EnumerationProjection defenseRight :=
  { relation := .right, actor := "被告人",
    prerequisites := [], decode := defenseRightMapping.decode }

example :
    publicHearingRequired peopleCourtType .established .negated = .established ∧
    publicHearingRequired peopleCourtType .established .established = .negated ∧
    publicHearingRequired peopleCourtType .established .undetermined = .undetermined := by decide

/-! ## 第139条：诉讼语言、翻译以及文书语言

本民族语言诉讼权与机关翻译义务不同。当地通用语言的审理及文书要求
限定于少数民族聚居或多民族共同居住地区，不将这两种条件误作合取。
-/

@[legal_model, legal_non_action] inductive LanguageRightsHolder where
  | citizenOfAnyEthnicity deriving DecidableEq, Repr

@[legal_model] def languageRightsHolders : LegalModel (List LanguageRightsHolder) :=
  ⟨{ source := constitutionFamily.source .amended2018 139 "1"
      "各民族公民都有用本民族语言文字进行诉讼的权利。"
     methods := [.literal]
     conclusion := "各民族公民享有使用本民族语言文字进行诉讼的权利。"
     scopeNote := "具体公民身份和所使用语言须核实。" },[.citizenOfAnyEthnicity]⟩

@[legal_model] def languageRightsHoldersMapping : LegalModel.EnumerationMapping languageRightsHolders :=
  { entries := [("各民族公民",[.citizenOfAnyEthnicity])] }

@[norm_projection] def languageRightsHoldersProjection : LegalModel.EnumerationProjection languageRightsHolders :=
  { relation := .right
    focus := .subject "用本民族语言文字进行诉讼", prerequisites := []
    decode := languageRightsHoldersMapping.decode }

@[legal_model] def languageRight : LegalModel (List Action) :=
  ⟨languageRightsHolders.reading,[.useLanguageInProceedings]⟩

@[legal_model] def languageRightMapping : LegalModel.EnumerationMapping languageRight :=
  { entries := [("都有用本民族语言文字进行诉讼的权利",[.useLanguageInProceedings])] }

@[norm_projection] def languageRightProjection : LegalModel.EnumerationProjection languageRight :=
  { relation := .right, actor := "各民族公民", prerequisites := []
    decode := fun text => languageRightMapping.decode ("都有" ++ text ++ "的权利") }

@[legal_model] def languageRightApplies (citizen ownEthnicLanguage : FactStatus) : FactStatus :=
  FactStatus.and citizen ownEthnicLanguage

@[legal_model] def languageRightAppliesBinding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨languageRight.reading,languageRightApplies⟩

/-- 翻译服务的机关与诉讼参与人的语言障碍分别确认。 -/
@[legal_model] def translationActors : LegalModel (List OrgType) :=
  ⟨{ source := constitutionFamily.source .amended2018 139 "1"
      "人民法院和人民检察院对于不通晓当地通用的语言文字的诉讼参与人，应当为他们翻译。"
     methods := [.literal,.systematic]
     conclusion := "法院与检察院应为不通晓当地通用语言文字的诉讼参与人翻译。"
     scopeNote := "不通晓语言及参与人身份为个案事实，翻译不等同于聘请辩护人。" },
    [peopleCourtType,peopleProcuratorateType]⟩

@[legal_model] def translationActorsMapping : LegalModel.EnumerationMapping translationActors :=
  { entries := [("人民法院和人民检察院",[peopleCourtType,peopleProcuratorateType])] }

@[legal_model, legal_organization_use] def translationActorRefs :
    OrganizationReferences translationActorsMapping := ⟨fun org => some (.organizationType org)⟩

@[norm_projection] def translationActorsProjection : LegalModel.EnumerationProjection translationActors :=
  { relation := .duty
    focus := .subject "为不通晓当地通用的语言文字的诉讼参与人翻译"
    prerequisites := ["诉讼参与人不通晓当地通用的语言文字"],
    decode := translationActorsMapping.decode, auditModelOmissions := true }

@[legal_model, legal_non_action] inductive TranslationAspect where
  | participantCannotUnderstandLocalLanguage | translationDuty deriving DecidableEq, Repr

@[legal_model] def translationAspects : LegalModel (List TranslationAspect) :=
  ⟨translationActors.reading,[.participantCannotUnderstandLocalLanguage,.translationDuty]⟩

@[legal_model] def translationAspectsMapping : LegalModel.EnumerationMapping translationAspects :=
  { entries := [("对于不通晓当地通用的语言文字的诉讼参与人",[.participantCannotUnderstandLocalLanguage]),
    ("应当为他们翻译",[.translationDuty])] }

@[norm_projection] def translationAspectsProjection : LegalModel.EnumerationProjection translationAspects :=
  { relation := .duty, actor := "人民法院和人民检察院"
    prerequisites := ["诉讼参与人不通晓当地通用的语言文字"]
    decode := fun text => do
      let body ← text.dropPrefix? "为"
      let who ← body.toString.dropSuffix? "翻译"
      let a ← translationAspectsMapping.decode ("对于" ++ who.toString)
      let b ← translationAspectsMapping.decode "应当为他们翻译"
      return a ++ b
    auditModelOmissions := true }

@[legal_model] def translationRequired (actor : OrgType) (participant cannotUnderstandLocal : FactStatus) : FactStatus :=
  if translationActors.expected.contains actor then FactStatus.and participant cannotUnderstandLocal
  else .undetermined

@[legal_model] def translationRequiredBinding : LegalModel (OrgType → FactStatus → FactStatus → FactStatus) :=
  ⟨translationAspects.reading,translationRequired⟩

@[legal_model, legal_non_action] inductive ResidenceCondition where
  | minorityConcentrated | multipleEthnicGroups deriving DecidableEq, Repr

@[legal_model] def hearingLanguages : LegalModel (List (ResidenceCondition × Action)) :=
  ⟨{ source := constitutionFamily.source .amended2018 139 "2"
      "在少数民族聚居或者多民族共同居住的地区，应当用当地通用的语言进行审理"
     methods := [.literal]
     conclusion := "少数民族聚居或多民族共同居住地区，应当用当地通用语言审理。"
     scopeNote := "两个地域情形为析取；语言通用性另核。" },
    [(.minorityConcentrated,.hear),(.multipleEthnicGroups,.hear)]⟩

@[legal_model] def hearingLanguagesMapping : LegalModel.EnumerationMapping hearingLanguages :=
  { entries := [("在少数民族聚居或者多民族共同居住的地区，应当用当地通用的语言进行审理",
    [(.minorityConcentrated,.hear),(.multipleEthnicGroups,.hear)])] }

@[norm_projection] def hearingLanguagesProjection : LegalModel.EnumerationProjection hearingLanguages :=
  { relation := .duty, actor := "审理案件的机关"
    prerequisites := ["在少数民族聚居或者多民族共同居住的地区"]
    decode := fun text => hearingLanguagesMapping.decode
      ("在少数民族聚居或者多民族共同居住的地区，应当" ++ text),
    auditModelOmissions := true }

@[legal_model] def hearingLanguageRequired (minorityConcentrated multipleEthnicGroups locallyCommon : FactStatus) : FactStatus :=
  if FactStatus.or minorityConcentrated multipleEthnicGroups == .established then locallyCommon else .undetermined

@[legal_model] def hearingLanguageRequiredBinding : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨hearingLanguages.reading,hearingLanguageRequired⟩

/-- 文书类别的明列及开放范围；“其他文书”不自行证实任意文书符合本条。 -/
@[legal_model, legal_non_action] inductive JudicialDocument where
  | indictment | judgment | publicNotice | otherDocument deriving DecidableEq, Repr

@[legal_model] def documentLangKinds : LegalModel (List JudicialDocument) :=
  ⟨{ source := constitutionFamily.source .amended2018 139 "2"
      "起诉书、判决书、布告和其他文书应当根据实际需要使用当地通用的一种或者几种文字。"
     methods := [.literal,.systematic]
     conclusion := "起诉书、判决书、布告及其他相应文书根据实际需要使用当地通用的一种或几种文字。"
     scopeNote := "本款地域限定来自同款前句；其他文书须有适用依据；不把文字数量当作时间。"
     supporting := [⟨hearingLanguages.reading.source,.relatedProvision,"同款的地域条件。 "⟩] },
    [.indictment,.judgment,.publicNotice,.otherDocument]⟩

@[legal_model] def documentLangKindsMapping : LegalModel.EnumerationMapping documentLangKinds :=
  { entries := [("起诉书",[.indictment]),("判决书",[.judgment]),("布告",[.publicNotice]),
    ("其他文书",[.otherDocument])] }

/-- otherBasis 表示已查明具体文书属于本条开放列举的同类范围；
不是额外要求另有成文法授予文书身份。need 和 locallyCommon 分别表示
实际需要及所用文字的当地通用性，不能互相代替。 -/
@[legal_model] def documentLanguageRequirement (kind : JudicialDocument) (quantity : Nat)
    (minorityConcentrated multipleEthnicGroups need locallyCommon otherBasis : FactStatus) : FactStatus :=
  if FactStatus.or minorityConcentrated multipleEthnicGroups != .established then .undetermined
  else FactStatus.all [need,locallyCommon,.ofBool (quantity > 0),
    if kind == .otherDocument then otherBasis else .established]

@[legal_model] def documentLanguageRequirementBinding :
    LegalModel (JudicialDocument → Nat → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨documentLangKinds.reading,documentLanguageRequirement⟩

/-- 当前固定 Norm 在数量字段记录「一种或者几种文字」。按实际字段核验，
不将历史注释当作当前抽取证据；先前没有该投影的状态继续保留为历史。 -/
@[legal_model] def documentLanguageScope : LegalModel (List (JudicialDocument × Bool)) :=
  ⟨documentLangKinds.reading, documentLangKinds.expected.map fun kind =>
    (kind, documentLanguageRequirement kind 1 .established .negated .established .established .established == .established)⟩

@[legal_model] def documentLanguageScopeMapping : LegalModel.EnumerationMapping documentLanguageScope :=
  { entries := [("起诉书、判决书、布告和其他文书应当根据实际需要使用当地通用的一种或者几种文字",
     [(.indictment,true),(.judgment,true),(.publicNotice,true),(.otherDocument,true)])]
    termsPresent := by simp }

/-- 对照同时保留地域析取、实际需要、当地通用性及正数量要求。
这只确认原文规则对应，不证明任意实际文书具备这些外部事实。 -/
@[norm_projection] def documentLanguageScopeProjection : LegalModel.EnumerationProjection documentLanguageScope :=
  { relation := .duty,actor := "制作有关文书的机关"
    prerequisites := ["在少数民族聚居或者多民族共同居住的地区","根据实际需要"]
    quantityConstraint := some "一种或者几种文字"
    decode := fun text => do
      let [kinds, requirement] := text.splitOn "根据实际需要" | none
      documentLanguageScopeMapping.decode (kinds ++ "应当根据实际需要" ++ requirement)
    auditModelOmissions := true }

example :
    hearingLanguageRequired .established .negated .established = .established ∧
    documentLanguageRequirement .otherDocument 1 .established .negated .established
      .established .undetermined = .undetermined := by decide

/-- 文书语种数量须为正；少数民族聚居与多民族共同居住为替代地域，
实际需要与当地通用性为共同前提。其他文书还须独立适用依据。 -/
example :
    documentLanguageRequirement .judgment 0 .established .negated .established .established .established = .negated ∧
    documentLanguageRequirement .judgment 1 .negated .established .undetermined .established .established = .undetermined ∧
    documentLanguageRequirement .judgment 1 .negated .established .established .established .established = .established ∧
    documentLanguageRequirement .otherDocument 2 .established .negated .established .established .undetermined = .undetermined := by decide

/-- 当地通用性缺证或被否定时不由实际需要代替；一种以上同样允许。 -/
example :
    documentLanguageRequirement .judgment 1 .established .negated .established .undetermined .established = .undetermined ∧
    documentLanguageRequirement .judgment 1 .established .negated .established .negated .established = .negated ∧
    documentLanguageRequirement .judgment 2 .established .negated .established .established .established = .established := by decide

/-! ## 动作与法律效果的独立语义映射 -/

/-- 审理是行为，公开义务及例外是法律效果和条件，三者不可混用。 -/
@[legal_model] def hearingAction : LegalModel (List Action) :=
  ⟨hearingAspects.reading,[.hear]⟩
@[legal_model] def hearingActionMapping : LegalModel.EnumerationMapping hearingAction :=
  { entries := [("审理案件",[.hear])] }
@[norm_projection] def hearingActionProjection : LegalModel.EnumerationProjection hearingAction :=
  { relation := .procedure,actor := "人民法院",
    prerequisites := [],exceptions := ["法律规定的特别情况"]
    decode := fun text => do
      let action ← text.dropSuffix? "一律公开进行，但法律规定的特别情况除外"
      hearingActionMapping.decode action.toString }

/-- 翻译动作独立于语言障碍条件和被服务人员的角色。 -/
@[legal_model] def translationAction : LegalModel (List Action) :=
  ⟨translationAspects.reading,[.translate]⟩
@[legal_model] def translationActionMapping : LegalModel.EnumerationMapping translationAction :=
  { entries := [("应当为他们翻译",[.translate])] }
@[norm_projection] def translationActionProjection : LegalModel.EnumerationProjection translationAction :=
  { relation := .duty,actor := "人民法院和人民检察院",
    prerequisites := ["诉讼参与人不通晓当地通用的语言文字"]
    decode := fun text => do
      let action ← text.dropPrefix? "为不通晓当地通用的语言文字的诉讼参与人"
      translationActionMapping.decode ("应当为他们" ++ action.toString) }

end CnLaw.Semantics.Constitution.JudicialProcedures
