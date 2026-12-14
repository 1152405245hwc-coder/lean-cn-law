import CnLaw.Semantics.Constitution.Editions
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Constitutional.Organization.Authority

/-!
# 形式化范围：中华人民共和国宪法第65条末款、第67条第6项（2004、2018年文本）
- 第65条末款：常委会成员兼职限制。
- 第67条第6项：监督工作的具体机关；2018年两处均增列监察机关，但类别与具体组织不同。
只核验各版明列范围，不认定外部任职事实或具体监督行为。

## 版本化名单与不同法律效果
第65条末款是常委会组成人员兼任机关职务的禁止；第67条第6项是常委会监督工作的明列对象。
两个名单均在2018年增加监察机关，但一个是职务类别，一个是具体监督机关；不能共用为同一法律后果。
枚举类型可以覆盖两版全集，按版筛选才是具体条文的范围。兼职前提包含成员及实际任职事实，未知不等于没有兼任。
回归用2004版与2018版监察类别差异、错误监督机关及缺失任职事实区分范围；名单等价比较允许换序但保留完整成员数。
-/
namespace CnLaw.Semantics.Constitution.CommitteeLists

open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.LawSource (SourceText)

/-! ## 共用类型 -/


/-- 第65条末款的机关职务类别；跨版全集包含后版新增监察机关，具体版别另行筛选。 -/
@[legal_model, legal_non_action] inductive OfficeClass where
  | administration | supervision | adjudication | prosecution
  deriving DecidableEq, Repr

/-- 第67条第6项逐版列举的监督机关，不将机关职务类别当作具体监督对象。 -/
@[legal_model, legal_non_action] inductive OversightTarget where
  | stateCouncil | militaryCommission | supervisionCommission | supremeCourt | supremeProcuratorate
  deriving DecidableEq, Repr

/-! ## 第65条末款：常委会成员兼职限制（各版共用模型） -/


def incompatibilityReadingFor (source : SourceText) (conclusion : String) :
    CnLaw.Interpretation.Reading SourceText :=
  { source := source, methods := [.literal,.historical]
    conclusion := conclusion
    scopeNote := "仅各版第65条明列的兼职限制，不把没有明列解释为其他法律允许兼职。"
    assumptions := ["OfficeClass 表示2004和2018所列机关类别的并集；构造子存在不代表某版已明列。"]
    externalFacts := ["同一人在同一期间的常委会成员身份、实际任职及机关类别。"] }

@[legal_versioned_model]
def incompatibilityModel :=
  CnLaw.LegalModel.Versioned.fromEditions constitutionFamily (fun (offices : List OfficeClass) => offices) [
    .at .amended2004 (.ordinary 65) "8" "全国人民代表大会常务委员会的组成人员不得担任国家行政机关、审判机关和检察机关的职务。"
      (fun source => incompatibilityReadingFor source "常委会组成人员不得担任行政、审判、检察机关职务。")
      [.administration,.adjudication,.prosecution],
    .at .amended2018 (.ordinary 65) "8" "全国人民代表大会常务委员会的组成人员不得担任国家行政机关、监察机关、审判机关和检察机关的职务。"
      (fun source => incompatibilityReadingFor source "常委会组成人员不得担任行政、监察、审判、检察机关职务。")
      [.administration,.supervision,.adjudication,.prosecution]
  ] (namedProjections := [(.amended2004,"historicIncompatibilityBinding"),(.amended2018,"incompatibilityBinding")])

@[edition_selection]
abbrev Edition := CnLaw.Edition.Selection
  incompatibilityModel.supported

def incompatibilityReading (edition : Edition) : CnLaw.Interpretation.Reading SourceText :=
  (CnLaw.LegalModel.ruleAtSupportedEdition
    CnLaw.Semantics.Constitution.constitutionFamily incompatibilityModel.rules edition).reading

/-- 按实际绑定版本给出兼职禁止的完整明列范围。 -/
@[legal_model] def incompatibleOffices (edition : Edition) : List OfficeClass :=
  CnLaw.LegalModel.expectedAtSupportedEdition
    CnLaw.Semantics.Constitution.constitutionFamily incompatibilityModel.rules edition

/-- 常委会成员身份和在相应机关任职须属于同一人在同一时间的事实；此处仅核验第65条明文规定的兼职限制。
检查常委会成员实际兼任某机关职务的前提，并按版本确认类别是否明列禁止。未知职务或事实不能自动形成违法判断。 -/
@[legal_model] def expressIncompatibility (edition : Edition) (office : Option OfficeClass)
    (member holdsOffice : FactStatus) : FactStatus :=
  let listed := match office with
    | none => FactStatus.undetermined
    | some k => FactStatus.ofBool ((incompatibleOffices edition).contains k)
  member.and (holdsOffice.and listed)


@[legal_model] def incompatibilityBindingMapping : CnLaw.LegalModel.EnumerationMapping incompatibilityBinding :=
  { entries := [("国家行政机关",[.administration]), ("监察机关",[.supervision]), ("审判机关",[.adjudication]), ("检察机关",[.prosecution])] }


@[legal_model] def incompatibilityConditionsModelBinding : CnLaw.LegalModel
    (Option OfficeClass → FactStatus → FactStatus → FactStatus) :=
  ⟨incompatibilityReading (CnLaw.Edition.select .amended2018), expressIncompatibility (CnLaw.Edition.select .amended2018)⟩


@[legal_model] def historicIncompatibilityBindingMapping : CnLaw.LegalModel.EnumerationMapping historicIncompatibilityBinding :=
  { entries := [("国家行政机关",[.administration]), ("审判机关",[.adjudication]), ("检察机关",[.prosecution])] }


@[legal_model] def historicIncompatibilityConditionsModelBinding : CnLaw.LegalModel
    (Option OfficeClass → FactStatus → FactStatus → FactStatus) :=
  ⟨incompatibilityReading (CnLaw.Edition.select .amended2004), expressIncompatibility (CnLaw.Edition.select .amended2004)⟩

/-- 原文中的职务类别与共同机关类别关联；不把类别当作特定机关身份。 -/
@[legal_model] def officeClassRef : OfficeClass → Option OrgRef
  | .administration => some (.organizationType stateAdministrativeType)
  | .supervision => some (.organizationType supervisionType)
  | .adjudication => some (.organizationType peopleCourtType)
  | .prosecution => some (.organizationType peopleProcuratorateType)

@[legal_model, legal_organization_use] def incompatibilityOrganizationRefs : OrganizationReferences incompatibilityBindingMapping :=
  ⟨officeClassRef⟩

@[legal_model, legal_organization_use] def historicIncompatibilityOrganizationRefs : OrganizationReferences historicIncompatibilityBindingMapping :=
  ⟨officeClassRef⟩

/-- 现行法的实际禁止关系与机关类别名单联合核验。完整语句标明
适用主体是常委会成员而非常委会本身；外部兼任事实仍由模型调用方核实。 -/
@[legal_model] def incompatibilityRuleMapping : CnLaw.LegalModel.EnumerationMapping incompatibilityBinding :=
  ⟨[("全国人民代表大会常务委员会的组成人员不得担任国家行政机关、监察机关、审判机关和检察机关的职务",
    [.administration,.supervision,.adjudication,.prosecution])],by simp,by simp,by decide,by decide⟩

@[legal_model, legal_organization_use] def incompatibilityRuleRefs : OrganizationReferences incompatibilityRuleMapping :=
  ⟨officeClassRef⟩

@[norm_projection] def incompatibilityProjection : CnLaw.LegalModel.EnumerationProjection incompatibilityBinding :=
  { relation := .prohibition, actor := "全国人民代表大会常务委员会的组成人员", prerequisites := []
    auditModelOmissions := true
    decode := fun text => do
      let body ← text.dropPrefix? "不得担任"
      let categories ← body.toString.dropSuffix? "的职务"
      let [first,last] := categories.toString.splitOn "和" | none
      let listed ← CnLaw.LegalModel.decodeCoveredClauses "、" incompatibilityBindingMapping.decode first
      let final ← incompatibilityBindingMapping.decode last
      return listed ++ final }

/-! ### 模型回归 -/
-- 2018版监察类别列入禁止范围，但实际兼任事实缺失，不能认定违反禁止。
example : expressIncompatibility (CnLaw.Edition.select .amended2018) (some .supervision) .established .undetermined = .undetermined := by decide
-- 2004版不含2018年新增监察机关类别，不能以新名单回溯。
example : expressIncompatibility (CnLaw.Edition.select .amended2004) (some .supervision) .established .established = .negated := by decide

/-! ## 第67条第6项：明列受监督机关（各版共用模型） -/


def oversightReadingFor (source : SourceText) (conclusion : String) :
    CnLaw.Interpretation.Reading SourceText :=
  { source := source, methods := [.literal,.historical]
    conclusion := conclusion
    scopeNote := "本项明列机关与监督工作的职权，不推定其他授权或已经监督。"
    assumptions := ["OversightTarget 表示两版具体受监督机关的并集，不等同于第65条的机关类别。"]
    externalFacts := ["实际行为机关及受监督机关身份。"] }

@[legal_versioned_model]
def oversightModel :=
  CnLaw.LegalModel.Versioned.fromEditions constitutionFamily (fun (organs : List OversightTarget) => organs) [
    .at .amended2004 (.ordinary 67) "1.6" "（六）监督国务院、中央军事委员会、最高人民法院和最高人民检察院的工作；"
      (fun source => oversightReadingFor source "常委会监督国务院、中央军委、最高法、最高检的工作。")
      [.stateCouncil,.militaryCommission,.supremeCourt,.supremeProcuratorate],
    .at .amended2018 (.ordinary 67) "1.6" "（六）监督国务院、中央军事委员会、国家监察委员会、最高人民法院和最高人民检察院的工作；"
      (fun source => oversightReadingFor source "常委会监督国务院、中央军委、国家监察委、最高法、最高检的工作。")
      [.stateCouncil,.militaryCommission,.supervisionCommission,.supremeCourt,.supremeProcuratorate]
  ] (namedProjections := [(.amended2004,"historicOversightBinding"),(.amended2018,"oversightBinding")])

/-- 此项独立派生版本输入；同机关的第65条兼职限制不能扩大本项范围。 -/
@[edition_selection]
abbrev OversightEdition := CnLaw.Edition.Selection
  oversightModel.supported

def oversightReading (edition : OversightEdition) : CnLaw.Interpretation.Reading SourceText :=
  (CnLaw.LegalModel.ruleAtSupportedEdition
    CnLaw.Semantics.Constitution.constitutionFamily oversightModel.rules edition).reading

/-- 按实际绑定版本给出监督机关明列名单，不是所有依法可受监督组织的全集。 -/
@[legal_model] def oversightTargets (edition : OversightEdition) : List OversightTarget :=
  CnLaw.LegalModel.expectedAtSupportedEdition
    CnLaw.Semantics.Constitution.constitutionFamily oversightModel.rules edition

-- 第65条仍有2004版绑定，并不证明这一项缺失的2004版监督规则存在。
example : CnLaw.LegalModel.supportedEditions CnLaw.Semantics.Constitution.constitutionFamily
    [oversightBinding] = [.amended2018] := by decide

/-- 核验该机关是否属于本项明列的监督对象，并非个案监督行为授权。 -/
@[legal_model] def hasListedOversight (edition : OversightEdition) (actor : OrgId) (target : OversightTarget) : Bool :=
  actor == npcscOrgId && (oversightTargets edition).contains target


@[legal_model] def oversightBindingMapping : CnLaw.LegalModel.EnumerationMapping oversightBinding :=
  { entries := [("国务院",[.stateCouncil]), ("中央军事委员会",[.militaryCommission]), ("国家监察委员会",[.supervisionCommission]), ("最高人民法院",[.supremeCourt]), ("最高人民检察院",[.supremeProcuratorate])] }


/-- 全部明列监督机关按现行版别核对，不能从机关类型全集推导名单。 -/
@[norm_projection] def oversightProjection : CnLaw.LegalModel.EnumerationProjection oversightBinding :=
  { relation := .authority,actor := "全国人民代表大会常务委员会",prerequisites := []
    decode := fun text => do
      let body ← text.dropPrefix? "监督"
      let body ← body.toString.dropSuffix? "的工作"
      CnLaw.LegalModel.decodeCoveredClauses "、" oversightBindingMapping.decode (body.toString.replace "和" "、")
    auditModelOmissions := true }

@[legal_model] def oversightSentenceMapping : CnLaw.LegalModel.EnumerationMapping oversightBinding :=
  { entries := [("监督国务院、中央军事委员会、国家监察委员会、最高人民法院和最高人民检察院的工作",
    [.stateCouncil,.militaryCommission,.supervisionCommission,.supremeCourt,.supremeProcuratorate])] }

@[legal_model] def oversightActorModelBinding : CnLaw.LegalModel (OrgId → OversightTarget → Bool) :=
  ⟨oversightReading (CnLaw.Edition.select .amended2018), hasListedOversight (CnLaw.Edition.select .amended2018)⟩


@[legal_model] def historicOversightBindingMapping : CnLaw.LegalModel.EnumerationMapping historicOversightBinding :=
  { entries := [("国务院",[.stateCouncil]), ("中央军事委员会",[.militaryCommission]), ("最高人民法院",[.supremeCourt]), ("最高人民检察院",[.supremeProcuratorate])] }


@[legal_model] def historicOversightActorModelBinding : CnLaw.LegalModel (OrgId → OversightTarget → Bool) :=
  ⟨oversightReading (CnLaw.Edition.select .amended2004), hasListedOversight (CnLaw.Edition.select .amended2004)⟩

/-- 监督名单中的具名机关复用稳定组织标识；所属版本的名单仍由第67条各版决定。 -/
@[legal_model] def oversightTargetRef : OversightTarget → Option OrgRef
  | .stateCouncil => some (.organization stateCouncilOrgId)
  | .militaryCommission => some (.organization centralMilitaryCommissionOrgId)
  | .supervisionCommission => some (.organization nationalSupervisionCommissionOrgId)
  | .supremeCourt => some (.organization supremeCourtOrgId)
  | .supremeProcuratorate => some (.organization supremeProcuratorateOrgId)

@[legal_model, legal_organization_use] def oversightOrganizationRefs : OrganizationReferences oversightBindingMapping :=
  ⟨oversightTargetRef⟩

@[legal_model, legal_organization_use] def historicOversightOrganizationRefs : OrganizationReferences historicOversightBindingMapping :=
  ⟨oversightTargetRef⟩

/-! ### 模型回归 -/
-- 2018版对应常委会监督国家监察委员会。
example : hasListedOversight (CnLaw.Edition.select .amended2018) npcscOrgId .supervisionCommission = true := by decide
-- 2004版在本项没有国家监察委员会，保持历史明列范围。
example : hasListedOversight (CnLaw.Edition.select .amended2004) npcscOrgId .supervisionCommission = false := by decide
-- 机关换成全国人大即不属于第67条第6项常委会的模型判断。
example : hasListedOversight (CnLaw.Edition.select .amended2018) npcOrgId .supervisionCommission = false := by decide

end CnLaw.Semantics.Constitution.CommitteeLists
