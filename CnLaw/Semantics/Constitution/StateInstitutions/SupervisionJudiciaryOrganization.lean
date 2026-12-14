import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 监察、审判、检察机关的组织关系（第125、126、132、133、137、138条）

区分监察机关领导关系、最高法院监督审判工作与最高检领导检察工作。
此处只形式化组织法明示的关系类型与事项，并不确认某个地区的具体机关已经存在
或享有特定个案的职权。实际机关使用已核实的 Organization.OrgRecord 与日期地域档案。
-/
namespace CnLaw.Semantics.Constitution.SupervisionJudiciaryOrganization

open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 第125、132、137条第二款：领导与监督的作用事项 -/

/-- 仅为三条明列的组织关系事项，不能由相似层级推断全部事务的权限。 -/
@[legal_model, legal_non_action] inductive Work where
  | supervisoryWork | trialWork | procuratorialWork
  deriving DecidableEq

@[legal_model] def relationWorks : LegalModel (List Work) :=
  ⟨{ source := constitutionFamily.source .amended2018 125 "2" "国家监察委员会领导地方各级监察委员会的工作，上级监察委员会领导下级监察委员会的工作。"
     methods := [.literal,.systematic]
     conclusion := "分别核对监察机关工作、审判工作、检察机关工作。"
     scopeNote := "只涉及各款规定的组织关系事项。"
     supporting := [⟨constitutionFamily.source .amended2018 132 "2" "最高人民法院监督地方各级人民法院和专门人民法院的审判工作，上级人民法院监督下级人民法院的审判工作。",.relatedProvision,"审判工作。 "⟩,
       ⟨constitutionFamily.source .amended2018 137 "2" "最高人民检察院领导地方各级人民检察院和专门人民检察院的工作，上级人民检察院领导下级人民检察院的工作。",.relatedProvision,"检察机关工作。 "⟩] },
    [.supervisoryWork,.trialWork,.procuratorialWork]⟩

@[legal_model] def relationWorksMapping : LegalModel.EnumerationMapping relationWorks :=
  { entries := [("监察委员会的工作",[.supervisoryWork]),("审判工作",[.trialWork]),("人民检察院的工作",[.procuratorialWork])] }

/-- 只判断明文中的国家级机关与法定类别的工作关系。
上级、下级地方机关是个案身份及层级事实，不能自动由类型同名推定。 -/
@[legal_model] def nationalRelation (principal : OrgId) (targetClass : OrgType) (work : Work) :
    Option OrgRelationKind :=
  match work with
  | .supervisoryWork =>
      if principal == nationalSupervisionCommissionOrgId && targetClass == localSupervisionType then
        some .superiorOf else none
  | .trialWork =>
      if principal == supremeCourtOrgId &&
        [localCourtType,specialCourtType,militaryCourtType].contains targetClass then
        some .supervises else none
  | .procuratorialWork =>
      if principal == supremeProcuratorateOrgId &&
        [localProcuratorateType,specialProcuratorateType,militaryProcuratorateType].contains targetClass then
        some .superiorOf else none

@[legal_model] def nationalRelationBinding : LegalModel (OrgId → OrgType → Work → Option OrgRelationKind) :=
  ⟨{ source := relationWorks.reading.source
     methods := [.literal,.systematic]
     conclusion := "国家监察委员会领导地方监察委员会工作；最高法院监督地方、专门法院审判工作；最高检领导地方、专门检察院工作。"
     scopeNote := "领导关系用 superiorOf、审判工作监督用 supervises 表示；其余未建模权限为 none。"
     supporting := relationWorks.reading.supporting }, nationalRelation⟩

/-! ## 第126、133、138条：国家级机关负责对象 -/

/-- 三条分别列举的两个国家级权力机关，复用同一机关身份。 -/
@[legal_model] def nationalAccountability : List OrgId := [npcOrgId,npcscOrgId]

@[legal_model] def supervisionAccountability : LegalModel (List OrgId) :=
  ⟨{ source := constitutionFamily.source .amended2018 126 "1" "国家监察委员会对全国人民代表大会和全国人民代表大会常务委员会负责。地方各级监察委员会对产生它的国家权力机关和上一级监察委员会负责。"
     methods := [.literal]
     conclusion := "国家监察委员会对全国人大及常委会负责。"
     scopeNote := "仅国家级名单；地方关系另核。负责不自动增加报告义务。" }, nationalAccountability⟩

@[legal_model] def supervisionAccountabilityMapping : LegalModel.EnumerationMapping supervisionAccountability :=
  { entries := [("全国人民代表大会",[npcOrgId]),("全国人民代表大会常务委员会",[npcscOrgId])] }

@[legal_model] def courtAccountability : LegalModel (List OrgId) :=
  ⟨{ source := constitutionFamily.source .amended2018 133 "1" "最高人民法院对全国人民代表大会和全国人民代表大会常务委员会负责。地方各级人民法院对产生它的国家权力机关负责。"
     methods := [.literal]
     conclusion := "最高人民法院对全国人大及常委会负责。"
     scopeNote := "本条不据此推出地方人民法院对上级法院承担同种负责义务。" }, nationalAccountability⟩

@[legal_model] def courtAccountabilityMapping : LegalModel.EnumerationMapping courtAccountability :=
  { entries := [("全国人民代表大会",[npcOrgId]),("全国人民代表大会常务委员会",[npcscOrgId])] }

@[legal_model] def procuratorateAccountability : LegalModel (List OrgId) :=
  ⟨{ source := constitutionFamily.source .amended2018 138 "1" "最高人民检察院对全国人民代表大会和全国人民代表大会常务委员会负责。地方各级人民检察院对产生它的国家权力机关和上级人民检察院负责。"
     methods := [.literal]
     conclusion := "最高人民检察院对全国人大及常委会负责。"
     scopeNote := "仅本条国家级机关的明列负责对象，个案负责机制另核。" }, nationalAccountability⟩

@[legal_model] def procuratorateAccountabilityMapping : LegalModel.EnumerationMapping procuratorateAccountability :=
  { entries := [("全国人民代表大会",[npcOrgId]),("全国人民代表大会常务委员会",[npcscOrgId])] }

/-! ### 地方各级机关负责关系

实际产生它的权力机关和上级相应机关，必须依据具体层级和机关身份分别确认。
-/

@[legal_model, legal_non_action] inductive AccountabilityBasis where
  | creatingStatePowerOrgan | superiorSupervision | superiorProcuratorate
  deriving DecidableEq

@[legal_model] def localAccountability (category : OrgType) : List AccountabilityBasis :=
  if category == localSupervisionType then [.creatingStatePowerOrgan,.superiorSupervision]
  else if category == localCourtType then [.creatingStatePowerOrgan]
  else if category == localProcuratorateType then [.creatingStatePowerOrgan,.superiorProcuratorate]
  else []

@[legal_model] def localAccountabilityBinding : LegalModel (OrgType → List AccountabilityBasis) :=
  ⟨{ source := supervisionAccountability.reading.source
     methods := [.literal,.systematic]
     conclusion := "地方监察委员会、地方检察院还向各自上级机关负责；地方人民法院本条只列产生它的国家权力机关。"
     scopeNote := "其他机关的负责对象和具体身份待别的法源，空名单不表示不存在其他法律义务。"
     supporting := [⟨courtAccountability.reading.source,.relatedProvision,"地方人民法院。 "⟩,
       ⟨procuratorateAccountability.reading.source,.relatedProvision,"地方人民检察院。 "⟩] }, localAccountability⟩

/-- 负责对象类别不代替具体机关关系证据。产生机关、上一级监察委员会、
上级检察院三项分别核定；特别不能把任意上级监察机关当作“上一级”。
未在本组三条明列的类别／对象保持待定，不据此否定其他法源的责任。 -/
@[legal_model] def localAccountabilityApplies (category : OrgType) (basis : AccountabilityBasis)
    (creatingOrgan immediateSupervision upperProcuratorate : FactStatus) : FactStatus :=
  if (localAccountability category).contains basis then
    match basis with
    | .creatingStatePowerOrgan => creatingOrgan
    | .superiorSupervision => immediateSupervision
    | .superiorProcuratorate => upperProcuratorate
  else .undetermined

@[legal_model] def localAccountabilityAppliesBinding :
    LegalModel (OrgType → AccountabilityBasis → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ localAccountabilityBinding.reading with
      conclusion := "按机关种类及具体产生／层级关系核验负责对象；法院本条不套用上级负责规则。"
      externalFacts := ["具体国家权力机关是否产生该地方机关；监察对象是否恰为上一级；检察对象是否为上级，分别核实。"] },
    localAccountabilityApplies⟩

/-- 一项一般性质穷尽三类关系的三态证据：缺失产生关系不妨碍已证实的
上级关系成立，反之亦然；法院的监督关系不能被拿来补出上级负责关系。 -/
example (creator immediate upper : FactStatus) :
    localAccountabilityApplies localSupervisionType .creatingStatePowerOrgan creator immediate upper = creator ∧
    localAccountabilityApplies localSupervisionType .superiorSupervision creator immediate upper = immediate ∧
    localAccountabilityApplies localCourtType .creatingStatePowerOrgan creator immediate upper = creator ∧
    localAccountabilityApplies localCourtType .superiorSupervision creator immediate upper = .undetermined ∧
    localAccountabilityApplies localProcuratorateType .creatingStatePowerOrgan creator immediate upper = creator ∧
    localAccountabilityApplies localProcuratorateType .superiorProcuratorate creator immediate upper = upper := by
  cases creator <;> cases immediate <;> cases upper <;> decide

@[legal_model] def localAccountabilityKinds : LegalModel (List AccountabilityBasis) :=
  ⟨localAccountabilityBinding.reading,[.creatingStatePowerOrgan,.superiorSupervision,.superiorProcuratorate]⟩

@[legal_model] def localAccountabilityKindsMapping : LegalModel.EnumerationMapping localAccountabilityKinds :=
  { entries := [("产生它的国家权力机关",[.creatingStatePowerOrgan]),("上一级监察委员会",[.superiorSupervision]),("上级人民检察院",[.superiorProcuratorate])] }

example : nationalRelation supremeCourtOrgId localCourtType .trialWork = some .supervises := by decide
example : nationalRelation supremeCourtOrgId localCourtType .procuratorialWork = none := by decide
example : nationalRelation supremeProcuratorateOrgId localProcuratorateType .procuratorialWork = some .superiorOf := by decide
example : localAccountability localCourtType = [.creatingStatePowerOrgan] := by decide
example : localAccountability localSupervisionType = [.creatingStatePowerOrgan,.superiorSupervision] := by decide

/-! ## 现行条文具体机关地位、领导和负责关系的逐记录对照

最高机关地位不等于任意行权；上、下级关系由实际机关及事项证据确认。
国家级机关、地方机关类别与相对层级角色分别保留。 -/
open CnLaw.Semantics.Shared.ActionVocabulary (Action)

@[legal_model, legal_non_action] inductive InstitutionalRelation where
  | national (principal : OrgId) (target : OrgType) (kind : OrgRelationKind) (work : Work)
  | hierarchy (category : OrgType) (kind : OrgRelationKind) (work : Work)
  deriving DecidableEq

/-- 层级关系须外部确认，上级机关对下级机关的事项关系并非由名称推定。 -/
@[legal_model] def hierarchicalRelation (category : OrgType) (work : Work) (actualHierarchy : FactStatus) :
    Option OrgRelationKind :=
  if actualHierarchy != .established then none else
  match work with
  | .supervisoryWork => if category == supervisionType then some .superiorOf else none
  | .trialWork => if category == peopleCourtType then some .supervises else none
  | .procuratorialWork => if category == peopleProcuratorateType then some .superiorOf else none

@[legal_model] def hierarchicalRelationBinding : LegalModel (OrgType → Work → FactStatus → Option OrgRelationKind) :=
  ⟨nationalRelationBinding.reading,hierarchicalRelation⟩

@[legal_model, legal_non_action] inductive HighestInstitution where
  | highestFor (institution : OrgId) (work : Work)
  deriving DecidableEq

@[legal_model] def supervisionHighestRole : LegalModel (List HighestInstitution) :=
  ⟨nationalSupervisionCommissionIdentity.reading,[.highestFor nationalSupervisionCommissionOrgId .supervisoryWork]⟩

@[legal_model] def supervisionHighestRoleMapping : LegalModel.EnumerationMapping supervisionHighestRole :=
  { entries := [("是最高监察机关",[.highestFor nationalSupervisionCommissionOrgId .supervisoryWork])] }

@[norm_projection] def supervisionHighestRoleProjection : LegalModel.EnumerationProjection supervisionHighestRole :=
  { relation := .composition, actor := "中华人民共和国国家监察委员会"
    prerequisites := [], decode := supervisionHighestRoleMapping.decode }

@[legal_model] def supervisionHighestActor : LegalModel (List OrgId) :=
  ⟨nationalSupervisionCommissionIdentity.reading,[nationalSupervisionCommissionOrgId]⟩

@[legal_model] def supervisionHighestActorMapping : LegalModel.EnumerationMapping supervisionHighestActor :=
  { entries := [("中华人民共和国国家监察委员会",[nationalSupervisionCommissionOrgId])] }

@[legal_model, legal_organization_use] def supervisionHighestActorRefs : OrganizationReferences supervisionHighestActorMapping :=
  ⟨fun id => some (.organization id)⟩

@[norm_projection] def supervisionHighestActorProjection : LegalModel.EnumerationProjection supervisionHighestActor :=
  { relation := .composition, focus := .subject "是最高监察机关"
    prerequisites := [], decode := supervisionHighestActorMapping.decode }

@[legal_model] def courtHighestRole : LegalModel (List HighestInstitution) :=
  ⟨supremeCourtIdentity.reading,[.highestFor supremeCourtOrgId .trialWork]⟩

@[legal_model] def courtHighestRoleMapping : LegalModel.EnumerationMapping courtHighestRole :=
  { entries := [("是最高审判机关",[.highestFor supremeCourtOrgId .trialWork])] }

@[norm_projection] def courtHighestRoleProjection : LegalModel.EnumerationProjection courtHighestRole :=
  { relation := .composition, actor := "最高人民法院"
    prerequisites := [], decode := courtHighestRoleMapping.decode }

@[legal_model] def courtHighestActor : LegalModel (List OrgId) :=
  ⟨supremeCourtIdentity.reading,[supremeCourtOrgId]⟩

@[legal_model] def courtHighestActorMapping : LegalModel.EnumerationMapping courtHighestActor :=
  { entries := [("最高人民法院",[supremeCourtOrgId])] }

@[legal_model, legal_organization_use] def courtHighestActorRefs : OrganizationReferences courtHighestActorMapping :=
  ⟨fun id => some (.organization id)⟩

@[norm_projection] def courtHighestActorProjection : LegalModel.EnumerationProjection courtHighestActor :=
  { relation := .composition, focus := .subject "是最高审判机关"
    prerequisites := [], decode := courtHighestActorMapping.decode }

@[legal_model] def procuratorateHighestRole : LegalModel (List HighestInstitution) :=
  ⟨supremeProcuratorateIdentity.reading,[.highestFor supremeProcuratorateOrgId .procuratorialWork]⟩

@[legal_model] def procuratorateHighestRoleMapping : LegalModel.EnumerationMapping procuratorateHighestRole :=
  { entries := [("是最高检察机关",[.highestFor supremeProcuratorateOrgId .procuratorialWork])] }

@[norm_projection] def procuratorateHighestRoleProjection : LegalModel.EnumerationProjection procuratorateHighestRole :=
  { relation := .composition, actor := "最高人民检察院"
    prerequisites := [], decode := fun text => procuratorateHighestRoleMapping.decode ("是" ++ text) }

@[legal_model] def procuratorateHighestActor : LegalModel (List OrgId) :=
  ⟨supremeProcuratorateIdentity.reading,[supremeProcuratorateOrgId]⟩

@[legal_model] def procuratorateHighestActorMapping : LegalModel.EnumerationMapping procuratorateHighestActor :=
  { entries := [("最高人民检察院",[supremeProcuratorateOrgId])] }

@[legal_model, legal_organization_use] def procuratorateHighestActorRefs : OrganizationReferences procuratorateHighestActorMapping :=
  ⟨fun id => some (.organization id)⟩

@[norm_projection] def procuratorateHighestActorProjection : LegalModel.EnumerationProjection procuratorateHighestActor :=
  { relation := .composition, focus := .subject "最高检察机关"
    prerequisites := [], decode := procuratorateHighestActorMapping.decode }

@[legal_model] def supervisionLeadership : LegalModel (List InstitutionalRelation) :=
  ⟨{ source := constitutionFamily.source .amended2018 125 "2" "国家监察委员会领导地方各级监察委员会的工作，上级监察委员会领导下级监察委员会的工作。", methods := [.literal,.systematic]
     conclusion := "国家级和上级机关的明列工作关系。"
     scopeNote := "只确认条文明列事项；个案层级证据另核，不由机关名称推断。" },([localSupervisionType].filterMap (fun target => (nationalRelation nationalSupervisionCommissionOrgId target .supervisoryWork).map (fun r => InstitutionalRelation.national nationalSupervisionCommissionOrgId target r .supervisoryWork))) ++ ((hierarchicalRelation supervisionType .supervisoryWork .established).toList.map (fun r => InstitutionalRelation.hierarchy supervisionType r .supervisoryWork))⟩

@[legal_model] def supervisionLeadershipMapping : LegalModel.EnumerationMapping supervisionLeadership :=
  { entries := [("国家监察委员会领导地方各级监察委员会的工作",[.national nationalSupervisionCommissionOrgId localSupervisionType .superiorOf .supervisoryWork]), ("上级监察委员会领导下级监察委员会的工作",[.hierarchy supervisionType .superiorOf .supervisoryWork])] }

@[norm_projection] def supervisionLeadershipProjection : LegalModel.EnumerationProjection supervisionLeadership :=
  { relation := .authority, actor := "国家监察委员会、上级监察委员会"
    prerequisites := [], decode := LegalModel.decodeCoveredClauses "，" supervisionLeadershipMapping.decode, auditModelOmissions := true }

@[legal_model] def courtLeadership : LegalModel (List InstitutionalRelation) :=
  ⟨{ source := constitutionFamily.source .amended2018 132 "2" "最高人民法院监督地方各级人民法院和专门人民法院的审判工作，上级人民法院监督下级人民法院的审判工作。", methods := [.literal,.systematic]
     conclusion := "国家级和上级机关的明列工作关系。"
     scopeNote := "只确认条文明列事项；个案层级证据另核，不由机关名称推断。" },([localCourtType,specialCourtType].filterMap (fun target => (nationalRelation supremeCourtOrgId target .trialWork).map (fun r => InstitutionalRelation.national supremeCourtOrgId target r .trialWork))) ++ ((hierarchicalRelation peopleCourtType .trialWork .established).toList.map (fun r => InstitutionalRelation.hierarchy peopleCourtType r .trialWork))⟩

@[legal_model] def courtLeadershipMapping : LegalModel.EnumerationMapping courtLeadership :=
  { entries := [("最高人民法院监督地方各级人民法院和专门人民法院的审判工作",[.national supremeCourtOrgId localCourtType .supervises .trialWork,.national supremeCourtOrgId specialCourtType .supervises .trialWork]), ("上级人民法院监督下级人民法院的审判工作",[.hierarchy peopleCourtType .supervises .trialWork])] }

@[norm_projection] def courtLeadershipProjection : LegalModel.EnumerationProjection courtLeadership :=
  { relation := .authority, actor := "最高人民法院、上级人民法院"
    prerequisites := [], decode := LegalModel.decodeCoveredClauses "，" courtLeadershipMapping.decode, auditModelOmissions := true }

@[legal_model] def procuratorateNationalLeadership : LegalModel (List InstitutionalRelation) :=
  ⟨{ source := constitutionFamily.source .amended2018 137 "2" "最高人民检察院领导地方各级人民检察院和专门人民检察院的工作", methods := [.literal,.systematic]
     conclusion := "该句分别保留上级和国家级机关的工作关系。"
     scopeNote := "只确认条文明列事项；个案层级证据另核，不由机关名称推断。" },([localProcuratorateType,specialProcuratorateType].filterMap (fun target => (nationalRelation supremeProcuratorateOrgId target .procuratorialWork).map (fun r => InstitutionalRelation.national supremeProcuratorateOrgId target r .procuratorialWork)))⟩

@[legal_model] def procuratorateNationalLeadershipMapping : LegalModel.EnumerationMapping procuratorateNationalLeadership :=
  { entries := [("最高人民检察院领导地方各级人民检察院和专门人民检察院的工作",[.national supremeProcuratorateOrgId localProcuratorateType .superiorOf .procuratorialWork,.national supremeProcuratorateOrgId specialProcuratorateType .superiorOf .procuratorialWork])] }

@[norm_projection] def procuratorateNationalLeadershipProjection : LegalModel.EnumerationProjection procuratorateNationalLeadership :=
  { relation := .authority, actor := "最高人民检察院"
    prerequisites := [], decode := fun text => procuratorateNationalLeadershipMapping.decode ("最高人民检察院" ++ text), auditModelOmissions := true }

@[legal_model] def procuratorateUpperLeadership : LegalModel (List InstitutionalRelation) :=
  ⟨{ source := constitutionFamily.source .amended2018 137 "2" "上级人民检察院领导下级人民检察院的工作", methods := [.literal,.systematic]
     conclusion := "该句分别保留上级和国家级机关的工作关系。"
     scopeNote := "只确认条文明列事项；个案层级证据另核，不由机关名称推断。" },((hierarchicalRelation peopleProcuratorateType .procuratorialWork .established).toList.map (fun r => InstitutionalRelation.hierarchy peopleProcuratorateType r .procuratorialWork))⟩

@[legal_model] def procuratorateUpperLeadershipMapping : LegalModel.EnumerationMapping procuratorateUpperLeadership :=
  { entries := [("上级人民检察院领导下级人民检察院的工作",[.hierarchy peopleProcuratorateType .superiorOf .procuratorialWork])] }

@[norm_projection] def procuratorateUpperLeadershipProjection : LegalModel.EnumerationProjection procuratorateUpperLeadership :=
  { relation := .authority, actor := "上级人民检察院"
    prerequisites := [], decode := fun text => procuratorateUpperLeadershipMapping.decode ("上级人民检察院" ++ text), auditModelOmissions := true }

/-- 负责关系与领导、监督关系分开，地方的产生机关及上一级机关需另核。 -/
@[legal_model, legal_non_action] inductive AccountabilityRelation where
  | national (actor recipient : OrgId)
  | local (category : OrgType) (basis : AccountabilityBasis)
  deriving DecidableEq

@[legal_model] def supervisionResponsibleRelations : LegalModel (List AccountabilityRelation) :=
  ⟨{ source := constitutionFamily.source .amended2018 126 "1" "国家监察委员会对全国人民代表大会和全国人民代表大会常务委员会负责。地方各级监察委员会对产生它的国家权力机关和上一级监察委员会负责。", methods := [.literal,.systematic]
     conclusion := "国家级及地方监察机关的明列负责对象。"
     scopeNote := "只确认证明的负责对象，不增加报告义务或自动推断实际上下级关系。" },(nationalAccountability.map (AccountabilityRelation.national nationalSupervisionCommissionOrgId)) ++ ((localAccountability localSupervisionType).map (AccountabilityRelation.local localSupervisionType))⟩

@[legal_model] def supervisionResponsibleRelationsMapping : LegalModel.EnumerationMapping supervisionResponsibleRelations :=
  { entries := [("国家监察委员会对全国人民代表大会和全国人民代表大会常务委员会负责",[.national nationalSupervisionCommissionOrgId npcOrgId,.national nationalSupervisionCommissionOrgId npcscOrgId]), ("地方各级监察委员会对产生它的国家权力机关和上一级监察委员会负责",[.local localSupervisionType .creatingStatePowerOrgan,.local localSupervisionType .superiorSupervision])] }

@[norm_projection] def supervisionResponsibleRelationsProjection : LegalModel.EnumerationProjection supervisionResponsibleRelations :=
  { relation := .duty, actor := "国家监察委员会、地方各级监察委员会"
    prerequisites := [], decode := LegalModel.decodeCoveredClauses "；" supervisionResponsibleRelationsMapping.decode, auditModelOmissions := true }

@[legal_model] def courtNationalResponsible : LegalModel (List AccountabilityRelation) :=
  ⟨{ source := constitutionFamily.source .amended2018 133 "1" "最高人民法院对全国人民代表大会和全国人民代表大会常务委员会负责。", methods := [.literal,.systematic]
     conclusion := "本句的负责主体及法定相对对象。"
     scopeNote := "只确认证明的负责对象，不增加报告义务或自动推断实际上下级关系。" },(nationalAccountability.map (AccountabilityRelation.national supremeCourtOrgId))⟩

@[legal_model] def courtNationalResponsibleMapping : LegalModel.EnumerationMapping courtNationalResponsible :=
  { entries := [("最高人民法院对全国人民代表大会和全国人民代表大会常务委员会负责",[.national supremeCourtOrgId npcOrgId,.national supremeCourtOrgId npcscOrgId])] }

@[norm_projection] def courtNationalResponsibleProjection : LegalModel.EnumerationProjection courtNationalResponsible :=
  { relation := .duty, actor := "最高人民法院"
    prerequisites := [], decode := fun text => courtNationalResponsibleMapping.decode ("最高人民法院" ++ text), auditModelOmissions := true }

@[legal_model] def courtLocalResponsible : LegalModel (List AccountabilityRelation) :=
  ⟨{ source := constitutionFamily.source .amended2018 133 "1" "地方各级人民法院对产生它的国家权力机关负责。", methods := [.literal,.systematic]
     conclusion := "本句的负责主体及法定相对对象。"
     scopeNote := "只确认证明的负责对象，不增加报告义务或自动推断实际上下级关系。" },((localAccountability localCourtType).map (AccountabilityRelation.local localCourtType))⟩

@[legal_model] def courtLocalResponsibleMapping : LegalModel.EnumerationMapping courtLocalResponsible :=
  { entries := [("地方各级人民法院对产生它的国家权力机关负责",[.local localCourtType .creatingStatePowerOrgan])] }

@[norm_projection] def courtLocalResponsibleProjection : LegalModel.EnumerationProjection courtLocalResponsible :=
  { relation := .duty, actor := "地方各级人民法院"
    prerequisites := [], decode := fun text => courtLocalResponsibleMapping.decode ("地方各级人民法院" ++ text), auditModelOmissions := true }

@[legal_model] def procuratorateNationalResponsible : LegalModel (List AccountabilityRelation) :=
  ⟨{ source := constitutionFamily.source .amended2018 138 "1" "最高人民检察院对全国人民代表大会和全国人民代表大会常务委员会负责。", methods := [.literal,.systematic]
     conclusion := "本句的负责主体及法定相对对象。"
     scopeNote := "只确认证明的负责对象，不增加报告义务或自动推断实际上下级关系。" },(nationalAccountability.map (AccountabilityRelation.national supremeProcuratorateOrgId))⟩

@[legal_model] def procuratorateNationalResponsibleMapping : LegalModel.EnumerationMapping procuratorateNationalResponsible :=
  { entries := [("最高人民检察院对全国人民代表大会和全国人民代表大会常务委员会负责",[.national supremeProcuratorateOrgId npcOrgId,.national supremeProcuratorateOrgId npcscOrgId])] }

@[norm_projection] def procuratorateNationalResponsibleProjection : LegalModel.EnumerationProjection procuratorateNationalResponsible :=
  { relation := .duty, actor := "最高人民检察院"
    prerequisites := [], decode := fun text => procuratorateNationalResponsibleMapping.decode ("最高人民检察院" ++ text), auditModelOmissions := true }

@[legal_model] def procuratorateLocalResponsible : LegalModel (List AccountabilityRelation) :=
  ⟨{ source := constitutionFamily.source .amended2018 138 "1" "地方各级人民检察院对产生它的国家权力机关和上级人民检察院负责。", methods := [.literal,.systematic]
     conclusion := "本句的负责主体及法定相对对象。"
     scopeNote := "只确认证明的负责对象，不增加报告义务或自动推断实际上下级关系。" },((localAccountability localProcuratorateType).map (AccountabilityRelation.local localProcuratorateType))⟩

@[legal_model] def procuratorateLocalResponsibleMapping : LegalModel.EnumerationMapping procuratorateLocalResponsible :=
  { entries := [("地方各级人民检察院对产生它的国家权力机关和上级人民检察院负责",[.local localProcuratorateType .creatingStatePowerOrgan,.local localProcuratorateType .superiorProcuratorate])] }

@[norm_projection] def procuratorateLocalResponsibleProjection : LegalModel.EnumerationProjection procuratorateLocalResponsible :=
  { relation := .duty, actor := "地方各级人民检察院"
    prerequisites := [], decode := fun text => procuratorateLocalResponsibleMapping.decode ("地方各级人民检察院" ++ text), auditModelOmissions := true }

example : hierarchicalRelation peopleCourtType .trialWork .undetermined = none ∧
    hierarchicalRelation peopleCourtType .trialWork .established = some .supervises := by decide

end CnLaw.Semantics.Constitution.SupervisionJudiciaryOrganization
