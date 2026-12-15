import CnLaw.Semantics.Constitution.StateInstitutions.IndependentPowers
import CnLaw.Semantics.Constitution.Editions
import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.StandingCommitteeTerm
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeLists

/-!
# 全国人大常委会工作与委员会程序（第68—71条）

第68条主持、召集及委员长会议；第69条负责及报告；第70条专门委员会；第71条调查及必要材料。
2004、2018年版本分别核对。具体重要性、必要性、报告、领导及材料范围不是模型自动认定的事实。

## 机构职能、报告义务及调查程序
第68条分别规定委员长主持和召集、副委员长及秘书长协助，以及委员长会议的组成和重要日常工作。
第69条同时列负责及报告，不将义务理解为另一项授权。第70条明确专门委员会、其他需要设立的委员会、
闭会领导关系及议案工作；2004法律委员会与2018宪法和法律委员会使用不同版本范围。
第71条组织特定调查委员会、据其报告作相应决议和调查中材料供给是独立判断。
必要性、相关事项、具体调查、报告和材料的相应性均须针对实际事件查证。未知不得默认为成立。
-/

namespace CnLaw.Semantics.Constitution.CommitteeWork

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority StandingCommitteeTerm

/-! ## 第68条第1款：主持、召集与协助 -/

/-- 区分主持工作、召集会议和协助工作三种动作；不是委员长会议组成的职位列表。 -/
@[legal_model, legal_action] inductive OfficerTask where | preside | convene | assist deriving DecidableEq, Repr

/-- 第68条第1款将主持、召集和协助分别关联职务；不认定实际履职情况。 -/
@[legal_model] def officerTask (o : Office) : OfficerTask → Bool
  | .preside | .convene => o == .chair
  | .assist => o == .viceChair || o == .secretaryGeneral


@[legal_model] def committeeOfficersModelBinding :=
  CnLaw.LegalModel.mk
    { source := (constitutionFamily.source .amended2018 (.ordinary 68) "1" "全国人民代表大会常务委员会委员长主持全国人民代表大会常务委员会的工作，召集全国人民代表大会常务委员会会议。副委员长、秘书长协助委员长工作。"), methods := [.literal]
      conclusion := "委员长主持常委会工作、召集常委会会议；副委员长和秘书长协助。"
      scopeNote := "主持、召集及协助不是同一职权。" }
    ((officerTask))

@[legal_model] def officerTaskPairs : CnLaw.LegalModel (List (Office × OfficerTask)) :=
  CnLaw.LegalModel.mk committeeOfficersModelBinding.reading (committeeOfficeTypeModel.expected.flatMap (fun o => ([OfficerTask.preside,.convene,.assist].filter (officerTask o)).map (fun t => (o,t))))

@[legal_model] def officerTaskPairMapping : CnLaw.LegalModel.EnumerationMapping officerTaskPairs :=
  { entries := [("委员长主持全国人民代表大会常务委员会的工作",[(.chair,.preside)]), ("召集全国人民代表大会常务委员会会议",[(.chair,.convene)]), ("副委员长、秘书长协助委员长工作",[(.viceChair,.assist),(.secretaryGeneral,.assist)])] }


/-! ## 第68条第2款：委员长会议 -/

/-- 第68条第二款名单为委员长、副委员长、秘书长，不含普通委员。名单描述职务类别而非人员数。 -/
@[legal_model] def chairMeetingOffices : List Office := [.chair,.viceChair,.secretaryGeneral]

/-- 第68条第2款同时要求事务重要且属于日常工作，二者缺证不作成立判断。 -/
@[legal_model] def chairMeetingWork (important daily : FactStatus) := important.and daily


@[legal_model] def chairMeetingBinding :=
  CnLaw.LegalModel.mk
    { source := (constitutionFamily.source .amended2018 (.ordinary 68) "2" "委员长、副委员长、秘书长组成委员长会议，处理全国人民代表大会常务委员会的重要日常工作。"), methods := [.literal]
      conclusion := "委员长、副委员长、秘书长组成委员长会议。"
      scopeNote := "仅明列职务类别，不推定人数或具体权限。" }
    ((chairMeetingOffices))

@[legal_model] def chairMeetingMapping : CnLaw.LegalModel.EnumerationMapping chairMeetingBinding :=
  { entries := [("委员长",[.chair]), ("副委员长",[.viceChair]), ("秘书长",[.secretaryGeneral])] }


@[legal_model] def chairMeetingWorkModelBinding :=
  CnLaw.LegalModel.mk
    { source := chairMeetingBinding.reading.source, methods := [.literal]
      conclusion := "委员长会议处理常委会的重要日常工作。"
      scopeNote := "事项的重要性及日常工作归属须核实。" }
    ((chairMeetingWork))

/-- 第68条的委员长会议为法定组织类别；具体成员以及本次会议另查。 -/
@[legal_model] def chairMeetingType : OrgType := ⟨"prc.npcsc.chair_meeting"⟩

@[legal_model] def chairMeetingClass : CnLaw.LegalModel OrgType :=
  ⟨{ source := chairMeetingBinding.reading.source
     methods := [.literal]
     conclusion := "委员长、副委员长、秘书长组成委员长会议。"
     scopeNote := "类别不预设具体会议、成员及事项。" }, chairMeetingType⟩

@[legal_model, legal_organization] def chairMeetingNames : IdentityNames chairMeetingClass :=
  ⟨["委员长会议"], by decide, by decide, by decide, false, []⟩

/-! ## 第69条：向全国人大负责及报告 -/

/-- 第69条规定常委会向全国人大负责并报告工作，两项义务的相对机关相同。 -/
@[legal_model, legal_action] inductive Accountability where | beResponsible | reportWork deriving DecidableEq, Repr

/-- 第69条承担负责和报告义务的相对主体相同，义务并不是权限授予。 -/
@[legal_model] def owes (actor recipient : OrgId) (_ : Accountability) :=
  actor == npcscOrgId && recipient == npcOrgId


@[legal_model] def committeeAccountabilityModelBinding :=
  CnLaw.LegalModel.mk
    { source := (constitutionFamily.source .amended2018 (.ordinary 69) "1" "全国人民代表大会常务委员会对全国人民代表大会负责并报告工作。"), methods := [.literal]
      conclusion := "常委会向全国人大负责并报告工作。"
      scopeNote := "两项义务相对主体相同，不等于授权。" }
    ((owes))

@[legal_model] def committeeAccountabilities : CnLaw.LegalModel (List Accountability) :=
  CnLaw.LegalModel.mk committeeAccountabilityModelBinding.reading [.beResponsible,.reportWork]

@[legal_model] def committeeAccountabilityMapping : CnLaw.LegalModel.EnumerationMapping committeeAccountabilities :=
  { entries := [("负责",[.beResponsible]), ("报告工作",[.reportWork])] }


/-- 第69条实际抽取将两项义务合在一个记录中，义务主体和相对机关分别核验。
从既有 owes 取出确实成立的两项关系，不能把负责改成报告或倒转关系。 -/
@[legal_model] def reportingRelations : CnLaw.LegalModel
    (List (CnLaw.Semantics.Shared.ActionVocabulary.Action × OrgId)) :=
  ⟨committeeAccountabilityModelBinding.reading,
    ([Accountability.beResponsible,.reportWork].filter (owes npcscOrgId npcOrgId)).map
      (fun a => (match a with | .beResponsible => .beResponsible | .reportWork => .report,npcOrgId))⟩

@[legal_model] def reportingRelationsMapping : CnLaw.LegalModel.EnumerationMapping reportingRelations :=
  { entries := [("对全国人民代表大会负责并报告工作",[(.beResponsible,npcOrgId),(.report,npcOrgId)])] }

@[norm_projection] def reportingRelationsProjection : CnLaw.LegalModel.EnumerationProjection reportingRelations :=
  { relation := .duty, actor := "全国人民代表大会常务委员会"
    prerequisites := [], decode := reportingRelationsMapping.decode, auditModelOmissions := true,
    wrongActors := ["全国人民代表大会"] }

@[legal_model] def reportingActor : CnLaw.LegalModel (List OrgId) :=
  ⟨committeeAccountabilityModelBinding.reading,[npcscOrgId]⟩

@[legal_model] def reportingActorMapping : CnLaw.LegalModel.EnumerationMapping reportingActor :=
  { entries := [("全国人民代表大会常务委员会",[npcscOrgId])] }

@[legal_model, legal_organization_use] def reportingActorRefs : OrganizationReferences reportingActorMapping :=
  ⟨fun id => some (.organization id)⟩

@[norm_projection] def reportingActorProjection : CnLaw.LegalModel.EnumerationProjection reportingActor :=
  { relation := .duty, focus := .subject "对全国人民代表大会负责并报告工作"
    prerequisites := [], decode := reportingActorMapping.decode }

/-! ## 第70条第1款：专门委员会与领导关系（2004、2018版） -/

/-- 跨版并存法律委员会和宪法和法律委员会；由版别确定各自的明列性。other 表示其他需要设立的专门委员会，必须有需要的依据。 -/
@[legal_model, legal_non_action] inductive Specialty where
  | ethnic | law | constitutionAndLaw | finance | educationScienceCultureHealth | foreignAffairs | overseasChinese | other
  deriving DecidableEq, Repr

/-- 第70条区分各版本明列委员会及因需要设立的其他委员会。后者需外部依据。 -/
@[legal_model] private def establishFor (modern : Bool) (actor : OrgId) (s : Specialty)
    (needed : FactStatus) : FactStatus :=
  if actor != npcOrgId then .negated else
  match s with
  | .other => needed
  | .law => .ofBool (!modern)
  | .constitutionAndLaw => .ofBool (modern)
  | _ => .established

/-- 第70条第1款常委会的领导关系以闭会为前提。 -/
@[legal_model] def recessLeadership (leader : OrgId) (recess : FactStatus) :=
  (FactStatus.ofBool (leader == npcscOrgId)).and recess


/-- 两版共享设立判断，法律委员会和宪法和法律委员会的明列范围由真实版别绑定区分。 -/
@[legal_versioned_model] def specialCommitteeModel :=
  CnLaw.LegalModel.Versioned.ofCases constitutionFamily establishFor [
    ({ source := (constitutionFamily.source .amended2004 (.ordinary 70) "1" "全国人民代表大会设立民族委员会、法律委员会、财政经济委员会、教育科学文化卫生委员会、外事委员会、华侨委员会和其他需要设立的专门委员会。在全国人民代表大会闭会期间，各专门委员会受全国人民代表大会常务委员会的领导。"), methods := [.literal,.historical]
       conclusion := "2004年本款明列法律委员会；其他委员会须有需要。"
       scopeNote := "不把后版宪法和法律委员会名称反投历史版本。" }, false),
    ({ source := (constitutionFamily.source .amended2018 (.ordinary 70) "1" "全国人民代表大会设立民族委员会、宪法和法律委员会、财政经济委员会、教育科学文化卫生委员会、外事委员会、华侨委员会和其他需要设立的专门委员会。在全国人民代表大会闭会期间，各专门委员会受全国人民代表大会常务委员会的领导。"), methods := [.literal,.historical]
       conclusion := "人大设立明列专门委员会；其他专门委员会取决于需要，闭会时受常委会领导。"
       scopeNote := "委员会类型按版本区分；需要及闭会为事实。" }, true)
  ] (namedProjections := [(.amended2004,"historicSpecialCommitteeBinding"),(.amended2018,"specialCommitteeEstablishmentModelBinding")])

@[edition_selection]
abbrev Edition := CnLaw.Edition.Selection specialCommitteeModel.supported

/-- 仅在本组已绑定版别下选择设立规则。 -/
@[legal_model] def establish (edition : Edition) (actor : OrgId) (s : Specialty)
    (needed : FactStatus) : FactStatus :=
  specialCommitteeModel.expectedAt edition actor s needed

/-- 闭会领导关系是独立程序条件，不由委员会列举的判断推出。 -/
@[legal_model] def specialCommitteeLeadershipBinding :=
  CnLaw.LegalModel.mk specialCommitteeEstablishmentModelBinding.reading recessLeadership

/-- other 仅是条文明确的开放列举表示，须另查设立需要；不得从该构造子生成一个具体委员会。 -/
@[legal_model] def specialtyTypes2018 : CnLaw.LegalModel (List Specialty) :=
  CnLaw.LegalModel.mk specialCommitteeEstablishmentModelBinding.reading (([.ethnic,.law,.constitutionAndLaw,.finance,.educationScienceCultureHealth,.foreignAffairs,.overseasChinese,.other] : List Specialty).filter (fun s => establish (CnLaw.Edition.select .amended2018) npcOrgId s .established == .established))

@[legal_model] def specialtyMapping2018 : CnLaw.LegalModel.EnumerationMapping specialtyTypes2018 :=
  { entries := [("民族委员会",[.ethnic]), ("宪法和法律委员会",[.constitutionAndLaw]), ("财政经济委员会",[.finance]), ("教育科学文化卫生委员会",[.educationScienceCultureHealth]), ("外事委员会",[.foreignAffairs]), ("华侨委员会",[.overseasChinese]), ("其他需要设立的专门委员会",[.other])] }

@[legal_model] def specialtyTypes2004 : CnLaw.LegalModel (List Specialty) :=
  CnLaw.LegalModel.mk historicSpecialCommitteeBinding.reading (([.ethnic,.law,.constitutionAndLaw,.finance,.educationScienceCultureHealth,.foreignAffairs,.overseasChinese,.other] : List Specialty).filter (fun s => establish (CnLaw.Edition.select .amended2004) npcOrgId s .established == .established))

@[legal_model] def specialtyMapping2004 : CnLaw.LegalModel.EnumerationMapping specialtyTypes2004 :=
  { entries := [("民族委员会",[.ethnic]), ("法律委员会",[.law]), ("财政经济委员会",[.finance]), ("教育科学文化卫生委员会",[.educationScienceCultureHealth]), ("外事委员会",[.foreignAffairs]), ("华侨委员会",[.overseasChinese]), ("其他需要设立的专门委员会",[.other])] }


/-! ### 第70条：专门委员会的统一机关标识

本条的具体委员会名称不同于条文中“其他需要设立的专门委员会”这一开放范围。
法律委员会和宪法和法律委员会分别锚定2004和2018文本；此处不从名称变化推定实际机关继承或撤销。
其余同名机关用一个身份对象，由各版本已经绑定的名单决定是否明列。
-/

@[legal_model] def ethnicCommitteeId : OrgId := ⟨"cn-npc-ethnic-committee"⟩

@[legal_model] def ethnicCommitteeIdentity : CnLaw.LegalModel OrgId :=
  ⟨{ source := specialCommitteeEstablishmentModelBinding.reading.source
     methods := [.literal]
     conclusion := "第70条明列民族委员会。"
     scopeNote := "组织标识不证明某项具体权限、任职或连续存在。" }, ethnicCommitteeId⟩

@[legal_model, legal_organization] def ethnicCommitteeNames : IdentityNames ethnicCommitteeIdentity :=
  ⟨["民族委员会"], by decide, by decide, by decide, false, []⟩

@[legal_model] def lawCommitteeHistoricId : OrgId := ⟨"cn-npc-law-committee-historic"⟩

@[legal_model] def lawCommitteeHistoricIdentity : CnLaw.LegalModel OrgId :=
  ⟨{ source := historicSpecialCommitteeBinding.reading.source
     methods := [.literal]
     conclusion := "第70条明列法律委员会。"
     scopeNote := "组织标识不证明某项具体权限、任职或连续存在。" }, lawCommitteeHistoricId⟩

@[legal_model, legal_organization] def lawCommitteeHistoricNames : IdentityNames lawCommitteeHistoricIdentity :=
  ⟨["法律委员会"], by decide, by decide, by decide, false, []⟩

@[legal_model] def constitutionLawCommitteeId : OrgId := ⟨"cn-npc-constitution-law-committee"⟩

@[legal_model] def constitutionLawCommitteeIdentity : CnLaw.LegalModel OrgId :=
  ⟨{ source := specialCommitteeEstablishmentModelBinding.reading.source
     methods := [.literal]
     conclusion := "第70条明列宪法和法律委员会。"
     scopeNote := "组织标识不证明某项具体权限、任职或连续存在。" }, constitutionLawCommitteeId⟩

@[legal_model, legal_organization] def constitutionLawCommitteeNames : IdentityNames constitutionLawCommitteeIdentity :=
  ⟨["宪法和法律委员会"], by decide, by decide, by decide, false, []⟩

@[legal_model] def financeCommitteeId : OrgId := ⟨"cn-npc-finance-economy-committee"⟩

@[legal_model] def financeCommitteeIdentity : CnLaw.LegalModel OrgId :=
  ⟨{ source := specialCommitteeEstablishmentModelBinding.reading.source
     methods := [.literal]
     conclusion := "第70条明列财政经济委员会。"
     scopeNote := "组织标识不证明某项具体权限、任职或连续存在。" }, financeCommitteeId⟩

@[legal_model, legal_organization] def financeCommitteeNames : IdentityNames financeCommitteeIdentity :=
  ⟨["财政经济委员会"], by decide, by decide, by decide, false, []⟩

@[legal_model] def educationCommitteeId : OrgId := ⟨"cn-npc-education-science-culture-health-committee"⟩

@[legal_model] def educationCommitteeIdentity : CnLaw.LegalModel OrgId :=
  ⟨{ source := specialCommitteeEstablishmentModelBinding.reading.source
     methods := [.literal]
     conclusion := "第70条明列教育科学文化卫生委员会。"
     scopeNote := "组织标识不证明某项具体权限、任职或连续存在。" }, educationCommitteeId⟩

@[legal_model, legal_organization] def educationCommitteeNames : IdentityNames educationCommitteeIdentity :=
  ⟨["教育科学文化卫生委员会"], by decide, by decide, by decide, false, []⟩

@[legal_model] def foreignAffairsCommitteeId : OrgId := ⟨"cn-npc-foreign-affairs-committee"⟩

@[legal_model] def foreignAffairsCommitteeIdentity : CnLaw.LegalModel OrgId :=
  ⟨{ source := specialCommitteeEstablishmentModelBinding.reading.source
     methods := [.literal]
     conclusion := "第70条明列外事委员会。"
     scopeNote := "组织标识不证明某项具体权限、任职或连续存在。" }, foreignAffairsCommitteeId⟩

@[legal_model, legal_organization] def foreignAffairsCommitteeNames : IdentityNames foreignAffairsCommitteeIdentity :=
  ⟨["外事委员会"], by decide, by decide, by decide, false, []⟩

@[legal_model] def overseasChineseCommitteeId : OrgId := ⟨"cn-npc-overseas-chinese-committee"⟩

@[legal_model] def overseasChineseCommitteeIdentity : CnLaw.LegalModel OrgId :=
  ⟨{ source := specialCommitteeEstablishmentModelBinding.reading.source
     methods := [.literal]
     conclusion := "第70条明列华侨委员会。"
     scopeNote := "组织标识不证明某项具体权限、任职或连续存在。" }, overseasChineseCommitteeId⟩

@[legal_model, legal_organization] def overseasChineseCommitteeNames : IdentityNames overseasChineseCommitteeIdentity :=
  ⟨["华侨委员会"], by decide, by decide, by decide, false, []⟩

/-- 复用本条的各版名单；其他需要设立的机构需要另外证据，不生成一个残余具名机关。 -/
@[legal_model] def specialtyRef : Specialty → Option OrgRef
  | .ethnic => some (.organization ethnicCommitteeId)
  | .law => some (.organization lawCommitteeHistoricId)
  | .constitutionAndLaw => some (.organization constitutionLawCommitteeId)
  | .finance => some (.organization financeCommitteeId)
  | .educationScienceCultureHealth => some (.organization educationCommitteeId)
  | .foreignAffairs => some (.organization foreignAffairsCommitteeId)
  | .overseasChinese => some (.organization overseasChineseCommitteeId)
  | .other => none

@[legal_model, legal_organization_use] def specialtyRefs2018 : OrganizationReferences specialtyMapping2018 :=
  ⟨specialtyRef⟩

@[legal_model, legal_organization_use] def specialtyRefs2004 : OrganizationReferences specialtyMapping2004 :=
  ⟨specialtyRef⟩

/-- 第70条第一款设立句：保留全部类型并包括按需要设立的开放项；
长句映射用于验证原文中“和”的连接，不把未登记委员会当成已存在。 -/
@[legal_model] def establishedCommitteeTypes : CnLaw.LegalModel (List Specialty) :=
  ⟨{ specialtyTypes2018.reading with
      source := constitutionFamily.source .amended2018 70 "1"
        "全国人民代表大会设立民族委员会、宪法和法律委员会、财政经济委员会、教育科学文化卫生委员会、外事委员会、华侨委员会和其他需要设立的专门委员会。" },
    specialtyTypes2018.expected⟩

@[legal_model] def establishedCommitteeTypesMapping : CnLaw.LegalModel.EnumerationMapping establishedCommitteeTypes :=
  { entries := [("民族委员会",[.ethnic]),("宪法和法律委员会",[.constitutionAndLaw]),
    ("财政经济委员会",[.finance]),("教育科学文化卫生委员会",[.educationScienceCultureHealth]),
    ("外事委员会",[.foreignAffairs]),("华侨委员会和其他需要设立的专门委员会",[.overseasChinese,.other])] }

@[legal_model, legal_organization_use] def establishedCommitteeRefs : OrganizationReferences establishedCommitteeTypesMapping :=
  ⟨specialtyRef⟩

@[norm_projection] def establishedCommitteeTypesProjection : CnLaw.LegalModel.EnumerationProjection establishedCommitteeTypes :=
  { relation := .authority, actor := "全国人民代表大会",
    prerequisites := [], decode := fun text => do
      let names ← text.dropPrefix? "设立"
      CnLaw.LegalModel.decodeCoveredClauses "、" establishedCommitteeTypesMapping.decode names.toString, auditModelOmissions := true }

@[legal_model] def committeeEstablishingAuthority : CnLaw.LegalModel
    (List (CnLaw.Semantics.Shared.ActionVocabulary.Action × OrgId)) :=
  ⟨establishedCommitteeTypes.reading,[(.establish,npcOrgId)]⟩

@[legal_model] def committeeEstablishingAuthorityMapping : CnLaw.LegalModel.EnumerationMapping committeeEstablishingAuthority :=
  { entries := [("全国人民代表大会设立",[(.establish,npcOrgId)])] }

@[norm_projection] def committeeEstablishingAuthorityProjection : CnLaw.LegalModel.EnumerationProjection committeeEstablishingAuthority :=
  { relation := .authority,
    focus := .subject "设立民族委员会、宪法和法律委员会、财政经济委员会、教育科学文化卫生委员会、外事委员会、华侨委员会和其他需要设立的专门委员会"
    prerequisites := [], decode := fun text => committeeEstablishingAuthorityMapping.decode (text ++ "设立") }

/-- 第70条第一款第二句独立规定闭会期间的领导关系；
各专门委员会并不因闭会成为常委会的独立职权主体。 -/
@[legal_model] def recessCommitteeLeadership : CnLaw.LegalModel
    (List (CnLaw.Semantics.Shared.ActionVocabulary.Action × OrgId)) :=
  ⟨{ specialCommitteeLeadershipBinding.reading with
      source := constitutionFamily.source .amended2018 70 "1"
        "在全国人民代表大会闭会期间，各专门委员会受全国人民代表大会常务委员会的领导。"
      conclusion := "闭会期间专门委员会受常委会领导。" },
    [(CnLaw.Semantics.Shared.ActionVocabulary.Action.lead,npcscOrgId)].filter
      (fun p => recessLeadership p.2 .established == .established)⟩

@[legal_model] def recessCommitteeLeadershipMapping : CnLaw.LegalModel.EnumerationMapping recessCommitteeLeadership :=
  { entries := [("受全国人民代表大会常务委员会的领导",[(.lead,npcscOrgId)])] }

@[norm_projection] def recessCommitteeLeadershipProjection : CnLaw.LegalModel.EnumerationProjection recessCommitteeLeadership :=
  { relation := .procedure, actor := "各专门委员会"
    prerequisites := ["在全国人民代表大会闭会期间"], decode := recessCommitteeLeadershipMapping.decode }

@[legal_model] def recessCommitteeSubjects : CnLaw.LegalModel (List Specialty) :=
  ⟨recessCommitteeLeadership.reading,specialtyTypes2018.expected⟩

@[legal_model] def recessCommitteeSubjectsMapping : CnLaw.LegalModel.EnumerationMapping recessCommitteeSubjects :=
  { entries := [("各专门委员会",[.ethnic,.constitutionAndLaw,.finance,.educationScienceCultureHealth,.foreignAffairs,.overseasChinese,.other])] }

@[norm_projection] def recessCommitteeSubjectsProjection : CnLaw.LegalModel.EnumerationProjection recessCommitteeSubjects :=
  { relation := .procedure, focus := .subject "受全国人民代表大会常务委员会的领导"
    prerequisites := ["在全国人民代表大会闭会期间"], decode := recessCommitteeSubjectsMapping.decode }

@[legal_model, legal_non_action] inductive RecessCondition where
  | congressNotInSession deriving DecidableEq, Repr

@[legal_model] def recessCommitteeCondition : CnLaw.LegalModel (List RecessCondition) :=
  ⟨recessCommitteeLeadership.reading,[.congressNotInSession]⟩

@[legal_model] def recessCommitteeConditionMapping : CnLaw.LegalModel.EnumerationMapping recessCommitteeCondition :=
  { entries := [("在全国人民代表大会闭会期间",[.congressNotInSession])] }

@[norm_projection] def recessCommitteeConditionProjection : CnLaw.LegalModel.EnumerationProjection recessCommitteeCondition :=
  { relation := .procedure, actor := "各专门委员会"
    prerequisites := ["在全国人民代表大会闭会期间"], decode := fun text => do
      guard (text == "受全国人民代表大会常务委员会的领导")
      recessCommitteeConditionMapping.decode "在全国人民代表大会闭会期间" }

/-! ## 第70条第2款：研究、审议及拟订议案 -/

/-- 研究、审议、拟订是第70条第二款的三项独立动作，不证明通过议案的权限。 -/
@[legal_model, legal_action] inductive ProposalTask where | research | deliberate | draft deriving DecidableEq, Repr

/-- underLeadership 表示第70条所定全国人大及其常委会的领导关系，不能据此推定需要两份签署。
related 和 underLeadership 只核实议案相关性及法定领导关系，不把人大和常委会的共同领导解释为两份逐案授权。 -/
@[legal_model] def committeeProposalTask (_ : ProposalTask) (related underLeadership : FactStatus) :=
  related.and underLeadership


@[legal_model] def committeeProposalModelBinding :=
  CnLaw.LegalModel.mk
    { source := (constitutionFamily.source .amended2018 (.ordinary 70) "2" "各专门委员会在全国人民代表大会和全国人民代表大会常务委员会领导下，研究、审议和拟订有关议案。"), methods := [.literal]
      conclusion := "专门委员会在领导关系下研究、审议和拟订有关议案。"
      scopeNote := "有关事项与领导关系须核实，不推定两份签署。" }
    ((committeeProposalTask))

@[legal_model] def proposalTasks : CnLaw.LegalModel (List ProposalTask) :=
  CnLaw.LegalModel.mk committeeProposalModelBinding.reading [.research,.deliberate,.draft]

@[legal_model] def proposalTaskMapping : CnLaw.LegalModel.EnumerationMapping proposalTasks :=
  { entries := [("研究",[.research]), ("审议",[.deliberate]), ("拟订",[.draft])] }


/-- 三项议案任务分别保留，范围为有关议案，不把研究审议等同最终通过。 -/
@[legal_model] def proposalWorkMapping : CnLaw.LegalModel.EnumerationMapping proposalTasks :=
  { entries := [("研究、审议和拟订有关议案",[.research,.deliberate,.draft])] }

@[norm_projection] def proposalWorkProjection : CnLaw.LegalModel.EnumerationProjection proposalTasks :=
  { relation := .duty, actor := "各专门委员会",
    prerequisites := ["在全国人民代表大会和全国人民代表大会常务委员会领导下"],
    decode := proposalWorkMapping.decode, auditModelOmissions := true }

@[legal_model] def proposalCommitteeSubjects : CnLaw.LegalModel (List Specialty) :=
  ⟨committeeProposalModelBinding.reading,specialtyTypes2018.expected⟩

@[legal_model] def proposalCommitteeSubjectsMapping : CnLaw.LegalModel.EnumerationMapping proposalCommitteeSubjects :=
  { entries := [("各专门委员会",[.ethnic,.constitutionAndLaw,.finance,.educationScienceCultureHealth,.foreignAffairs,.overseasChinese,.other])] }

@[norm_projection] def proposalCommitteeSubjectsProjection : CnLaw.LegalModel.EnumerationProjection proposalCommitteeSubjects :=
  { relation := .duty, focus := .subject "研究、审议和拟订有关议案"
    prerequisites := ["在全国人民代表大会和全国人民代表大会常务委员会领导下"],
    decode := proposalCommitteeSubjectsMapping.decode }

@[legal_model] def proposalCommitteeLeaders : CnLaw.LegalModel (List OrgId) :=
  ⟨committeeProposalModelBinding.reading,[npcOrgId,npcscOrgId]⟩

@[legal_model] def proposalCommitteeLeadersMapping : CnLaw.LegalModel.EnumerationMapping proposalCommitteeLeaders :=
  { entries := [("在全国人民代表大会和全国人民代表大会常务委员会领导下",[npcOrgId,npcscOrgId])] }

@[norm_projection] def proposalCommitteeLeadersProjection : CnLaw.LegalModel.EnumerationProjection proposalCommitteeLeaders :=
  { relation := .duty, actor := "各专门委员会"
    prerequisites := ["在全国人民代表大会和全国人民代表大会常务委员会领导下"],
    decode := fun text => do
      guard (text == "研究、审议和拟订有关议案")
      proposalCommitteeLeadersMapping.decode "在全国人民代表大会和全国人民代表大会常务委员会领导下"
    auditModelOmissions := true }

/-! ## 第71条第1款：特定问题调查及决议 -/

/-- 人大或常委会是可能组织者，还必须证明机关认为必要且对象为特定问题；不直接从调查请求推出必要性。 -/
@[legal_model] def mayOrganizeInquiry (actor : OrgId) (deemsNecessary specificQuestion : FactStatus) :=
  FactStatus.all [.ofBool (actor == npcOrgId || actor == npcscOrgId), deemsNecessary, specificQuestion]

/-- 第71条第1款作相应决议须对应具体调查报告；不由组织调查直接推出决议已成立。 -/
@[legal_model] def inquiryResolution (actor : OrgId) (onThisCommissionReport corresponding : FactStatus) :=
  FactStatus.all [.ofBool (actor == npcOrgId || actor == npcscOrgId), onThisCommissionReport, corresponding]


@[legal_model] def inquiryModelBinding :=
  CnLaw.LegalModel.mk
    { source := (constitutionFamily.source .amended2018 (.ordinary 71) "1" "全国人民代表大会和全国人民代表大会常务委员会认为必要的时候，可以组织关于特定问题的调查委员会，并且根据调查委员会的报告，作出相应的决议。"), methods := [.literal]
      conclusion := "全国人大或常委会在认为必要时组织特定问题调查委员会，并据其报告作相应决议。"
      scopeNote := "必要、特定问题、报告及相应性均须核实。" }
    (((mayOrganizeInquiry, inquiryResolution)))

/-! ## 第71条第2款：必要材料供给义务 -/

/-- 第71条明列相关国家机关、社会团体、公民；other 用于类别反例，不因调查存在而自动负担材料义务。 -/
@[legal_model, legal_non_action] inductive Supplier where | stateOrgan | socialGroup | citizen | other deriving DecidableEq, Repr

/-- 第71条第2款限定主体、调查事实及必要材料，所有前提均须与该委员会相对应。 -/
@[legal_model] def owesMaterial (supplier : Supplier) (investigating related necessary forThisCommission : FactStatus) :=
  FactStatus.all [.ofBool (supplier != .other), investigating, related, necessary, forThisCommission]


@[legal_model] def inquiryMaterialsModelBinding :=
  CnLaw.LegalModel.mk
    { source := (constitutionFamily.source .amended2018 (.ordinary 71) "2" "调查委员会进行调查的时候，一切有关的国家机关、社会团体和公民都有义务向它提供必要的材料。"), methods := [.literal]
      conclusion := "有关国家机关、社会团体和公民有义务向调查委员会供给必要材料。"
      scopeNote := "须确认调查、关联性、必要性及具体委员会。" }
    ((owesMaterial))

/- 范围外比较标签，不属于第71条明列有关主体。 -/
attribute [legal_auxiliary "不是本条明列提供材料义务主体"] Supplier.other

@[legal_model] def materialSuppliers : CnLaw.LegalModel (List Supplier) :=
  CnLaw.LegalModel.mk inquiryMaterialsModelBinding.reading [.stateOrgan,.socialGroup,.citizen]

@[legal_model] def materialSupplierMapping : CnLaw.LegalModel.EnumerationMapping materialSuppliers :=
  { entries := [("国家机关",[.stateOrgan]), ("社会团体",[.socialGroup]), ("公民",[.citizen])] }


/-- 本条复用既有宪法社会团体类别；有关性及材料义务仍由本条判断。 -/
@[legal_model, legal_organization_use] def materialSupplierRefs : OrganizationReferences materialSupplierMapping :=
  ⟨fun
    | .socialGroup => some (.organizationType IndependentPowers.socialGroupType)
    | _ => none⟩

/-- 第71条的调查委员会依特定问题组织，不能给所有调查委员会预设同一个具名机关身份。 -/
@[legal_model] def investigationCommitteeType : OrgType := ⟨"prc.npc.investigation_committee"⟩

@[legal_model] def investigationCommitteeClass : CnLaw.LegalModel OrgType :=
  ⟨{ source := constitutionFamily.source .amended2018 71 "1" "全国人民代表大会和全国人民代表大会常务委员会认为必要的时候，可以组织关于特定问题的调查委员会，并且根据调查委员会的报告，作出相应的决议。"
     methods := [.literal]
     conclusion := "调查委员会是关于特定问题组织的委员会。"
     scopeNote := "是否组织、调查事项、具体委员会，均另有事实依据。" }, investigationCommitteeType⟩

@[legal_model, legal_organization] def investigationCommitteeNames : IdentityNames investigationCommitteeClass :=
  ⟨["调查委员会"], by decide, by decide, by decide, false, []⟩

/-! ## 共享动作概念的本条解释适配
只提供该法律语境下的动作词义成分，不改变主体、对象、程序及外部事实条件。 -/

@[legal_model] def officerTaskConcepts : CnLaw.LegalModel (OfficerTask → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk committeeOfficersModelBinding.reading
    (fun
      | .preside => [.preside]
      | .convene => [.convene]
      | .assist => [.assist])

@[legal_model] def committeeReportingConcepts : CnLaw.LegalModel (Accountability → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk committeeAccountabilityModelBinding.reading
    (fun
      | .beResponsible => [.beResponsible]
      | .reportWork => [.report])

@[legal_model] def proposalTaskConcepts : CnLaw.LegalModel (ProposalTask → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk committeeProposalModelBinding.reading
    (fun
      | .research => [.research]
      | .deliberate => [.deliberate]
      | .draft => [.draft])


/-! ## 第68条及第71条：既有机关职权的独立实际原文对照 -/
open CnLaw.LegalModel CnLaw.Semantics.Shared.ActionVocabulary

/-- 主持与召集的共同主体是委员长，协助义务另列。 -/
@[legal_model] def chairTasks : CnLaw.LegalModel (List Action) :=
  ⟨{ source := constitutionFamily.source .amended2018 68 "1" "全国人民代表大会常务委员会委员长主持全国人民代表大会常务委员会的工作，召集全国人民代表大会常务委员会会议。"
     methods := [.literal],conclusion := "委员长主持常委会的工作并召集会议。"
     scopeNote := "不认定某次会议已经合法召集。" },
     ([OfficerTask.preside,.convene].filter (officerTask .chair)).flatMap officerTaskConcepts.expected⟩

@[legal_model] def chairTaskMapping : EnumerationMapping chairTasks :=
  { entries := [("全国人民代表大会常务委员会委员长主持全国人民代表大会常务委员会的工作",[.preside]),("召集全国人民代表大会常务委员会会议",[.convene])] }

@[norm_projection] def chairTaskProjection : EnumerationProjection chairTasks :=
  { relation := .authority,actor := "全国人民代表大会常务委员会委员长",prerequisites := []
    decode := fun text => decodeCoveredClauses "，" chairTaskMapping.decode ("全国人民代表大会常务委员会委员长" ++ text),auditModelOmissions := true }

@[legal_model] def assistantOffices : CnLaw.LegalModel (List Office) :=
  ⟨{ source := constitutionFamily.source .amended2018 68 "1" "副委员长、秘书长协助委员长工作。"
     methods := [.literal],conclusion := "副委员长及秘书长协助委员长工作。"
     scopeNote := "不把协助解释为主持或召集。" },
     committeeOfficeTypeModel.expected.filter (fun o => officerTask o .assist)⟩

@[legal_model] def assistantOfficeMapping : EnumerationMapping assistantOffices :=
  { entries := [("副委员长、秘书长协助委员长工作",[.viceChair,.secretaryGeneral])] }

@[norm_projection] def assistantOfficeProjection : EnumerationProjection assistantOffices :=
  { relation := .duty,focus := .subject "协助委员长工作",prerequisites := []
    decode := fun text => assistantOfficeMapping.decode (text ++ "协助委员长工作"),auditModelOmissions := true }

/-- 第二款同时规定组成和处理重要日常工作的职责。仅明列成员，不能推出委员长会议已成立。 -/
@[norm_projection] def chairMeetingCompositionProjection : EnumerationProjection chairMeetingBinding :=
  { relation := .procedure,focus := .subject "组成委员长会议，处理全国人民代表大会常务委员会的重要日常工作",
    prerequisites := [],decode := decodeCoveredClauses "、" chairMeetingMapping.decode,auditModelOmissions := true }

@[legal_model] def chairMeetingActions : CnLaw.LegalModel (List Action) :=
  ⟨chairMeetingWorkModelBinding.reading,
    [.organize] ++ if chairMeetingWork .established .established == .established then [.manage] else []⟩

@[legal_model] def chairMeetingActionMapping : EnumerationMapping chairMeetingActions :=
  { entries := [("组成委员长会议",[.organize]),("处理全国人民代表大会常务委员会的重要日常工作",[.manage])] }

@[norm_projection] def chairMeetingActionProjection : EnumerationProjection chairMeetingActions :=
  { relation := .procedure,actor := "委员长、副委员长、秘书长",prerequisites := []
    decode := decodeCoveredClauses "，" chairMeetingActionMapping.decode,auditModelOmissions := true }

/-- 组织调查委员会与依据其报告作决议不是同一动作；报告的实际存在与相应性由具体事实支持。 -/
@[legal_model] def inquiryActions : CnLaw.LegalModel (List Action) :=
  ⟨inquiryModelBinding.reading,
    (if mayOrganizeInquiry npcOrgId .established .established == .established then [.organize] else []) ++
    (if inquiryResolution npcOrgId .established .established == .established then [.decide] else [])⟩

@[legal_model] def inquiryActionMapping : EnumerationMapping inquiryActions :=
  { entries := [("全国人民代表大会和全国人民代表大会常务委员会认为必要的时候，可以组织关于特定问题的调查委员会",[.organize]),("并且根据调查委员会的报告，作出相应的决议",[.decide])]
    termsPresent := by simp
    distinctTerms := by simp }

@[norm_projection] def inquiryActionProjection : EnumerationProjection inquiryActions :=
  { relation := .authority,actor := "全国人民代表大会和全国人民代表大会常务委员会",prerequisites := ["认为必要的时候"]
    decode := fun text => do
      let [organize, resolution] := text.splitOn "，并且" | none
      let first ← inquiryActionMapping.decode ("全国人民代表大会和全国人民代表大会常务委员会认为必要的时候，可以" ++ organize)
      let second ← inquiryActionMapping.decode ("并且" ++ resolution)
      return first ++ second,auditModelOmissions := true }

/-- 明列材料供给者及条件；实际抽取以「调查委员会」说明原文代词「它」的指称。 -/
@[norm_projection] def materialSupplierProjection : EnumerationProjection materialSuppliers :=
  { relation := .duty,focus := .subject "有义务向调查委员会提供必要的材料",prerequisites := ["调查委员会进行调查的时候"]
    decode := fun text => do
      let body ← text.dropPrefix? "一切有关的"
      let body := body.toString.replace "和" "、"
      decodeCoveredClauses "、" materialSupplierMapping.decode body
    auditModelOmissions := true }

/-- 材料义务的适用须同时确认调查、有关性、必要性及相对机构。
完整语句的对照并不将这些事实视为实际成立。 -/
@[legal_model] def materialDutyScope : CnLaw.LegalModel (List (Supplier × FactStatus)) :=
  ⟨inquiryMaterialsModelBinding.reading,materialSuppliers.expected.map fun supplier =>
    (supplier,owesMaterial supplier .established .established .established .established)⟩

@[legal_model] def materialDutyScopeMapping : EnumerationMapping materialDutyScope :=
  { entries := [("调查委员会进行调查的时候，一切有关的国家机关、社会团体和公民都有义务向它提供必要的材料",
    [(.stateOrgan,.established),(.socialGroup,.established),(.citizen,.established)])]
    termsPresent := by simp
    distinctTerms := by simp }

@[norm_projection] def materialDutyScopeProjection : EnumerationProjection materialDutyScope :=
  { relation := .duty,focus := .subject "有义务向调查委员会提供必要的材料",prerequisites := ["调查委员会进行调查的时候"]
    decode := fun text => materialDutyScopeMapping.decode ("调查委员会进行调查的时候，" ++ text ++ "都有义务向它提供必要的材料")
    auditModelOmissions := true }

end CnLaw.Semantics.Constitution.CommitteeWork
