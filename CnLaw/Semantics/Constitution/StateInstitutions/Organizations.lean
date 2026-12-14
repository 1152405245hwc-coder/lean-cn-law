import CnLaw.Semantics.Constitution.Editions
import CnLaw.Kernel.OrganizationIdentity
import CnLaw.Semantics.Constitutional.Organization.Authority

/-!
# 宪法中的具名中央机关身份（第57、85、91、93、123—140条的具名中央机关及国家机关类别）

本文件只统一原文指称的稳定组织身份。原有机关键值仍复用既有组织档案，不重复创建。条文规定的组织地位、具体职权、
程序和历史版别的适用仍由各专题分别解释。中文简称没有原文证据时不猜测。
-/
namespace CnLaw.Semantics.OrganizationAuthority

open CnLaw CnLaw.Organization CnLaw.Semantics.Constitution

/-! ## 第57条：全国人民代表大会 -/

@[legal_model] def npcIdentity : LegalModel OrgId :=
  ⟨{ source := constitutionFamily.source .amended2018 (.ordinary 57) "1" "中华人民共和国全国人民代表大会是最高国家权力机关。它的常设机关是全国人民代表大会常务委员会。"
     methods := [.literal]
     conclusion := "全国人民代表大会是本条中明示的具名中央机关。"
     scopeNote := "只识别机关及其原文名称；不从名称或机关地位推断具体权限。" }, npcOrgId⟩

@[legal_model, legal_organization] def npcNames : IdentityNames npcIdentity :=
  ⟨["中华人民共和国全国人民代表大会","全国人民代表大会"], by decide, by decide, by decide, true, []⟩

/-! ## 第57条：全国人民代表大会常务委员会 -/

@[legal_model] def npcscIdentity : LegalModel OrgId :=
  ⟨{ source := constitutionFamily.source .amended2018 (.ordinary 57) "1" "中华人民共和国全国人民代表大会是最高国家权力机关。它的常设机关是全国人民代表大会常务委员会。"
     methods := [.literal]
     conclusion := "全国人民代表大会常务委员会是本条中明示的具名中央机关。"
     scopeNote := "只识别机关及其原文名称；不从名称或机关地位推断具体权限。" }, npcscOrgId⟩

@[legal_model, legal_organization] def npcscNames : IdentityNames npcscIdentity :=
  ⟨["全国人民代表大会常务委员会"], by decide, by decide, by decide, false, []⟩

/-! ## 第85条：国务院 -/

@[legal_model] def stateCouncilIdentity : LegalModel OrgId :=
  ⟨{ source := constitutionFamily.source .amended2018 (.ordinary 85) "1" "中华人民共和国国务院，即中央人民政府，是最高国家权力机关的执行机关，是最高国家行政机关。"
     methods := [.literal]
     conclusion := "国务院是本条中明示的具名中央机关。"
     scopeNote := "只识别机关及其原文名称；不从名称或机关地位推断具体权限。" }, stateCouncilOrgId⟩

@[legal_model, legal_organization] def stateCouncilNames : IdentityNames stateCouncilIdentity :=
  ⟨["中华人民共和国国务院","国务院","中央人民政府"], by decide, by decide, by decide, true, []⟩

/-! ## 第93条：中央军事委员会 -/

/-- 稳定身份不等于某个具体日期或事项上已经具备行权资格。 -/
@[legal_model] def centralMilitaryCommissionOrgId : OrgId := ⟨"cn-cmc"⟩

@[legal_model] def centralMilitaryCommissionIdentity : LegalModel OrgId :=
  ⟨{ source := constitutionFamily.source .amended2018 (.ordinary 93) "1" "中华人民共和国中央军事委员会领导全国武装力量。"
     methods := [.literal]
     conclusion := "中央军事委员会是本条中明示的具名中央机关。"
     scopeNote := "只识别机关及其原文名称；不从名称或机关地位推断具体权限。" }, centralMilitaryCommissionOrgId⟩

@[legal_model, legal_organization] def centralMilitaryCommissionNames : IdentityNames centralMilitaryCommissionIdentity :=
  ⟨["中华人民共和国中央军事委员会","中央军事委员会"], by decide, by decide, by decide, true, []⟩

/-! ## 第124条：国家监察委员会 -/

/-- 稳定身份不等于某个具体日期或事项上已经具备行权资格。 -/
@[legal_model] def nationalSupervisionCommissionOrgId : OrgId := ⟨"cn-nsc"⟩

@[legal_model] def nationalSupervisionCommissionIdentity : LegalModel OrgId :=
  ⟨{ source := constitutionFamily.source .amended2018 125 "1" "中华人民共和国国家监察委员会是最高监察机关。"
     methods := [.literal]
     conclusion := "国家监察委员会是本条中明示的具名中央机关。"
     scopeNote := "只识别机关及其原文名称；不从名称或机关地位推断具体权限。"
     supporting := [⟨constitutionFamily.source .amended2018 124 "1" "中华人民共和国设立国家监察委员会和地方各级监察委员会。",.relatedProvision,"国家监察委员会的宪法设立依据。"⟩] }, nationalSupervisionCommissionOrgId⟩

@[legal_model, legal_organization] def nationalSupervisionCommissionNames : IdentityNames nationalSupervisionCommissionIdentity :=
  ⟨["中华人民共和国国家监察委员会","国家监察委员会"], by decide, by decide, by decide, true, []⟩

/-! ## 第129条：最高人民法院 -/

/-- 稳定身份不等于某个具体日期或事项上已经具备行权资格。 -/
@[legal_model] def supremeCourtOrgId : OrgId := ⟨"cn-spc"⟩

@[legal_model] def supremeCourtIdentity : LegalModel OrgId :=
  ⟨{ source := constitutionFamily.source .amended2018 (.ordinary 132) "1" "最高人民法院是最高审判机关。"
     methods := [.literal]
     conclusion := "最高人民法院是本条中明示的具名中央机关。"
     scopeNote := "只识别机关及其原文名称；不从名称或机关地位推断具体权限。"
     supporting := [⟨constitutionFamily.source .amended2018 (.ordinary 129) "1" "中华人民共和国设立最高人民法院、地方各级人民法院和军事法院等专门人民法院。",.relatedProvision,"该机关的宪法设立依据。"⟩] }, supremeCourtOrgId⟩

@[legal_model, legal_organization] def supremeCourtNames : IdentityNames supremeCourtIdentity :=
  ⟨["最高人民法院"], by decide, by decide, by decide, true, []⟩

/-! ## 第135条：最高人民检察院 -/

/-- 稳定身份不等于某个具体日期或事项上已经具备行权资格。 -/
@[legal_model] def supremeProcuratorateOrgId : OrgId := ⟨"cn-spp"⟩

@[legal_model] def supremeProcuratorateIdentity : LegalModel OrgId :=
  ⟨{ source := constitutionFamily.source .amended2018 (.ordinary 137) "1" "最高人民检察院是最高检察机关。"
     methods := [.literal]
     conclusion := "最高人民检察院是本条中明示的具名中央机关。"
     scopeNote := "只识别机关及其原文名称；不从名称或机关地位推断具体权限。"
     supporting := [⟨constitutionFamily.source .amended2018 (.ordinary 135) "1" "中华人民共和国设立最高人民检察院、地方各级人民检察院和军事检察院等专门人民检察院。",.relatedProvision,"该机关的宪法设立依据。"⟩] }, supremeProcuratorateOrgId⟩

@[legal_model, legal_organization] def supremeProcuratorateNames : IdentityNames supremeProcuratorateIdentity :=
  ⟨["最高人民检察院"], by decide, by decide, by decide, true, []⟩

/-! ## 第129、135条：地方审判、检察机关类别（不是一个具名机关） -/

@[legal_model] def localCourtType : OrgType := ⟨"prc.local_people_court"⟩

@[legal_model] def localCourtIdentity : LegalModel OrgType :=
  ⟨{ source := constitutionFamily.source .amended2018 (.ordinary 129) "1" "中华人民共和国设立最高人民法院、地方各级人民法院和军事法院等专门人民法院。"
     methods := [.literal]
     conclusion := "地方各级人民法院为一类机关，而非全国某一具名法院。"
     scopeNote := "实际法院身份及级别需要个案证据。" }, localCourtType⟩

@[legal_model, legal_organization] def localCourtNames : IdentityNames localCourtIdentity :=
  ⟨["地方各级人民法院"], by decide, by decide, by decide, false, []⟩

@[legal_model] def localProcuratorateType : OrgType := ⟨"prc.local_people_procuratorate"⟩

@[legal_model] def localProcuratorateIdentity : LegalModel OrgType :=
  ⟨{ source := constitutionFamily.source .amended2018 (.ordinary 135) "1" "中华人民共和国设立最高人民检察院、地方各级人民检察院和军事检察院等专门人民检察院。"
     methods := [.literal]
     conclusion := "地方各级人民检察院为一类机关，而非全国某一具名检察院。"
     scopeNote := "实际检察院身份及级别需要个案证据。" }, localProcuratorateType⟩

@[legal_model, legal_organization] def localProcuratorateNames : IdentityNames localProcuratorateIdentity :=
  ⟨["地方各级人民检察院"], by decide, by decide, by decide, false, []⟩

/-! ## 第79条：中华人民共和国主席的宪法职位机关

主席的机关身份不同于实际自然人，也不把副主席协助、委托及继任规则
自动当作一个平行国家机关的独立权力。具体职位与任期见 Presidency 专题。
-/

@[legal_model] def presidencyOrgId : OrgId := ⟨"cn-presidency"⟩

@[legal_model] def presidencyIdentity : LegalModel OrgId :=
  ⟨{ source := constitutionFamily.source .amended2018 79 "1" "中华人民共和国主席、副主席由全国人民代表大会选举。"
     methods := [.literal,.systematic]
     conclusion := "中华人民共和国主席作为宪法中的职位机关，由全国人大选举产生。"
     scopeNote := "机关标识与担任职务的自然人、总统式独立权限及副主席的具体职务区别开。" }, presidencyOrgId⟩

@[legal_model, legal_organization] def presidencyNames : IdentityNames presidencyIdentity :=
  ⟨["中华人民共和国主席"], by decide, by decide, by decide, false, []⟩

/-! ## 国家机关的法律类别（第85、91、123—140条）

类别仅表达宪法上的组织指称，不把一类所有机构当成某个具名机关。
“等专门人民法院/检察院”保留明列军事机构及开放的专门机构类别；
不由此虚构其他具体法院或检察院。具体组织、地域及职权依相应法律另核。
-/

/-- 第85条的国家行政机关类别；实际成员和机关身份须依法取得证据。 -/
@[legal_model] def stateAdministrativeType : OrgType := ⟨"prc.state_administrative_organ"⟩

@[legal_model] def stateAdministrativeClass : LegalModel OrgType :=
  ⟨{ source := constitutionFamily.source .amended2018 85 "1" "中华人民共和国国务院，即中央人民政府，是最高国家权力机关的执行机关，是最高国家行政机关。"
     methods := [.literal]
     conclusion := "国家行政机关为本条明示的法定机关类别。"
     scopeNote := "类别不是个案组织身份或任一具体权力的证明。" }, stateAdministrativeType⟩

@[legal_model, legal_organization] def stateAdministrativeNames : IdentityNames stateAdministrativeClass :=
  ⟨["国家行政机关"], by decide, by decide, by decide, false, []⟩

/-- 第123条的监察机关类别；实际成员和机关身份须依法取得证据。 -/
@[legal_model] def supervisionType : OrgType := ⟨"prc.supervision_organ"⟩

@[legal_model] def supervisionClass : LegalModel OrgType :=
  ⟨{ source := constitutionFamily.source .amended2018 123 "1" "中华人民共和国各级监察委员会是国家的监察机关。"
     methods := [.literal]
     conclusion := "监察机关为本条明示的法定机关类别。"
     scopeNote := "类别不是个案组织身份或任一具体权力的证明。" }, supervisionType⟩

@[legal_model, legal_organization] def supervisionNames : IdentityNames supervisionClass :=
  ⟨["中华人民共和国各级监察委员会","各级监察委员会","监察机关"], by decide, by decide, by decide, true, []⟩

/-- 第124条的地方各级监察委员会类别；实际成员和机关身份须依法取得证据。 -/
@[legal_model] def localSupervisionType : OrgType := ⟨"prc.local_supervision_commission"⟩

@[legal_model] def localSupervisionClass : LegalModel OrgType :=
  ⟨{ source := constitutionFamily.source .amended2018 124 "1" "中华人民共和国设立国家监察委员会和地方各级监察委员会。"
     methods := [.literal]
     conclusion := "地方各级监察委员会为本条明示的法定机关类别。"
     scopeNote := "类别不是个案组织身份或任一具体权力的证明。" }, localSupervisionType⟩

@[legal_model, legal_organization] def localSupervisionNames : IdentityNames localSupervisionClass :=
  ⟨["地方各级监察委员会"], by decide, by decide, by decide, false, []⟩

/-- 第128条的人民法院类别；实际成员和机关身份须依法取得证据。 -/
@[legal_model] def peopleCourtType : OrgType := ⟨"prc.people_court"⟩

@[legal_model] def peopleCourtClass : LegalModel OrgType :=
  ⟨{ source := constitutionFamily.source .amended2018 128 "1" "中华人民共和国人民法院是国家的审判机关。"
     methods := [.literal]
     conclusion := "人民法院为本条明示的法定机关类别。"
     scopeNote := "类别不是个案组织身份或任一具体权力的证明。" }, peopleCourtType⟩

@[legal_model, legal_organization] def peopleCourtNames : IdentityNames peopleCourtClass :=
  ⟨["中华人民共和国人民法院","人民法院","审判机关"], by decide, by decide, by decide, true, []⟩

/-- 第129条的专门人民法院类别；实际成员和机关身份须依法取得证据。 -/
@[legal_model] def specialCourtType : OrgType := ⟨"prc.special_people_court"⟩

@[legal_model] def specialCourtClass : LegalModel OrgType :=
  ⟨{ source := constitutionFamily.source .amended2018 129 "1" "中华人民共和国设立最高人民法院、地方各级人民法院和军事法院等专门人民法院。"
     methods := [.literal]
     conclusion := "专门人民法院为本条明示的法定机关类别。"
     scopeNote := "类别不是个案组织身份或任一具体权力的证明。" }, specialCourtType⟩

@[legal_model, legal_organization] def specialCourtNames : IdentityNames specialCourtClass :=
  ⟨["专门人民法院"], by decide, by decide, by decide, false, []⟩

/-- 第129条的军事法院类别；实际成员和机关身份须依法取得证据。 -/
@[legal_model] def militaryCourtType : OrgType := ⟨"prc.military_court"⟩

@[legal_model] def militaryCourtClass : LegalModel OrgType :=
  ⟨{ source := constitutionFamily.source .amended2018 129 "1" "中华人民共和国设立最高人民法院、地方各级人民法院和军事法院等专门人民法院。"
     methods := [.literal]
     conclusion := "军事法院为本条明示的法定机关类别。"
     scopeNote := "类别不是个案组织身份或任一具体权力的证明。" }, militaryCourtType⟩

@[legal_model, legal_organization] def militaryCourtNames : IdentityNames militaryCourtClass :=
  ⟨["军事法院"], by decide, by decide, by decide, false, []⟩

/-- 第134条的人民检察院类别；实际成员和机关身份须依法取得证据。 -/
@[legal_model] def peopleProcuratorateType : OrgType := ⟨"prc.people_procuratorate"⟩

@[legal_model] def peopleProcuratorateClass : LegalModel OrgType :=
  ⟨{ source := constitutionFamily.source .amended2018 134 "1" "中华人民共和国人民检察院是国家的法律监督机关。"
     methods := [.literal]
     conclusion := "人民检察院为本条明示的法定机关类别。"
     scopeNote := "类别不是个案组织身份或任一具体权力的证明。"
     supporting := [⟨constitutionFamily.source .amended2018 127 "2" "监察机关办理职务违法和职务犯罪案件，应当与审判机关、检察机关、执法部门互相配合，互相制约。",.relatedProvision,"同章的检察机关法律称谓。"⟩] }, peopleProcuratorateType⟩

@[legal_model, legal_organization] def peopleProcuratorateNames : IdentityNames peopleProcuratorateClass :=
  ⟨["中华人民共和国人民检察院","人民检察院","检察机关"], by decide, by decide, by decide, true, []⟩

/-- 第135条的专门人民检察院类别；实际成员和机关身份须依法取得证据。 -/
@[legal_model] def specialProcuratorateType : OrgType := ⟨"prc.special_people_procuratorate"⟩

@[legal_model] def specialProcuratorateClass : LegalModel OrgType :=
  ⟨{ source := constitutionFamily.source .amended2018 135 "1" "中华人民共和国设立最高人民检察院、地方各级人民检察院和军事检察院等专门人民检察院。"
     methods := [.literal]
     conclusion := "专门人民检察院为本条明示的法定机关类别。"
     scopeNote := "类别不是个案组织身份或任一具体权力的证明。" }, specialProcuratorateType⟩

@[legal_model, legal_organization] def specialProcuratorateNames : IdentityNames specialProcuratorateClass :=
  ⟨["专门人民检察院"], by decide, by decide, by decide, false, []⟩

/-- 第135条的军事检察院类别；实际成员和机关身份须依法取得证据。 -/
@[legal_model] def militaryProcuratorateType : OrgType := ⟨"prc.military_procuratorate"⟩

@[legal_model] def militaryProcuratorateClass : LegalModel OrgType :=
  ⟨{ source := constitutionFamily.source .amended2018 135 "1" "中华人民共和国设立最高人民检察院、地方各级人民检察院和军事检察院等专门人民检察院。"
     methods := [.literal]
     conclusion := "军事检察院为本条明示的法定机关类别。"
     scopeNote := "类别不是个案组织身份或任一具体权力的证明。" }, militaryProcuratorateType⟩

@[legal_model, legal_organization] def militaryProcuratorateNames : IdentityNames militaryProcuratorateClass :=
  ⟨["军事检察院"], by decide, by decide, by decide, false, []⟩

/-- 第140条的公安机关类别；实际成员和机关身份须依法取得证据。 -/
@[legal_model] def publicSecurityType : OrgType := ⟨"prc.public_security_organ"⟩

@[legal_model] def publicSecurityClass : LegalModel OrgType :=
  ⟨{ source := constitutionFamily.source .amended2018 140 "1" "人民法院、人民检察院和公安机关办理刑事案件，应当分工负责，互相配合，互相制约，以保证准确有效地执行法律。"
     methods := [.literal]
     conclusion := "公安机关为本条明示的法定机关类别。"
     scopeNote := "类别不是个案组织身份或任一具体权力的证明。" }, publicSecurityType⟩

@[legal_model, legal_organization] def publicSecurityNames : IdentityNames publicSecurityClass :=
  ⟨["公安机关"], by decide, by decide, by decide, false, []⟩

/-- 第127条的执法部门类别；实际成员和机关身份须依法取得证据。 -/
@[legal_model] def lawEnforcementType : OrgType := ⟨"prc.law_enforcement_department"⟩

@[legal_model] def lawEnforcementClass : LegalModel OrgType :=
  ⟨{ source := constitutionFamily.source .amended2018 127 "2" "监察机关办理职务违法和职务犯罪案件，应当与审判机关、检察机关、执法部门互相配合，互相制约。"
     methods := [.literal]
     conclusion := "执法部门为本条明示的法定机关类别。"
     scopeNote := "类别不是个案组织身份或任一具体权力的证明。" }, lawEnforcementType⟩

@[legal_model, legal_organization] def lawEnforcementNames : IdentityNames lawEnforcementClass :=
  ⟨["执法部门"], by decide, by decide, by decide, false, []⟩

/-- 第91条的审计机关类别；实际成员和机关身份须依法取得证据。 -/
@[legal_model] def nationalAuditType : OrgType := ⟨"prc.central_audit_organ"⟩

@[legal_model] def nationalAuditClass : LegalModel OrgType :=
  ⟨{ source := constitutionFamily.source .amended2018 91 "1" "国务院设立审计机关，对国务院各部门和地方各级政府的财政收支，对国家的财政金融机构和企业事业组织的财务收支，进行审计监督。"
     methods := [.literal]
     conclusion := "审计机关为本条明示的法定机关类别。"
     scopeNote := "类别不是个案组织身份或任一具体权力的证明。" }, nationalAuditType⟩

@[legal_model, legal_organization] def nationalAuditNames : IdentityNames nationalAuditClass :=
  ⟨["审计机关"], by decide, by decide, by decide, false, []⟩
/-! ## 第67条第12、13项：法院、检察院内部委员会

本条只明示委员会委员的任免，具体组织及职权另依人民法院组织法、人民检察院组织法。
-/

@[legal_model] def judicialCommitteeType : OrgType := ⟨"prc.judicial_committee"⟩

@[legal_model] def judicialCommitteeClass : LegalModel OrgType :=
  ⟨{ source := constitutionFamily.source .amended2018 67 "1.12" "（十二）根据最高人民法院院长的提请，任免最高人民法院副院长、审判员、审判委员会委员和军事法院院长；"
     methods := [.literal]
     conclusion := "本项所称审判委员会委员属于相应组织的职务。"
     scopeNote := "只识别本项所涉组织类别，不由任免条文推定其完整组织或职权。" }, judicialCommitteeType⟩

@[legal_model, legal_organization] def judicialCommitteeNames : IdentityNames judicialCommitteeClass :=
  ⟨["审判委员会"], by decide, by decide, by decide, false, []⟩

@[legal_model] def procuratorialCommitteeType : OrgType := ⟨"prc.procuratorial_committee"⟩

@[legal_model] def procuratorialCommitteeClass : LegalModel OrgType :=
  ⟨{ source := constitutionFamily.source .amended2018 67 "1.13" "（十三）根据最高人民检察院检察长的提请，任免最高人民检察院副检察长、检察员、检察委员会委员和军事检察院检察长，并且批准省、自治区、直辖市的人民检察院检察长的任免；"
     methods := [.literal]
     conclusion := "本项所称检察委员会委员属于相应组织的职务。"
     scopeNote := "只识别本项所涉组织类别，不由任免条文推定其完整组织或职权。" }, procuratorialCommitteeType⟩

@[legal_model, legal_organization] def procuratorialCommitteeNames : IdentityNames procuratorialCommitteeClass :=
  ⟨["检察委员会"], by decide, by decide, by decide, false, []⟩
-- 同一机关的法定全称和原文明示别称相同，但相邻机关不因此相同。
example : stateCouncilNames.decode "中央人民政府" = some stateCouncilOrgId := by decide
example : npcNames.decode "全国人民代表大会常务委员会" = none := by decide
example : npcOrgId ≠ npcscOrgId := by decide
example : supremeCourtNames.decode "最高人民检察院" = none := by decide

/-! ## 第123、128、134条：国家监察、审判与法律监督机关的法定性质

名称映射仅识别主体；以下分别检验实际 Norm 记录中的性质谓词。
检察条的结构抽取省略定义系词“是”，由 definition 关系明确，
不将省略系词当作省略法律监督性质。
-/

@[legal_model] def supervisionNature : LegalModel (List OrgType) :=
  ⟨supervisionClass.reading,[supervisionType]⟩

@[legal_model] def supervisionNatureMapping : LegalModel.EnumerationMapping supervisionNature :=
  { entries := [("是国家的监察机关",[supervisionType])] }

@[norm_projection] def supervisionNatureProjection : LegalModel.EnumerationProjection supervisionNature :=
  { relation := .composition, actor := "中华人民共和国各级监察委员会"
    prerequisites := [], decode := supervisionNatureMapping.decode }


@[legal_model] def courtNature : LegalModel (List OrgType) :=
  ⟨peopleCourtClass.reading,[peopleCourtType]⟩

@[legal_model] def courtNatureMapping : LegalModel.EnumerationMapping courtNature :=
  { entries := [("是国家的审判机关",[peopleCourtType])] }

@[norm_projection] def courtNatureProjection : LegalModel.EnumerationProjection courtNature :=
  { relation := .composition, actor := "中华人民共和国人民法院"
    prerequisites := [], decode := courtNatureMapping.decode }


@[legal_model] def procuratorNature : LegalModel (List OrgType) :=
  ⟨peopleProcuratorateClass.reading,[peopleProcuratorateType]⟩

@[legal_model] def procuratorNatureMapping : LegalModel.EnumerationMapping procuratorNature :=
  { entries := [("是国家的法律监督机关",[peopleProcuratorateType])] }

@[norm_projection] def procuratorNatureProjection : LegalModel.EnumerationProjection procuratorNature :=
  { relation := .composition, actor := "中华人民共和国人民检察院"
    prerequisites := [], decode := fun text => procuratorNatureMapping.decode (if text.startsWith "是" then text else "是" ++ text) }

end CnLaw.Semantics.OrganizationAuthority
