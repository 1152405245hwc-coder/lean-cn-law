import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Constitution.GeneralPrinciples.StateOrgans
import CnLaw.Semantics.Shared.ActionVocabulary


/-!
# 历代宪法中的中央机关及具体职能变化

1954年的国防委员会、最高国务会议和中华人民共和国主席；
1975、1978年的中国共产党中央委员会提议及其主席统率职务、人大常委会或其委员长接受使节；
1982年后宪法上的国家主席、中央军事委员会。
检察权在1975年由公安机关行使，1978年明确恢复检察机关并采用上下级监督关系，
1979年修正为领导。2018年增设监察委员会并导致法院、检察院条号顺移。

各版规则依据固定官方正文或已固定修正案的确定性重建文本。
条号不同的独立制宪规则不声称已有正式继受登记；统一查询仅聚合已绑定规则。
本文为抽象法定主体与职能结构，不提供现实行动权限或指令。
-/
namespace CnLaw.Semantics.Constitution.HistoricalCentralInstitutions

open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution (constitutionFamily Edition)
open CnLaw.Semantics.Shared.ActionVocabulary

/-! ## 历史具名机构及会议类别 -/

@[legal_model] def defenseCouncil : OrgId := ⟨"cn-national-defense-council-1954"⟩

@[legal_model] def defenseCouncilIdentity : LegalModel OrgId :=
  ⟨{ source := constitutionFamily.source .enacted1954 42 "1" "中华人民共和国主席统率全国武装力量，担任国防委员会主席。"
     methods := [.literal,.historical]
     conclusion := "1954年宪法明文指称国防委员会。"
     scopeNote := "历史组织指称，不将其全部职权或现实连续性推入其他版别。" }, defenseCouncil⟩

@[legal_model, legal_organization] def defenseCouncilNames : IdentityNames defenseCouncilIdentity :=
  ⟨["国防委员会"], by decide, by decide, by decide, false, []⟩

@[legal_model] def supremeStateConference : OrgType := ⟨"prc.historical.supreme_state_conference"⟩

@[legal_model] def supremeStateConferenceIdentity : LegalModel OrgType :=
  ⟨{ source := constitutionFamily.source .enacted1954 43 "1" "中华人民共和国主席在必要的时候召开最高国务会议，并担任最高国务会议主席。"
     methods := [.literal,.historical]
     conclusion := "1954年宪法明文指称最高国务会议。"
     scopeNote := "历史组织指称，不将其全部职权或现实连续性推入其他版别。" }, supremeStateConference⟩

@[legal_model, legal_organization] def supremeStateConferenceNames : IdentityNames supremeStateConferenceIdentity :=
  ⟨["最高国务会议"], by decide, by decide, by decide, false, []⟩

@[legal_model] def partyCentralCommittee : OrgId := ⟨"cn-cpc-central-committee"⟩

@[legal_model] def partyCentralCommitteeIdentity : LegalModel OrgId :=
  ⟨{ source := constitutionFamily.source .enacted1975 17 "1" "全国人民代表大会的职权是：修改宪法，制定法律，根据中国共产党中央委员会的提议任免国务院总理和国务院的组成人员，批准国民经济计划、国家的预算和决算，以及全国人民代表大会认为应当由它行使的其他职权。"
     methods := [.literal,.historical]
     conclusion := "1975年宪法明文指称中国共产党中央委员会。"
     scopeNote := "历史组织指称，不将其全部职权或现实连续性推入其他版别。" }, partyCentralCommittee⟩

@[legal_model, legal_organization] def partyCentralCommitteeNames : IdentityNames partyCentralCommitteeIdentity :=
  ⟨["中国共产党中央委员会"], by decide, by decide, by decide, false, []⟩

/-! ## 1954年国防委员会的主席职务 -/

@[legal_model] def defenseCouncilChair : LegalModel (OrgId × OrgId) :=
  ⟨{ source := defenseCouncilIdentity.reading.source
     methods := [.literal]
     conclusion := "1954年宪法第42条规定由中华人民共和国主席担任国防委员会主席。"
     scopeNote := "两个组织职位身份不等价；不推定国防委员会在1982年宪法中与中央军委连续或相同。" },
    (presidencyOrgId,defenseCouncil)⟩

/-! ## 各版接受外国使节与武装力量统率／领导的明文主体 -/

/-- 职务主体与集体机关不同；委员长不是常委会全体，党主席不是党中央委员会全体。 -/
@[legal_model, legal_non_action] inductive CentralRole where
  | presidentOffice | partyCentralChair | standingCommittee | standingCommitteeChair | militaryCommission
  deriving DecidableEq, Repr


@[legal_model] def militarySubject1954 : LegalModel (CentralRole) :=
  ⟨{ source := constitutionFamily.source .enacted1954 42 "1" "中华人民共和国主席统率全国武装力量，担任国防委员会主席。"
     methods := [.literal,.historical,.systematic]
     conclusion := "主席统率全国武装力量"
     scopeNote := "只识别明文的统率或领导主体，不将不同法律用语、具体军事行动或个案命令混同。"
     supporting := [] }, .presidentOffice⟩

@[legal_model] def militarySubject1975 : LegalModel (CentralRole) :=
  ⟨{ source := constitutionFamily.source .enacted1975 15 "2" "中国共产党中央委员会主席统率全国武装力量。"
     methods := [.literal,.historical,.systematic]
     conclusion := "由中国共产党中央委员会主席统率武装力量"
     scopeNote := "只识别明文的统率或领导主体，不将不同法律用语、具体军事行动或个案命令混同。"
     supporting := [] }, .partyCentralChair⟩

@[legal_versioned_model] def militarySubjectGroup1978 :=
  LegalModel.Versioned.fromEditions constitutionFamily (fun (value : CentralRole) => value) [
    .retained [.enacted1978,.amended1979,.amended1980] 19 "1" "中华人民共和国武装力量由中国共产党中央委员会主席统率。"
      (fun src => { source := src, methods := [.literal,.historical,.systematic]
                    conclusion := "由中国共产党中央委员会主席统率武装力量"
                    scopeNote := "各版分别核引；只识别明文的统率或领导主体，不将不同法律用语、具体军事行动或个案命令混同。"
                    supporting := [] })
      .partyCentralChair
  ] (namedProjections := [(.enacted1978,"militarySubject1978"),(.amended1979,"militarySubject1979"),(.amended1980,"militarySubject1980")])

@[legal_versioned_model] def militarySubjectGroup1982 :=
  LegalModel.Versioned.fromEditions constitutionFamily (fun (value : CentralRole) => value) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018] 93 "1" "中华人民共和国中央军事委员会领导全国武装力量。"
      (fun src => { source := src, methods := [.literal,.historical,.systematic]
                    conclusion := "该组各版明列中央军事委员会领导全国武装力量。"
                    scopeNote := "各版分别核引，中间版为修正案确定性重建；仅记录法定组织主体，不推断个案命令、其他权力或实际机关存续。" })
      .militaryCommission
  ] (namedProjections := [(.enacted1982,"militarySubject1982"),(.amended1988,"militarySubject1988"),(.amended1993,"militarySubject1993"),(.amended1999,"militarySubject1999"),(.amended2004,"militarySubject2004"),(.amended2018,"militarySubject2018")])

@[legal_auxiliary "仅聚合实际版别规则；不同制宪、条号改变不得冒充已登记条文沿革"]
def militarySubjectRules : List (LegalModel (CentralRole)) :=
  [militarySubject1954] ++ [militarySubject1975] ++ militarySubjectGroup1978.rules ++ militarySubjectGroup1982.rules

@[legal_model] def envoyReceiver1954 : LegalModel (CentralRole) :=
  ⟨{ source := constitutionFamily.source .enacted1954 41 "1" "中华人民共和国主席对外代表中华人民共和国，接受外国使节；根据全国人民代表大会常务委员会的决定，派遣和召回驻外全权代表，批准同外国缔结的条约。"
     methods := [.literal,.historical,.systematic]
     conclusion := "中华人民共和国主席接受外国使节"
     scopeNote := "仅核对接受外国使节的明文主体；不由此推定国家代表的其他职权或具体行为成立。"
     supporting := [] }, .presidentOffice⟩

@[legal_model] def envoyReceiver1975 : LegalModel (CentralRole) :=
  ⟨{ source := constitutionFamily.source .enacted1975 18 "1" "全国人民代表大会常务委员会是全国人民代表大会的常设机关。它的职权是：召集全国人民代表大会会议，解释法律，制定法令，派遣和召回驻外全权代表，接受外国使节，批准和废除同外国缔结的条约，以及全国人民代表大会授予的其他职权。"
     methods := [.literal,.historical,.systematic]
     conclusion := "全国人大常委会接受外国使节"
     scopeNote := "仅核对接受外国使节的明文主体；不由此推定国家代表的其他职权或具体行为成立。"
     supporting := [] }, .standingCommittee⟩

@[legal_versioned_model] def envoyReceiverGroup1978 :=
  LegalModel.Versioned.fromEditions constitutionFamily (fun (value : CentralRole) => value) [
    .retained [.enacted1978,.amended1979,.amended1980] 26 "1" "全国人民代表大会常务委员会委员长主持全国人民代表大会常务委员会的工作；接受外国使节；根据全国人民代表大会或者全国人民代表大会常务委员会的决定，公布法律和法令，派遣和召回驻外全权代表，批准同外国缔结的条约，授予国家的荣誉称号。"
      (fun src => { source := src, methods := [.literal,.historical,.systematic]
                    conclusion := "全国人大常委会委员长接受外国使节"
                    scopeNote := "各版分别核引；仅核对接受外国使节的明文主体；不由此推定国家代表的其他职权或具体行为成立。"
                    supporting := [] })
      .standingCommitteeChair
  ] (namedProjections := [(.enacted1978,"envoyReceiver1978"),(.amended1979,"envoyReceiver1979"),(.amended1980,"envoyReceiver1980")])

@[legal_versioned_model] def envoyReceiverGroup1982 :=
  LegalModel.Versioned.fromEditions constitutionFamily (fun (value : CentralRole) => value) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999] 81 "1" "中华人民共和国主席代表中华人民共和国，接受外国使节；根据全国人民代表大会常务委员会的决定，派遣和召回驻外全权代表，批准和废除同外国缔结的条约和重要协定。"
      (fun src => { source := src, methods := [.literal,.historical,.systematic]
                    conclusion := "中华人民共和国主席接受外国使节"
                    scopeNote := "各版分别核引；仅核对接受外国使节的明文主体；不由此推定国家代表的其他职权或具体行为成立。"
                    supporting := [] })
      .presidentOffice,
    .retained [.amended2004,.amended2018] 81 "1" "中华人民共和国主席代表中华人民共和国，进行国事活动，接受外国使节；根据全国人民代表大会常务委员会的决定，派遣和召回驻外全权代表，批准和废除同外国缔结的条约和重要协定。"
      (fun src => { source := src, methods := [.literal,.historical,.systematic]
                    conclusion := "中华人民共和国主席接受外国使节"
                    scopeNote := "各版分别核引；仅核对接受外国使节的明文主体；不由此推定国家代表的其他职权或具体行为成立。"
                    supporting := [] })
      .presidentOffice
  ] (namedProjections := [(.enacted1982,"envoyReceiver1982"),(.amended1988,"envoyReceiver1988"),(.amended1993,"envoyReceiver1993"),(.amended1999,"envoyReceiver1999"),(.amended2004,"envoyReceiver2004"),(.amended2018,"envoyReceiver2018")])

@[legal_auxiliary "仅聚合实际版别规则；不同制宪、条号改变不得冒充已登记条文沿革"]
def envoyReceiverRules : List (LegalModel (CentralRole)) :=
  [envoyReceiver1954] ++ [envoyReceiver1975] ++ envoyReceiverGroup1978.rules ++ envoyReceiverGroup1982.rules

@[legal_model] def presidentRole : LegalModel (List CentralRole) :=
  ⟨militarySubject1954.reading,[.presidentOffice]⟩

@[legal_model] def presidentRoleMapping : LegalModel.EnumerationMapping presidentRole :=
  { entries := [("中华人民共和国主席",[.presidentOffice])] }

@[legal_model, legal_organization_use] def presidentRoleReference : OrganizationReferences presidentRoleMapping :=
  ⟨fun | .presidentOffice => some (.organization presidencyOrgId) | _ => none⟩

@[legal_model] def partyChairRole : LegalModel (List CentralRole) :=
  ⟨militarySubject1975.reading,[.partyCentralChair]⟩

@[legal_model] def partyChairRoleMapping : LegalModel.EnumerationMapping partyChairRole :=
  { entries := [("中国共产党中央委员会主席",[.partyCentralChair])] }

@[legal_model] def standingRole : LegalModel (List CentralRole) :=
  ⟨envoyReceiver1975.reading,[.standingCommittee]⟩

@[legal_model] def standingRoleMapping : LegalModel.EnumerationMapping standingRole :=
  { entries := [("全国人民代表大会常务委员会",[.standingCommittee])] }

@[legal_model, legal_organization_use] def standingRoleReference : OrganizationReferences standingRoleMapping :=
  ⟨fun | .standingCommittee => some (.organization npcscOrgId) | _ => none⟩

@[legal_model] def standingChairRole : LegalModel (List CentralRole) :=
  ⟨envoyReceiver1978.reading,[.standingCommitteeChair]⟩

@[legal_model] def standingChairRoleMapping : LegalModel.EnumerationMapping standingChairRole :=
  { entries := [("全国人民代表大会常务委员会委员长",[.standingCommitteeChair])] }

@[legal_model] def militaryRole : LegalModel (List CentralRole) :=
  ⟨militarySubject1982.reading,[.militaryCommission]⟩

@[legal_model] def militaryRoleMapping : LegalModel.EnumerationMapping militaryRole :=
  { entries := [("中华人民共和国中央军事委员会",[.militaryCommission])] }

@[legal_model, legal_organization_use] def militaryRoleReference : OrganizationReferences militaryRoleMapping :=
  ⟨fun | .militaryCommission => some (.organization centralMilitaryCommissionOrgId) | _ => none⟩

/-! ## 历版总理人选的提议／提名来源

提议与提名分开建模；此处核查起始机关及行为形式，不把提名或提议等同最终任免。
-/

@[legal_model] def premierInput1954 : LegalModel (OrgRef × Action) :=
  ⟨{ source := constitutionFamily.source .enacted1954 27 "1.5" "（五）根据中华人民共和国主席的提名，决定国务院总理的人选，根据国务院总理的提名，决定国务院组成人员的人选；"
     methods := [.literal,.historical,.systematic]
     conclusion := "由中华人民共和国主席提名"
     scopeNote := "只核总理人选的提议或提名机关；具体决定及任免程序按该版宪法及外部事实另核。"
     supporting := [] }, (.organization presidencyOrgId,.nominate)⟩

@[legal_model] def premierInput1975 : LegalModel (OrgRef × Action) :=
  ⟨{ source := constitutionFamily.source .enacted1975 17 "1" "全国人民代表大会的职权是：修改宪法，制定法律，根据中国共产党中央委员会的提议任免国务院总理和国务院的组成人员，批准国民经济计划、国家的预算和决算，以及全国人民代表大会认为应当由它行使的其他职权。"
     methods := [.literal,.historical,.systematic]
     conclusion := "由中国共产党中央委员会提议；提议由共享提交概念表示"
     scopeNote := "只核总理人选的提议或提名机关；具体决定及任免程序按该版宪法及外部事实另核。"
     supporting := [] }, (.organization partyCentralCommittee,.submit)⟩

@[legal_versioned_model] def premierInputGroup1978 :=
  LegalModel.Versioned.fromEditions constitutionFamily (fun (value : OrgRef × Action) => value) [
    .retained [.enacted1978,.amended1979,.amended1980] 22 "1.4" "（四）根据中国共产党中央委员会的提议，决定国务院总理的人选；"
      (fun src => { source := src, methods := [.literal,.historical,.systematic]
                    conclusion := "由中国共产党中央委员会提议；提议由共享提交概念表示"
                    scopeNote := "各版分别核引；只核总理人选的提议或提名机关；具体决定及任免程序按该版宪法及外部事实另核。"
                    supporting := [] })
      (.organization partyCentralCommittee,.submit)
  ] (namedProjections := [(.enacted1978,"premierInput1978"),(.amended1979,"premierInput1979"),(.amended1980,"premierInput1980")])

@[legal_versioned_model] def premierInputGroup1982 :=
  LegalModel.Versioned.fromEditions constitutionFamily (fun (value : OrgRef × Action) => value) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018] 62 "1.5" "（五）根据中华人民共和国主席的提名，决定国务院总理的人选；根据国务院总理的提名，决定国务院副总理、国务委员、各部部长、各委员会主任、审计长、秘书长的人选；"
      (fun src => { source := src, methods := [.literal,.historical,.systematic]
                    conclusion := "由中华人民共和国主席提名"
                    scopeNote := "各版分别核引；只核总理人选的提议或提名机关；具体决定及任免程序按该版宪法及外部事实另核。"
                    supporting := [] })
      (.organization presidencyOrgId,.nominate)
  ] (namedProjections := [(.enacted1982,"premierInput1982"),(.amended1988,"premierInput1988"),(.amended1993,"premierInput1993"),(.amended1999,"premierInput1999"),(.amended2004,"premierInput2004"),(.amended2018,"premierInput2018")])

@[legal_auxiliary "仅聚合实际版别规则；不同制宪、条号改变不得冒充已登记条文沿革"]
def premierInputRules : List (LegalModel (OrgRef × Action)) :=
  [premierInput1954] ++ [premierInput1975] ++ premierInputGroup1978.rules ++ premierInputGroup1982.rules

/-! ## 历版检察机关设置与上下级关系 -/

/-- 明文规定的行使检察权的机关类别、上级关系及国家级检察机关的来源。
none 表示本组来源未建立对应关系，不推断历史机构实际状态。 -/
@[legal_model] structure ProcuratorialArrangement where
  holder : OrgRef
  upperRelation : Option OrgRelationKind
  nationalInstitution : Option OrgId

@[legal_model] def procuratorial1954 : LegalModel (ProcuratorialArrangement) :=
  ⟨{ source := constitutionFamily.source .enacted1954 81 "2" "地方各级人民检察院和专门人民检察院在上级人民检察院的领导下，并且一律在最高人民检察院的统一领导下，进行工作。"
     methods := [.literal,.historical,.systematic]
     conclusion := "最高检在本版的领导关系及检察机构类别明确"
     scopeNote := "仅检察职权主体和上下级关系；1975年明文转由公安机关行使检察职权，不以现代两高模式覆盖。"
     supporting := [⟨constitutionFamily.source .enacted1954 81 "1" "中华人民共和国最高人民检察院对于国务院所属各部门、地方各级国家机关、国家机关工作人员和公民是否遵守法律，行使检察权。地方各级人民检察院和专门人民检察院，依照法律规定的范围行使检察权。",.relatedProvision,"同版相关原文。 "⟩] }, ⟨.organizationType peopleProcuratorateType,some .superiorOf,some supremeProcuratorateOrgId⟩⟩

@[legal_model] def procuratorial1975 : LegalModel (ProcuratorialArrangement) :=
  ⟨{ source := constitutionFamily.source .enacted1975 25 "2" "检察机关的职权由各级公安机关行使。"
     methods := [.literal,.historical,.systematic]
     conclusion := "各级公安机关行使检察机关的职权"
     scopeNote := "仅检察职权主体和上下级关系；1975年明文转由公安机关行使检察职权，不以现代两高模式覆盖。"
     supporting := [] }, ⟨.organizationType publicSecurityType,none,none⟩⟩

@[legal_versioned_model] def procuratorialGroup1978 :=
  LegalModel.Versioned.fromEditions constitutionFamily (fun (value : ProcuratorialArrangement) => value) [
    .at .enacted1978 43 "2" "最高人民检察院监督地方各级人民检察院和专门人民检察院的检察工作，上级人民检察院监督下级人民检察院的检察工作。"
      (fun src => { source := src, methods := [.literal,.historical,.systematic]
                    conclusion := "最高检监督地方各级及专门检察院工作"
                    scopeNote := "固定整合文本；仅检察职权主体和上下级关系；1975年明文转由公安机关行使检察职权，不以现代两高模式覆盖。"
                    supporting := [⟨constitutionFamily.source .enacted1978 43 "1" "最高人民检察院对于国务院所属各部门、地方各级国家机关、国家机关工作人员和公民是否遵守宪法和法律，行使检察权。地方各级人民检察院和专门人民检察院，依照法律规定的范围行使检察权。人民检察院的组织由法律规定。",.relatedProvision,"同版相关原文。 "⟩] })
      ⟨.organizationType peopleProcuratorateType,some .supervises,some supremeProcuratorateOrgId⟩,
    .retained [.amended1979,.amended1980] 43 "2" "最高人民检察院领导地方各级人民检察院和专门人民检察院的工作，上级人民检察院领导下级人民检察院的工作。"
      (fun src => { source := src, methods := [.literal,.historical,.systematic]
                    conclusion := "最高检在本版的领导关系及检察机构类别明确"
                    scopeNote := "各版分别核引；仅检察职权主体和上下级关系；1975年明文转由公安机关行使检察职权，不以现代两高模式覆盖。"
                    supporting := [⟨src.atPosition 43 "1" "最高人民检察院对于国务院所属各部门、地方各级国家机关、国家机关工作人员和公民是否遵守宪法和法律，行使检察权。地方各级人民检察院和专门人民检察院，依照法律规定的范围行使检察权。人民检察院的组织由法律规定。",.relatedProvision,"同版相关原文。 "⟩] })
      ⟨.organizationType peopleProcuratorateType,some .superiorOf,some supremeProcuratorateOrgId⟩
  ] (namedProjections := [(.enacted1978,"procuratorial1978"),(.amended1979,"procuratorial1979"),(.amended1980,"procuratorial1980")])

@[legal_versioned_model] def procuratorialGroup1982 :=
  LegalModel.Versioned.fromEditions constitutionFamily (fun (value : ProcuratorialArrangement) => value) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004] 132 "2" "最高人民检察院领导地方各级人民检察院和专门人民检察院的工作，上级人民检察院领导下级人民检察院的工作。"
      (fun src => { source := src, methods := [.literal,.historical,.systematic]
                    conclusion := "最高检在本版的领导关系及检察机构类别明确"
                    scopeNote := "各版分别核引；仅检察职权主体和上下级关系；1975年明文转由公安机关行使检察职权，不以现代两高模式覆盖。"
                    supporting := [⟨src.atPosition 130 "1" "中华人民共和国设立最高人民检察院、地方各级人民检察院和军事检察院等专门人民检察院。",.relatedProvision,"同版相关原文。 "⟩] })
      ⟨.organizationType peopleProcuratorateType,some .superiorOf,some supremeProcuratorateOrgId⟩
  ] (namedProjections := [(.enacted1982,"procuratorial1982"),(.amended1988,"procuratorial1988"),(.amended1993,"procuratorial1993"),(.amended1999,"procuratorial1999"),(.amended2004,"procuratorial2004")])

@[legal_model] def procuratorial2018 : LegalModel (ProcuratorialArrangement) :=
  ⟨{ source := constitutionFamily.source .amended2018 137 "2" "最高人民检察院领导地方各级人民检察院和专门人民检察院的工作，上级人民检察院领导下级人民检察院的工作。"
     methods := [.literal,.historical,.systematic]
     conclusion := "最高检在本版的领导关系及检察机构类别明确"
     scopeNote := "仅检察职权主体和上下级关系；1975年明文转由公安机关行使检察职权，不以现代两高模式覆盖。"
     supporting := [⟨constitutionFamily.source .amended2018 135 "1" "中华人民共和国设立最高人民检察院、地方各级人民检察院和军事检察院等专门人民检察院。",.relatedProvision,"同版相关原文。 "⟩] }, ⟨.organizationType peopleProcuratorateType,some .superiorOf,some supremeProcuratorateOrgId⟩⟩

@[legal_auxiliary "仅聚合实际版别规则；不同制宪、条号改变不得冒充已登记条文沿革"]
def procuratorialRules : List (LegalModel (ProcuratorialArrangement)) :=
  [procuratorial1954] ++ [procuratorial1975] ++ procuratorialGroup1978.rules ++ procuratorialGroup1982.rules ++ [procuratorial2018]

/-! ## 跨版查询和实质边界 -/

@[legal_auxiliary "从各实际版别绑定规则查询，不设置默认现行结果"]
def militarySubjectAt? (edition : Edition) := LegalModel.expectedAtEdition? constitutionFamily militarySubjectRules edition

@[legal_auxiliary "从各实际版别绑定规则查询"]
def envoyReceiverAt? (edition : Edition) := LegalModel.expectedAtEdition? constitutionFamily envoyReceiverRules edition

@[legal_auxiliary "从各实际版别绑定规则查询"]
def premierInputAt? (edition : Edition) := LegalModel.expectedAtEdition? constitutionFamily premierInputRules edition

@[legal_auxiliary "从各实际版别绑定规则查询"]
def procuratorialAt? (edition : Edition) := LegalModel.expectedAtEdition? constitutionFamily procuratorialRules edition

example : militarySubjectAt? .enacted1954 = some .presidentOffice := by decide
example : militarySubjectAt? .enacted1975 = some .partyCentralChair := by decide
example : militarySubjectAt? .amended2018 = some .militaryCommission := by decide
example : envoyReceiverAt? .enacted1975 = some .standingCommittee := by decide
example : envoyReceiverAt? .enacted1978 = some .standingCommitteeChair := by decide
example : envoyReceiverAt? .enacted1982 = some .presidentOffice := by decide
example : premierInputAt? .enacted1975 = some (.organization partyCentralCommittee,.submit) := by decide
example : premierInputAt? .amended2018 = some (.organization presidencyOrgId,.nominate) := by decide
example : (procuratorialAt? .enacted1975).map (·.holder) = some (.organizationType publicSecurityType) := by decide
example : (procuratorialAt? .enacted1978).bind (·.upperRelation) = some .supervises := by decide
example : (procuratorialAt? .amended1979).bind (·.upperRelation) = some .superiorOf := by decide

@[norm_projection] def historicalCentralIdentities : LegalModel.HistoricalQuotationProjection :=
  LegalModel.HistoricalQuotationProjection.ofModels [defenseCouncilIdentity, partyCentralCommitteeIdentity]

@[norm_projection] def historicalConferenceText : LegalModel.HistoricalQuotationProjection :=
  LegalModel.HistoricalQuotationProjection.ofModels [supremeStateConferenceIdentity]

@[norm_projection] def militaryHistoricalTexts : LegalModel.HistoricalQuotationProjection := LegalModel.HistoricalQuotationProjection.ofModels militarySubjectRules
@[norm_projection] def envoyHistoricalTexts : LegalModel.HistoricalQuotationProjection := LegalModel.HistoricalQuotationProjection.ofModels envoyReceiverRules
@[norm_projection] def premierHistoricalTexts : LegalModel.HistoricalQuotationProjection := LegalModel.HistoricalQuotationProjection.ofModels premierInputRules
@[norm_projection] def procuratorialHistoricalTexts : LegalModel.HistoricalQuotationProjection := LegalModel.HistoricalQuotationProjection.ofModels procuratorialRules

end CnLaw.Semantics.Constitution.HistoricalCentralInstitutions
