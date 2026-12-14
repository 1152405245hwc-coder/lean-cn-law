import CnLaw.Semantics.Constitution.Editions
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Personnel
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.StandingCommitteeTerm
import CnLaw.Semantics.Shared.NumericBounds
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 形式化范围：中华人民共和国宪法第85—88条（1982、2004、2018年正文核对）
- 第85条国务院身份；第86条组成及负责制。
- 第87条届期与连续任职限制；第88条协助、常务会议构成及总理召集主持。
2018年各模型绑定独立法源；历史正文回归不代替相应版本Norm。具体任职、人数和会议事实另核。

## 组成、负责制与会议范围
第85条确定国务院的中央政府身份；第86条组成职务及总理、部门负责制为不同判断。
第87条的届期相等与个人连续任职上限分开；总理、副总理、国务委员适用明示两届限制，其余职务不据此添加限制。
第88条副总理和国务委员协助总理，常委会议组成与整个国务院组成不同。总理召集主持国务院常务会议和全体会议。
回归以审计长属于国务院但不属于常务会议、部长不属于明列协助职务和总理三届超限等具体反例区分集合与义务。
1982/2004/2018正文相同或相应原文已有核对，历史结构化抽取未据此自动审核。
-/
namespace CnLaw.Semantics.Constitution.StateCouncil

open Personnel (Office)
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 第85条：国务院身份

国务院即中央人民政府的身份和名称映射由
`CnLaw.Semantics.Constitution.StateInstitutions.Organizations` 的
`stateCouncilIdentity`、`stateCouncilNames` 统一声明。此处直接复用，不再登记第二个身份模型。
-/

/-- 国务院的三个宪法属性分别对应身份、最高国家权力机关的执行关系
及最高行政机关地位，不能由行政地位推定执行关系或反之。 -/
@[legal_model, legal_non_action] inductive CouncilStatus where
  | centralGovernment (actor : CnLaw.Organization.OrgId)
  | executiveOf (principal : CnLaw.Organization.OrgId)
  | highestAdministration (actor : CnLaw.Organization.OrgId)
  deriving DecidableEq, Repr

@[legal_model] def councilStatus : LegalModel (List CouncilStatus) :=
  ⟨stateCouncilIdentity.reading,
   [.centralGovernment stateCouncilOrgId,.executiveOf npcOrgId,.highestAdministration stateCouncilOrgId]⟩

@[legal_model] def councilStatusMapping : LegalModel.EnumerationMapping councilStatus :=
  { entries := [("即中央人民政府",[.centralGovernment stateCouncilOrgId]),
    ("是最高国家权力机关的执行机关",[.executiveOf npcOrgId]),
    ("是最高国家行政机关",[.highestAdministration stateCouncilOrgId])] }

@[legal_model] def councilStatusRef : CouncilStatus → Option CnLaw.Organization.OrgRef
  | .centralGovernment id | .highestAdministration id | .executiveOf id => some (.organization id)

@[legal_model, legal_organization_use] def councilStatusRefs :
    CnLaw.Organization.OrganizationReferences councilStatusMapping := ⟨councilStatusRef⟩

@[norm_projection] def councilStatusProjection : LegalModel.EnumerationProjection councilStatus :=
  { relation := .composition
    actor := "中华人民共和国国务院", prerequisites := []
    decode := LegalModel.decodeCoveredClauses "，" councilStatusMapping.decode,
    auditModelOmissions := true }

/-! ## 第86条第一至八款：国务院组成 -/


/-- 第86条七类组成职务，以类型列表保留明列范围，不把数量和实际任职身份编码为名单。 -/
@[legal_model] def councilOffices : List Office :=
  [.premier, .vicePremier, .stateCouncillor, .minister, .commissionDirector, .auditorGeneral, .secretaryGeneral]


/-- 此处七段原文只用于本项；在同一解释中声明，不另建七个顶层名字。 -/
@[legal_model] def councilCompositionBinding : LegalModel (List Office) :=
  ⟨{ source := (constitutionFamily.source .amended2018 (.ordinary 86) "1" "国务院由下列人员组成："), methods := [.literal]
     conclusion := "国务院组成由七类明列职务构成；若干人不指定人数。"
     scopeNote := "Office 是跨机关职务的建模全集，本条只限定国务院七类。"
     supporting := [
       ⟨(constitutionFamily.source .amended2018 (.ordinary 86) "2" "总理，"),.relatedProvision,"总理。"⟩,
       ⟨(constitutionFamily.source .amended2018 (.ordinary 86) "3" "副总理若干人，"),.relatedProvision,"副总理。"⟩,
       ⟨(constitutionFamily.source .amended2018 (.ordinary 86) "4" "国务委员若干人，"),.relatedProvision,"国务委员。"⟩,
       ⟨(constitutionFamily.source .amended2018 (.ordinary 86) "5" "各部部长，"),.relatedProvision,"各部部长。"⟩,
       ⟨(constitutionFamily.source .amended2018 (.ordinary 86) "6" "各委员会主任，"),.relatedProvision,"各委员会主任。"⟩,
       ⟨(constitutionFamily.source .amended2018 (.ordinary 86) "7" "审计长，"),.relatedProvision,"审计长。"⟩,
       ⟨(constitutionFamily.source .amended2018 (.ordinary 86) "8" "秘书长。"),.relatedProvision,"秘书长。"⟩]
     externalFacts := ["具体人选是否任职及人数。"] }, councilOffices⟩

@[legal_model] def councilCompositionMapping : CnLaw.LegalModel.EnumerationMapping councilCompositionBinding :=
  { entries := [("总理，",[.premier]), ("副总理若干人",[.vicePremier]), ("国务委员若干人",[.stateCouncillor]),
      ("各部部长",[.minister]), ("各委员会主任",[.commissionDirector]), ("审计长",[.auditorGeneral]), ("秘书长",[.secretaryGeneral])] }


-- 审计长为国务院第86条明列组成人员之一。
example : councilOffices.contains .auditorGeneral = true := by decide
-- 国家主席不在第86条国务院组成名单中。
example : councilOffices.contains .president = false := by decide

/-! ## 第86条第九款：各类机关负责制 -/


@[legal_model, legal_non_action] inductive Body where | council | ministry | commission deriving DecidableEq, Repr

/-- 第86条列举组成后，分别规定国务院、各部、各委员会的负责制。
国务院实行总理负责制，各部、各委员会各自实行部长、主任负责制。不同负责制度不可互相替代。 -/
@[legal_model] def responsibleOffice : Body → Office
  | .council => .premier
  | .ministry => .minister
  | .commission => .commissionDirector


@[legal_model] def councilResponsibilityModelBinding : LegalModel (Body → Office) :=
  ⟨{ source := (constitutionFamily.source .amended2018 (.ordinary 86) "9" "国务院实行总理负责制。各部、各委员会实行部长、主任负责制。"), methods := [.literal]
     conclusion := "国务院、各部、各委员会分别实行总理、部长、主任负责制。"
     scopeNote := "区分机关类别及对应职务；负责制不是一项任意授权。" }, responsibleOffice⟩

@[legal_model] def responsibleBodies : CnLaw.LegalModel (List Body) :=
  CnLaw.LegalModel.mk councilResponsibilityModelBinding.reading [.council,.ministry,.commission]

@[legal_model] def responsibleBodiesMapping : CnLaw.LegalModel.EnumerationMapping responsibleBodies :=
  { entries := [("国务院",[.council]), ("各部",[.ministry]), ("各委员会",[.commission])] }


-- 各部实行部长负责制，与国务院总理负责制不同。
example : responsibleOffice .ministry = .minister := rfl
-- 各委员会实行主任负责制。
example : responsibleOffice .commission = .commissionDirector := rfl

/-- 第86条国务院各部和各委员会的法定组织类别，不是两个具体部委的身份。 -/
@[legal_model] def ministryType : CnLaw.Organization.OrgType := ⟨"prc.sc_ministry"⟩

@[legal_model] def ministryIdentity : LegalModel CnLaw.Organization.OrgType :=
  ⟨{ source := councilResponsibilityModelBinding.reading.source
     methods := [.literal]
     conclusion := "国务院各部是一类机关，实行部长负责制。"
     scopeNote := "具体哪个部、实际职权及成员另核。" }, ministryType⟩

@[legal_model, legal_organization] def ministryNames : CnLaw.Organization.IdentityNames ministryIdentity :=
  ⟨["各部"], by decide, by decide, by decide, false, []⟩

@[legal_model] def commissionType : CnLaw.Organization.OrgType := ⟨"prc.sc_commission"⟩

@[legal_model] def commissionIdentity : LegalModel CnLaw.Organization.OrgType :=
  ⟨{ source := councilResponsibilityModelBinding.reading.source
     methods := [.literal]
     conclusion := "国务院各委员会是一类机关，实行主任负责制。"
     scopeNote := "不将委员会名称自动等同国家监察委员会等其他机关。" }, commissionType⟩

@[legal_model, legal_organization] def commissionNames : CnLaw.Organization.IdentityNames commissionIdentity :=
  ⟨["各委员会"], by decide, by decide, by decide, false, []⟩

/-- 明列的组织负责制引用共同组织标识和法定类别；类别不冒充具名机关。 -/
@[legal_model, legal_organization_use] def responsibilityRefs : CnLaw.Organization.OrganizationReferences responsibleBodiesMapping :=
  ⟨fun
    | .council => some (.organization stateCouncilOrgId)
    | .ministry => some (.organizationType ministryType)
    | .commission => some (.organizationType commissionType)⟩

/-- 第91条国务院各部门的审计对象类别不等于某个具名部委，也不限制为各部、各委员会两类。 -/
@[legal_model] def councilDepartmentType : CnLaw.Organization.OrgType := ⟨"prc.sc_department"⟩

@[legal_model] def councilDepartmentIdentity : LegalModel CnLaw.Organization.OrgType :=
  ⟨{ source := constitutionFamily.source .amended2018 91 "1" "国务院设立审计机关，对国务院各部门和地方各级政府的财政收支，对国家的财政金融机构和企业事业组织的财务收支，进行审计监督。"
     methods := [.literal]
     conclusion := "国务院各部门是本条财政收支审计对象类别之一。"
     scopeNote := "部门的具体身份、职责和是否属于此范围须依法另核。" }, councilDepartmentType⟩

@[legal_model, legal_organization] def councilDepartmentNames : CnLaw.Organization.IdentityNames councilDepartmentIdentity :=
  ⟨["国务院各部门"], by decide, by decide, by decide, false, []⟩

/-! ## 第87条第一款：国务院届期 -/


/-- 复用届期相等的一般判断，由本条的解释关联确定适用机关。 -/
@[legal_model] abbrev sameTerm := StandingCommitteeTerm.sameTerm


@[legal_model] def councilTermModelBinding : LegalModel (Nat → Nat → Bool) :=
  ⟨{ source := (constitutionFamily.source .amended2018 (.ordinary 87) "1" "国务院每届任期同全国人民代表大会每届任期相同。"), methods := [.literal,.systematic]
     conclusion := "国务院每届任期同对应全国人大每届任期相等，不先假定一律实际五年。"
     scopeNote := "届期关系；全国人大通常届期和非常情况延任据第60条另核。"
     supporting := [⟨(constitutionFamily.source .amended2018 (.ordinary 60) "1" "全国人民代表大会每届任期五年。"),.relatedProvision,"全国人大通常届期。"⟩,
       ⟨(constitutionFamily.source .amended2018 (.ordinary 60) "2" "全国人民代表大会任期届满的两个月以前，全国人民代表大会常务委员会必须完成下届全国人民代表大会代表的选举。如果遇到不能进行选举的非常情况，由全国人民代表大会常务委员会以全体组成人员的三分之二以上的多数通过，可以推迟选举，延长本届全国人民代表大会的任期。在非常情况结束后一年内，必须完成下届全国人民代表大会代表的选举。"),.relatedProvision,"非常情况延任条件。"⟩]
     externalFacts := ["对应两机关实际届期。"] }, sameTerm⟩

-- 同一计数口径下国务院与人大的届期长度相等。
example : sameTerm 6 6 = true := rfl
-- 不相等的长度不能通过第87条任期对应判断。
example : sameTerm 5 6 = false := rfl

/-! ## 第87条第二款：连续任职限制 -/


/-- 第87条第二款对三类职务规定连续任职上限，其他职务超出本条判断范围。
第87条明列连续任职限制的三类职务为总理、副总理、国务委员；不是国务院组成职务全集。 -/
@[legal_model] def termLimitedOffices : List Office := [.premier, .vicePremier, .stateCouncillor]

/-- 第87条仅总理、副总理、国务委员有本条明示连续两届限制，其他职务不得据此自动加限。 -/
@[legal_model] def consecutiveTermsAllowed (office : Office) (count : Nat) : Option Bool :=
  if termLimitedOffices.contains office then some (decide (count ≤ 2))
  else none


def consecutiveLimitReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := (constitutionFamily.source .amended2018 (.ordinary 87) "2" "总理、副总理、国务委员连续任职不得超过两届。")
  methods := [.literal]
  conclusion := "总理、副总理、国务委员连续任职至多两届，含第二届。"
  scopeNote := "仅三类明列职务；其他职务未由本款确定，不代表无限制。"
  externalFacts := ["具体职务及实际连续任职届数。"]

@[legal_model] def consecutiveLimitBinding : LegalModel (List Office) :=
  ⟨consecutiveLimitReading, termLimitedOffices⟩

@[legal_model] def consecutiveLimitMapping : CnLaw.LegalModel.EnumerationMapping consecutiveLimitBinding :=
  { entries := [("总理",[.premier]), ("副总理",[.vicePremier]), ("国务委员",[.stateCouncillor])] }


@[legal_model] def councilTermCeilingModelBinding : LegalModel (Office → Nat → Option Bool) :=
  ⟨consecutiveLimitReading, consecutiveTermsAllowed⟩

-- 总理连续三届超过第87条明定的两届上限。
example : consecutiveTermsAllowed .premier 3 = some false := by decide
-- 部长在本款没有相同的明示连续届数上限；none 不是无条件许可。
example : consecutiveTermsAllowed .minister 3 = none := by decide

/-! ## 第88条第一款：协助总理工作 -/


/-- 第88条只明列副总理、国务委员协助总理；其他职位是否依法协助须另有依据。 -/
@[legal_model] def assistingOffices : List Office := [.vicePremier, .stateCouncillor]

/-- 第88条明确副总理和国务委员协助总理工作；协助不等于取得总理全部职权。 -/
@[legal_model] def assistsPremier (office : Office) := assistingOffices.contains office


def premierAssistanceReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := (constitutionFamily.source .amended2018 (.ordinary 88) "1" "副总理、国务委员协助总理工作。")
  methods := [.literal]
  conclusion := "副总理、国务委员协助总理工作；并非全部国务院职务均为本款明列协助者。"
  scopeNote := "第88条第一款明列的协助角色，不把协助当作独立授权。"
  supporting := [⟨(constitutionFamily.source .amended2018 (.ordinary 88) "1" "总理领导国务院的工作。副总理、国务委员协助总理工作。"),.relatedProvision,"总理领导国务院工作的完整上下文。"⟩]

@[legal_model] def assistanceBinding : LegalModel (List Office) :=
  ⟨premierAssistanceReading, assistingOffices⟩

@[legal_model] def assistanceMapping : CnLaw.LegalModel.EnumerationMapping assistanceBinding :=
  { entries := [("副总理",[.vicePremier]), ("国务委员",[.stateCouncillor])] }


@[legal_model] def premierAssistanceModelBinding : LegalModel (Office → Bool) :=
  ⟨premierAssistanceReading, assistsPremier⟩

-- 副总理属于第88条明列协助总理工作的职位。
example : assistsPremier .vicePremier = true := by decide
-- 部长不在本款明列协助职务中，不推定其他法律无协助义务。
example : assistsPremier .minister = false := by decide

/-! ## 第88条第二款：国务院常务会议组成 -/


/-- 第88条常务会议组成的完整职务名单小于第86条国务院组成范围，不能纳入审计长等未明列职务。 -/
@[legal_model] def executiveMeetingOffices : List Office :=
  [.premier, .vicePremier, .stateCouncillor, .secretaryGeneral]


@[legal_model] def executiveCompositionBinding : LegalModel (List Office) :=
  ⟨{ source := (constitutionFamily.source .amended2018 (.ordinary 88) "2" "总理、副总理、国务委员、秘书长组成国务院常务会议。"), methods := [.literal]
     conclusion := "常务会议由总理、副总理、国务委员和秘书长组成。"
     scopeNote := "常务会议的四类职务，不等同国务院全体成员；不推出会议已经举行。" }, executiveMeetingOffices⟩

@[legal_model] def executiveCompositionMapping : CnLaw.LegalModel.EnumerationMapping executiveCompositionBinding :=
  { entries := [("总理",[.premier]), ("副总理",[.vicePremier]), ("国务委员",[.stateCouncillor]), ("秘书长",[.secretaryGeneral])] }


-- 审计长虽为国务院成员，仍不在第88条常务会议成员清单中。
example : executiveMeetingOffices.contains .auditorGeneral = false := by decide

/-! ## 第88条第三款：召集和主持会议 -/


@[legal_model, legal_non_action] inductive Meeting where | executive | plenary deriving DecidableEq, Repr

/-- 第88条第三款规定，总理召集和主持国务院常务会议和全体会议。
总理召集并主持全体会议与常务会议，本函数不核定本次会议是否实际召集或主持。 -/
@[legal_model] def convenesAndPresides (_ : Meeting) : Office := .premier


@[legal_model] def premierPresidingModelBinding : LegalModel (Meeting → Office) :=
  ⟨{ source := (constitutionFamily.source .amended2018 (.ordinary 88) "3" "总理召集和主持国务院常务会议和国务院全体会议。"), methods := [.literal]
     conclusion := "总理召集和主持国务院常务会议及全体会议。"
     scopeNote := "Meeting 表示本款两类会议；实际召集主持情况另核。" }, convenesAndPresides⟩

@[legal_model] def presidedMeetings : CnLaw.LegalModel (List Meeting) :=
  CnLaw.LegalModel.mk premierPresidingModelBinding.reading [.executive,.plenary]

@[legal_model] def presidedMeetingsMapping : CnLaw.LegalModel.EnumerationMapping presidedMeetings :=
  { entries := [("国务院常务会议",[.executive]), ("国务院全体会议",[.plenary])] }


-- 国务院常务会议召集主持者为总理。
example : convenesAndPresides .executive = .premier := rfl
-- 国务院全体会议召集主持者同样为总理。
example : convenesAndPresides .plenary = .premier := rfl

/-! ## 第86—88条：组成、职务制度、届期及会议的实际记录
数量由文义确定的单数职务、未指定人数的若干人、和各部委首长分开。
不把法定的组成和负责制等同于已经任职或可以行使所有职权。 -/
open CnLaw.Semantics.Shared.ActionVocabulary (Action)
open CnLaw.Semantics.ComparisonConditions (Comparison)

@[legal_model, legal_non_action] inductive SeatMultiplicity where
  | one | severalUnspecified | eachDepartmentHead
  deriving DecidableEq

@[legal_model] def councilSeatMultiplicity : Office → Option SeatMultiplicity
  | .premier | .auditorGeneral | .secretaryGeneral => some .one
  | .vicePremier | .stateCouncillor => some .severalUnspecified
  | .minister | .commissionDirector => some .eachDepartmentHead
  | _ => none

@[legal_model] def councilSeatMultiplicityBinding : LegalModel (Office → Option SeatMultiplicity) :=
  ⟨councilCompositionBinding.reading,councilSeatMultiplicity⟩

@[legal_model] def councilSeatQuantities : CnLaw.LegalModel (List (Office × SeatMultiplicity)) :=
  ⟨councilCompositionBinding.reading,councilOffices.filterMap (fun office => (councilSeatMultiplicity office).map (fun mult => (office,mult)))⟩

@[legal_model] def councilSeatQuantitiesMapping : CnLaw.LegalModel.EnumerationMapping councilSeatQuantities :=
  { entries := [("总理",[(.premier,.one)]), ("副总理若干人",[(.vicePremier,.severalUnspecified)]), ("国务委员若干人",[(.stateCouncillor,.severalUnspecified)]), ("各部部长",[(.minister,.eachDepartmentHead)]), ("各委员会主任",[(.commissionDirector,.eachDepartmentHead)]), ("审计长",[(.auditorGeneral,.one)]), ("秘书长",[(.secretaryGeneral,.one)])] }

@[norm_projection] def councilSeatQuantitiesProjection : CnLaw.LegalModel.EnumerationProjection councilSeatQuantities :=
  { relation := .composition, actor := "国务院"
    prerequisites := [], 
    decode := fun text => do
      let tail ← text.dropPrefix? "由"
      let offices ← tail.toString.dropSuffix? "组成"
      LegalModel.decodeCoveredClauses "、" councilSeatQuantitiesMapping.decode offices.toString }

@[legal_model] def councilSeatHeadingMapping : LegalModel.EnumerationMapping councilSeatQuantities :=
  { entries := [("国务院由下列人员组成",[(.premier,.one),(.vicePremier,.severalUnspecified),(.stateCouncillor,.severalUnspecified),(.minister,.eachDepartmentHead),(.commissionDirector,.eachDepartmentHead),(.auditorGeneral,.one),(.secretaryGeneral,.one)])] }

@[legal_model] def councilSeatPremier : CnLaw.LegalModel (List (Office × SeatMultiplicity)) :=
  ⟨{ source := constitutionFamily.source .amended2018 86 "2" "总理，", methods := [.literal]
     conclusion := "本款明确组成职务及其数量读法。"
     scopeNote := "单数、若干和各部门首长分别保留；实际任职人数另核。" },[(.premier,.one)]⟩

@[legal_model] def councilSeatPremierMapping : CnLaw.LegalModel.EnumerationMapping councilSeatPremier :=
  { entries := [("总理",[(.premier,.one)])] }

@[norm_projection] def councilSeatPremierProjection : CnLaw.LegalModel.EnumerationProjection councilSeatPremier :=
  { relation := .composition, actor := "国务院组成人员"
    prerequisites := [], 
    decode := councilSeatPremierMapping.decode }

@[legal_model] def councilSeatVicePremier : CnLaw.LegalModel (List (Office × SeatMultiplicity)) :=
  ⟨{ source := constitutionFamily.source .amended2018 86 "3" "副总理若干人，", methods := [.literal]
     conclusion := "本款明确组成职务及其数量读法。"
     scopeNote := "单数、若干和各部门首长分别保留；实际任职人数另核。" },[(.vicePremier,.severalUnspecified)]⟩

@[legal_model] def councilSeatVicePremierMapping : CnLaw.LegalModel.EnumerationMapping councilSeatVicePremier :=
  { entries := [("副总理若干人",[(.vicePremier,.severalUnspecified)])] }

@[norm_projection] def councilSeatVicePremierProjection : CnLaw.LegalModel.EnumerationProjection councilSeatVicePremier :=
  { relation := .composition, actor := "国务院组成人员"
    prerequisites := [], 
    decode := councilSeatVicePremierMapping.decode }

@[legal_model] def councilSeatStateCouncillor : CnLaw.LegalModel (List (Office × SeatMultiplicity)) :=
  ⟨{ source := constitutionFamily.source .amended2018 86 "4" "国务委员若干人，", methods := [.literal]
     conclusion := "本款明确组成职务及其数量读法。"
     scopeNote := "单数、若干和各部门首长分别保留；实际任职人数另核。" },[(.stateCouncillor,.severalUnspecified)]⟩

@[legal_model] def councilSeatStateCouncillorMapping : CnLaw.LegalModel.EnumerationMapping councilSeatStateCouncillor :=
  { entries := [("国务委员若干人",[(.stateCouncillor,.severalUnspecified)])] }

@[norm_projection] def councilSeatStateCouncillorProjection : CnLaw.LegalModel.EnumerationProjection councilSeatStateCouncillor :=
  { relation := .composition, actor := "国务院组成人员"
    prerequisites := [], 
    decode := councilSeatStateCouncillorMapping.decode }

@[legal_model] def councilSeatMinister : CnLaw.LegalModel (List (Office × SeatMultiplicity)) :=
  ⟨{ source := constitutionFamily.source .amended2018 86 "5" "各部部长，", methods := [.literal]
     conclusion := "本款明确组成职务及其数量读法。"
     scopeNote := "单数、若干和各部门首长分别保留；实际任职人数另核。" },[(.minister,.eachDepartmentHead)]⟩

@[legal_model] def councilSeatMinisterMapping : CnLaw.LegalModel.EnumerationMapping councilSeatMinister :=
  { entries := [("各部部长",[(.minister,.eachDepartmentHead)])] }

@[norm_projection] def councilSeatMinisterProjection : CnLaw.LegalModel.EnumerationProjection councilSeatMinister :=
  { relation := .composition, actor := "国务院组成人员"
    prerequisites := [], 
    decode := councilSeatMinisterMapping.decode }

@[legal_model] def councilSeatCommissionDirector : CnLaw.LegalModel (List (Office × SeatMultiplicity)) :=
  ⟨{ source := constitutionFamily.source .amended2018 86 "6" "各委员会主任，", methods := [.literal]
     conclusion := "本款明确组成职务及其数量读法。"
     scopeNote := "单数、若干和各部门首长分别保留；实际任职人数另核。" },[(.commissionDirector,.eachDepartmentHead)]⟩

@[legal_model] def councilSeatCommissionDirectorMapping : CnLaw.LegalModel.EnumerationMapping councilSeatCommissionDirector :=
  { entries := [("各委员会主任",[(.commissionDirector,.eachDepartmentHead)])] }

@[norm_projection] def councilSeatCommissionDirectorProjection : CnLaw.LegalModel.EnumerationProjection councilSeatCommissionDirector :=
  { relation := .composition, actor := "国务院组成人员"
    prerequisites := [], 
    decode := councilSeatCommissionDirectorMapping.decode }

@[legal_model] def councilSeatAuditorGeneral : CnLaw.LegalModel (List (Office × SeatMultiplicity)) :=
  ⟨{ source := constitutionFamily.source .amended2018 86 "7" "审计长，", methods := [.literal]
     conclusion := "本款明确组成职务及其数量读法。"
     scopeNote := "单数、若干和各部门首长分别保留；实际任职人数另核。" },[(.auditorGeneral,.one)]⟩

@[legal_model] def councilSeatAuditorGeneralMapping : CnLaw.LegalModel.EnumerationMapping councilSeatAuditorGeneral :=
  { entries := [("审计长",[(.auditorGeneral,.one)])] }

@[norm_projection] def councilSeatAuditorGeneralProjection : CnLaw.LegalModel.EnumerationProjection councilSeatAuditorGeneral :=
  { relation := .composition, actor := "国务院组成人员"
    prerequisites := [], 
    decode := councilSeatAuditorGeneralMapping.decode }

@[legal_model] def councilSeatSecretaryGeneral : CnLaw.LegalModel (List (Office × SeatMultiplicity)) :=
  ⟨{ source := constitutionFamily.source .amended2018 86 "8" "秘书长。", methods := [.literal]
     conclusion := "本款明确组成职务及其数量读法。"
     scopeNote := "单数、若干和各部门首长分别保留；实际任职人数另核。" },[(.secretaryGeneral,.one)]⟩

@[legal_model] def councilSeatSecretaryGeneralMapping : CnLaw.LegalModel.EnumerationMapping councilSeatSecretaryGeneral :=
  { entries := [("秘书长",[(.secretaryGeneral,.one)])] }

@[norm_projection] def councilSeatSecretaryGeneralProjection : CnLaw.LegalModel.EnumerationProjection councilSeatSecretaryGeneral :=
  { relation := .composition, actor := "国务院组成人员"
    prerequisites := [], 
    decode := councilSeatSecretaryGeneralMapping.decode }

@[legal_model] def councilResponsiblePairs : CnLaw.LegalModel (List (Body × Office)) :=
  ⟨councilResponsibilityModelBinding.reading,responsibleBodies.expected.map (fun body => (body,responsibleOffice body))⟩

@[legal_model] def councilResponsiblePairsMapping : CnLaw.LegalModel.EnumerationMapping councilResponsiblePairs :=
  { entries := [("国务院实行总理负责制",[(.council,.premier)]), ("各部、各委员会实行部长、主任负责制",[(.ministry,.minister),(.commission,.commissionDirector)])] }

@[norm_projection] def councilResponsiblePairsProjection : CnLaw.LegalModel.EnumerationProjection councilResponsiblePairs :=
  { relation := .other, actor := "国务院"
    prerequisites := [], 
    decode := fun text => LegalModel.decodeCoveredClauses "；" councilResponsiblePairsMapping.decode ("国务院" ++ text) }

@[legal_model, legal_non_action] inductive CouncilStatutoryMatter where
  | organization deriving DecidableEq

/-- 组织法保留不等于具体权力授予；组织法是否适用需查证。 -/
@[legal_model] def councilStatutoryBasis (actor : OrgId) (applicableLaw : FactStatus) : FactStatus :=
  (FactStatus.ofBool (actor == stateCouncilOrgId)).and applicableLaw

@[legal_model] def councilStatutoryBasisBinding : LegalModel (OrgId → FactStatus → FactStatus) :=
  ⟨{ source := constitutionFamily.source .amended2018 86 "10" "国务院的组织由法律规定。"
     methods := [.literal]
     conclusion := "国务院的组织由法律规定。"
     scopeNote := "具体适用法律须另核。" },councilStatutoryBasis⟩

@[legal_model] def councilOrganizationReservation : CnLaw.LegalModel (List (OrgId × CouncilStatutoryMatter)) :=
  ⟨councilStatutoryBasisBinding.reading,[(stateCouncilOrgId,.organization)]⟩

@[legal_model] def councilOrganizationReservationMapping : CnLaw.LegalModel.EnumerationMapping councilOrganizationReservation :=
  { entries := [("国务院的组织由法律规定",[(stateCouncilOrgId,.organization)])] }

@[norm_projection] def councilOrganizationReservationProjection : CnLaw.LegalModel.EnumerationProjection councilOrganizationReservation :=
  { relation := .other, actor := "国务院"
    prerequisites := [], 
    decode := fun text => councilOrganizationReservationMapping.decode ("国务院的" ++ text) }

@[legal_model, legal_non_action] inductive CouncilTermRule where
  | equalCongressTerm | ceiling (c : Comparison) (count : Nat)
      (unit : CnLaw.Semantics.ComparisonConditions.Unit)
  deriving DecidableEq

@[legal_model] def councilTermEquality : CnLaw.LegalModel (List (OrgId × CouncilTermRule)) :=
  ⟨councilTermModelBinding.reading,[(npcOrgId,.equalCongressTerm)]⟩

@[legal_model] def councilTermEqualityMapping : CnLaw.LegalModel.EnumerationMapping councilTermEquality :=
  { entries := [("国务院每届任期同全国人民代表大会每届任期相同",[(npcOrgId,.equalCongressTerm)])] }

@[norm_projection] def councilTermEqualityProjection : CnLaw.LegalModel.EnumerationProjection councilTermEquality :=
  { relation := .other, actor := "国务院"
    prerequisites := [], 
    decode := fun text => councilTermEqualityMapping.decode ("国务院" ++ text) }

@[legal_model] def councilLimitedOfficeSetMapping : CnLaw.LegalModel.EnumerationMapping consecutiveLimitBinding :=
  { entries := [("总理、副总理、国务委员",[.premier,.vicePremier,.stateCouncillor])] }

@[norm_projection] def councilLimitedOfficeSetProjection : CnLaw.LegalModel.EnumerationProjection consecutiveLimitBinding :=
  { relation := .prohibition, focus := .subject "连续任职不得超过两届"
    prerequisites := [], proceduralTiming := some "连续任职", quantityConstraint := some "两届",
    decode := councilLimitedOfficeSetMapping.decode }

@[legal_model] def councilTermCeiling : CnLaw.LegalModel (List CouncilTermRule) :=
  ⟨consecutiveLimitReading,[.ceiling .le 2 .count]⟩

@[legal_model] def councilTermCeilingMapping : CnLaw.LegalModel.EnumerationMapping councilTermCeiling :=
  { entries := [("连续任职不得超过两届",[.ceiling .le 2 .count])] }

@[norm_projection] def councilTermCeilingProjection : CnLaw.LegalModel.EnumerationProjection councilTermCeiling :=
  { relation := .prohibition, actor := "总理、副总理、国务委员"
    prerequisites := [], proceduralTiming := some "连续任职", quantityConstraint := some "两届",
    decode := councilTermCeilingMapping.decode }

@[legal_model] def premierLeadership : CnLaw.LegalModel (List (Office × Action × OrgId)) :=
  ⟨{ source := constitutionFamily.source .amended2018 88 "1" "总理领导国务院的工作。", methods := [.literal]
     conclusion := "总理领导国务院工作。"
     scopeNote := "不是任意授权，具体事项另查。" },[(.premier,.lead,stateCouncilOrgId)]⟩

@[legal_model] def premierLeadershipMapping : CnLaw.LegalModel.EnumerationMapping premierLeadership :=
  { entries := [("总理领导国务院的工作",[(.premier,.lead,stateCouncilOrgId)])] }

@[norm_projection] def premierLeadershipProjection : CnLaw.LegalModel.EnumerationProjection premierLeadership :=
  { relation := .authority, actor := "总理"
    prerequisites := [], 
    decode := fun text => premierLeadershipMapping.decode ("总理" ++ text) }

@[legal_model] def premierAssistanceActorsMapping : CnLaw.LegalModel.EnumerationMapping assistanceBinding :=
  { entries := [("副总理、国务委员",[.vicePremier,.stateCouncillor])] }

@[norm_projection] def premierAssistanceActorsProjection : CnLaw.LegalModel.EnumerationProjection assistanceBinding :=
  { relation := .duty, focus := .subject "协助总理工作"
    prerequisites := [], 
    decode := premierAssistanceActorsMapping.decode }

@[legal_model] def premierAssistanceRelation : CnLaw.LegalModel (List (Action × Office)) :=
  ⟨premierAssistanceReading,[(.assist,.premier)]⟩

@[legal_model] def premierAssistanceRelationMapping : CnLaw.LegalModel.EnumerationMapping premierAssistanceRelation :=
  { entries := [("协助总理工作",[(.assist,.premier)])] }

@[norm_projection] def premierAssistanceRelationProjection : CnLaw.LegalModel.EnumerationProjection premierAssistanceRelation :=
  { relation := .duty, actor := "副总理、国务委员"
    prerequisites := [], 
    decode := premierAssistanceRelationMapping.decode }

@[legal_model] def executiveMeetingMembershipMapping : CnLaw.LegalModel.EnumerationMapping executiveCompositionBinding :=
  { entries := [("总理、副总理、国务委员、秘书长组成",[.premier,.vicePremier,.stateCouncillor,.secretaryGeneral])] }

@[norm_projection] def executiveMeetingMembershipProjection : CnLaw.LegalModel.EnumerationProjection executiveCompositionBinding :=
  { relation := .composition, actor := "国务院常务会议"
    prerequisites := [], 
    decode := fun text => do
      let words ← text.dropPrefix? "由"
      executiveMeetingMembershipMapping.decode words.toString }

@[legal_model] def executiveMeetingSubject : CnLaw.LegalModel (List Meeting) :=
  ⟨executiveCompositionBinding.reading,[.executive]⟩

@[legal_model] def executiveMeetingSubjectMapping : CnLaw.LegalModel.EnumerationMapping executiveMeetingSubject :=
  { entries := [("国务院常务会议",[.executive])] }

@[norm_projection] def executiveMeetingSubjectProjection : CnLaw.LegalModel.EnumerationProjection executiveMeetingSubject :=
  { relation := .composition, focus := .subject "由总理、副总理、国务委员、秘书长组成"
    prerequisites := [], 
    decode := executiveMeetingSubjectMapping.decode }

@[legal_model] def premierMeetingScopeMapping : CnLaw.LegalModel.EnumerationMapping presidedMeetings :=
  { entries := [("国务院常务会议和国务院全体会议",[.executive,.plenary])] }

@[norm_projection] def premierMeetingScopeProjection : CnLaw.LegalModel.EnumerationProjection presidedMeetings :=
  { relation := .authority, actor := "总理"
    prerequisites := [], 
    decode := fun text => do
      let scope ← text.dropPrefix? "召集和主持"
      premierMeetingScopeMapping.decode scope.toString }

@[legal_model] def premierMeetingActions : CnLaw.LegalModel (List (Office × Action)) :=
  ⟨premierPresidingModelBinding.reading,[(convenesAndPresides .executive,.convene),(convenesAndPresides .executive,.preside)]⟩

@[legal_model] def premierMeetingActionsMapping : CnLaw.LegalModel.EnumerationMapping premierMeetingActions :=
  { entries := [("总理召集和主持",[(.premier,.convene),(.premier,.preside)])] }

@[norm_projection] def premierMeetingActionsProjection : CnLaw.LegalModel.EnumerationProjection premierMeetingActions :=
  { relation := .authority, actor := "总理"
    prerequisites := [], 
    decode := fun text => do
      guard (text == "召集和主持国务院常务会议和国务院全体会议")
      premierMeetingActionsMapping.decode "总理召集和主持" }

end CnLaw.Semantics.Constitution.StateCouncil
