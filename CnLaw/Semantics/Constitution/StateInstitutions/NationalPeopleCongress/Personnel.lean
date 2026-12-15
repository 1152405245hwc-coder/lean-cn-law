import CnLaw.Semantics.Constitution.Editions
import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Congress

/-!
# 全国人大的人事选举、决定人选与罢免（第62条第4—9项、第63条第1—6项）

2018年修正文本以职务、行为、必要提名依据分别建模；个案资格、投票与程序不在本模块内。

## 职务列举与提名证据
第62条既包括选举主席、副主席、军委主席以及监察、法院、检察机关负责人，也包括按特定提名者决定国务院或军委有关人选。
“选举”与“决定人选”不是同一动作；模型中提名依据由职务路线确定，缺证不得等同于提名条件满足。
第63条罢免列举与第62条人选路线共用职务类型，但本条并未明示与选择路线相同的提名条件。
具体资格、投票有效性、提名提请是否真实及实际任免程序由其他法源与事实核对。
-/

namespace CnLaw.Semantics.Constitution.Personnel

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 第62条第4—9项：选举与决定人选 -/

/-- 第62、63条人事事项的职务全集，用类型保存不同职务，避免由相同机关名称合并主席、总理等职位。 -/
@[legal_model, legal_non_action] inductive Office where
  | president | vicePresident | premier | vicePremier | stateCouncillor | minister
  | commissionDirector | auditorGeneral | secretaryGeneral | militaryChair | militaryMember
  | supervisionDirector | courtPresident | procuratorGeneral
  deriving DecidableEq, Repr

/-- 有限表示类型的全部构造子，用于穷尽输入而非法定范围假设。 -/
@[legal_auxiliary "穷尽表示类型供选任与罢免模型计算，不作为任何版本的法定职务名单"]
def officeUniverse : List Office :=
  [.president,.vicePresident,.premier,.vicePremier,.stateCouncillor,.minister,
   .commissionDirector,.auditorGeneral,.secretaryGeneral,.militaryChair,.militaryMember,
   .supervisionDirector,.courtPresident,.procuratorGeneral]

@[legal_auxiliary "有限类型全集的覆盖证明，不是法律职权判断"]
theorem officeUniverse_complete (office : Office) : office ∈ officeUniverse := by
  cases office <;> decide

/-- 第62条选举、决定人选与第63条罢免的动作不同，即使职务相同也不合并。 -/
@[legal_model, legal_action] inductive Action where
  | elect | decideNominee | remove
  deriving DecidableEq, Repr

/-- 第62条明列的提名职务，不能从机关身份推定本次提名已经作出。 -/
@[legal_model, legal_non_action] inductive Nominator where
  | president | premier | militaryChair
  deriving DecidableEq, Repr

/-- 这里只核验所引条款的权限范围。其中选举与罢免条款未列提名条件；其他法源中的程序要求另查。
人事权限记录包含有权机关、动作、职位及可能的提名来源。none 是本条没有明列提名条件，不意味着所有程序均可省略。 -/
@[legal_model] structure Power where
  actor : OrgId
  action : Action
  office : Office
  nomination : Option Nominator
  deriving DecidableEq, Repr

/-- 按第62条明列职务给出全国人大的选举或决定人选路径及提名主体。 -/
@[legal_model] def selection (office : Office) : Power :=
  match office with
  | .premier => ⟨npcOrgId, .decideNominee, office, some .president⟩
  | .vicePremier | .stateCouncillor | .minister | .commissionDirector | .auditorGeneral | .secretaryGeneral =>
    ⟨npcOrgId, .decideNominee, office, some .premier⟩
  | .militaryMember => ⟨npcOrgId, .decideNominee, office, some .militaryChair⟩
  | .president | .vicePresident | .militaryChair | .courtPresident | .procuratorGeneral =>
    ⟨npcOrgId, .elect, office, none⟩
  | .supervisionDirector => ⟨Congress.Function.electSupervisionDirector.holder, .elect, office, none⟩

/-- 外部认定须对应指定提名人及本次人选。此处核验提名条件，任命最终效力另行判断。
有提名者时核对相应外部认定，没有本条明列提名条件时不增造该事实要求；不判断其他任职手续。 -/
@[legal_model] def Power.nominationEvidence (power : Power) (assessment : Nominator → FactStatus) : FactStatus :=
  power.nomination.elim .established assessment


@[legal_model] def selectionRouteModelBinding :=
  CnLaw.LegalModel.mk
    { source := (constitutionFamily.source .amended2018 62 "1.4" "（四）选举中华人民共和国主席、副主席；"), methods := [.literal]
      conclusion := "全国人大按所列职务分别选举或根据特定提名人决定人选。"
      scopeNote := "提名须针对该次人选；决定人选不等同于任命生效。"
      supporting := [⟨(constitutionFamily.source .amended2018 62 "1.5" "（五）根据中华人民共和国主席的提名，决定国务院总理的人选；根据国务院总理的提名，决定国务院副总理、国务委员、各部部长、各委员会主任、审计长、秘书长的人选；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(constitutionFamily.source .amended2018 62 "1.6" "（六）选举中央军事委员会主席；根据中央军事委员会主席的提名，决定中央军事委员会其他组成人员的人选；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(constitutionFamily.source .amended2018 62 "1.7" "（七）选举国家监察委员会主任；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(constitutionFamily.source .amended2018 62 "1.8" "（八）选举最高人民法院院长；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(constitutionFamily.source .amended2018 62 "1.9" "（九）选举最高人民检察院检察长；"),.relatedProvision,"同一判断所涉独立条文。"⟩] }
    (((selection, Power.nominationEvidence)))

/-- 保留完整职务—动作—提名人记录；交换不同职务的提名或决定方式会改变这份名单。 -/
@[legal_model] def selectionPowers : CnLaw.LegalModel (List Power) :=
  CnLaw.LegalModel.mk
    { selectionRouteModelBinding.reading with
      source := constitutionFamily.source .amended2018 62 "1" "全国人民代表大会行使下列职权："
      supporting := ⟨selectionRouteModelBinding.reading.source,.relatedProvision,"首项选举职务。"⟩ :: selectionRouteModelBinding.reading.supporting }
    (officeUniverse.map selection)

@[legal_model] def selectionPowerMapping : CnLaw.LegalModel.EnumerationMapping selectionPowers :=
  { entries := [("中华人民共和国主席、副主席",[⟨npcOrgId,.elect,.president,none⟩,⟨npcOrgId,.elect,.vicePresident,none⟩]),
      ("国务院总理的人选",[⟨npcOrgId,.decideNominee,.premier,some .president⟩]),
      ("副总理、国务委员、各部部长、各委员会主任、审计长、秘书长",[⟨npcOrgId,.decideNominee,.vicePremier,some .premier⟩,⟨npcOrgId,.decideNominee,.stateCouncillor,some .premier⟩,⟨npcOrgId,.decideNominee,.minister,some .premier⟩,⟨npcOrgId,.decideNominee,.commissionDirector,some .premier⟩,⟨npcOrgId,.decideNominee,.auditorGeneral,some .premier⟩,⟨npcOrgId,.decideNominee,.secretaryGeneral,some .premier⟩]),
      ("选举中央军事委员会主席",[⟨npcOrgId,.elect,.militaryChair,none⟩]),
      ("中央军事委员会其他组成人员",[⟨npcOrgId,.decideNominee,.militaryMember,some .militaryChair⟩]),
      ("选举国家监察委员会主任",[⟨npcOrgId,.elect,.supervisionDirector,none⟩]),
      ("选举最高人民法院院长",[⟨npcOrgId,.elect,.courtPresident,none⟩]),
      ("选举最高人民检察院检察长",[⟨npcOrgId,.elect,.procuratorGeneral,none⟩])] }

/-! ## 第63条第1—6项：罢免职务 -/

/-- 第63条按所列 Office 给出全国人大罢免动作。本条未明定提名路线，不套用第62条决定人选的提名条件。 -/
@[legal_model] def removal (office : Office) : Power := ⟨npcOrgId, .remove, office, none⟩


@[legal_model] def removalRouteModelBinding :=
  CnLaw.LegalModel.mk
    { source := (constitutionFamily.source .amended2018 63 "1.1" "（一）中华人民共和国主席、副主席；"), methods := [.literal]
      conclusion := "全国人大有权罢免各项所列职务。"
      scopeNote := "本条未列提名条件，其他程序法源另查。"
      supporting := [⟨(constitutionFamily.source .amended2018 63 "1.2" "（二）国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(constitutionFamily.source .amended2018 63 "1.3" "（三）中央军事委员会主席和中央军事委员会其他组成人员；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(constitutionFamily.source .amended2018 63 "1.4" "（四）国家监察委员会主任；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(constitutionFamily.source .amended2018 63 "1.5" "（五）最高人民法院院长；"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(constitutionFamily.source .amended2018 63 "1.6" "（六）最高人民检察院检察长。"),.relatedProvision,"同一判断所涉独立条文。"⟩] }
    ((removal))


/-- 第63条总句的罢免行为与各项对象共同作为解释依据，不把提名路线移入罢免。 -/
@[legal_model] def removalPowers : CnLaw.LegalModel (List Power) :=
  ⟨{ removalRouteModelBinding.reading with
      source := (constitutionFamily.source .amended2018 63 "1" "全国人民代表大会有权罢免下列人员：")
      supporting := ⟨removalRouteModelBinding.reading.source,.relatedProvision,"首项明列职务。"⟩ :: removalRouteModelBinding.reading.supporting },
   officeUniverse.map removal⟩

@[legal_model] def removalPowerMapping : CnLaw.LegalModel.EnumerationMapping removalPowers :=
  { entries := [("中华人民共和国主席、副主席",[⟨npcOrgId,.remove,.president,none⟩,⟨npcOrgId,.remove,.vicePresident,none⟩]),
      ("国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长",[⟨npcOrgId,.remove,.premier,none⟩,⟨npcOrgId,.remove,.vicePremier,none⟩,⟨npcOrgId,.remove,.stateCouncillor,none⟩,⟨npcOrgId,.remove,.minister,none⟩,⟨npcOrgId,.remove,.commissionDirector,none⟩,⟨npcOrgId,.remove,.auditorGeneral,none⟩,⟨npcOrgId,.remove,.secretaryGeneral,none⟩]),
      ("中央军事委员会主席和中央军事委员会其他组成人员",[⟨npcOrgId,.remove,.militaryChair,none⟩,⟨npcOrgId,.remove,.militaryMember,none⟩]),
      ("国家监察委员会主任",[⟨npcOrgId,.remove,.supervisionDirector,none⟩]),
      ("最高人民法院院长",[⟨npcOrgId,.remove,.courtPresident,none⟩]),
      ("最高人民检察院检察长",[⟨npcOrgId,.remove,.procuratorGeneral,none⟩])] }

/-! ## 共享动作概念的本条解释适配
只提供该法律语境下的动作词义成分，不改变主体、对象、程序及外部事实条件。 -/

@[legal_model] def congressPersonnelActionConcepts : CnLaw.LegalModel (Action → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk { selectionRouteModelBinding.reading with supporting := selectionRouteModelBinding.reading.supporting ++ [⟨removalPowers.reading.source,.relatedProvision,"罢免的共同动作。"⟩] ++ removalPowers.reading.supporting ++ [⟨selectionPowers.reading.source,.relatedProvision,"全国人大职权总句。"⟩] }
    (fun
      | .elect => [.elect]
      | .decideNominee => [.decide]
      | .remove => [.remove])


/-! ## 第62条第4—9项及第63条：逐项真实规范记录
既有 selection 与 removal 是权能模型，逐项绑定保证实际条项的完整职位、
选举／决定人选和提名主体均能独立对照；不将名单的总句冒充每个子项的证据。 -/
open CnLaw.LegalModel

/-- 只识别本条三种明列提名主体；不同提名者形成不同类型值，
未知词项或改写保留待定，不以同机关代替特定职务。 -/
@[legal_model] def decodeSelectionNominator : String → Option Nominator
  | "中华人民共和国主席" => some .president
  | "国务院总理" => some .premier
  | "中央军事委员会主席" => some .militaryChair
  | _ => none

@[legal_model] def selectionNominatorDecoderBinding :=
  CnLaw.LegalModel.mk selectionRouteModelBinding.reading decodeSelectionNominator

/-- 对实际选择语句拆分动作、提名人和明列职位项。既有术语表仅识别
法定职位；实际语句给出的动作及提名人独立进入对照。 -/
@[legal_model] def decodeSelectionClause (text : String) : Option (List Power) := do
  if let some offices := text.dropPrefix? "选举" then
    let powers ← selectionPowerMapping.decode text <|> selectionPowerMapping.decode offices.toString
    return powers.map (fun p => {p with action := .elect,nomination := none})
  let rest ← text.dropPrefix? "根据"
  let [nomination,targets] := rest.toString.splitOn "的提名，决定" | none
  let nominator ← decodeSelectionNominator nomination
  let raw ← targets.dropSuffix? "的人选"
  let raw := raw.toString
  let powers ← selectionPowerMapping.decode targets <|> selectionPowerMapping.decode raw <|> do
    let stripped ← raw.dropPrefix? "国务院"
    selectionPowerMapping.decode stripped.toString
  return powers.map (fun p => {p with action := .decideNominee,nomination := some nominator})

@[legal_model] def selectionDecoderBinding :=
  CnLaw.LegalModel.mk selectionRouteModelBinding.reading decodeSelectionClause

@[legal_model] def decodeSelectionRecord (text : String) : Option (List Power) :=
  decodeCoveredClauses "；" decodeSelectionClause text

@[legal_model] def selectionRecordDecoderBinding :=
  CnLaw.LegalModel.mk selectionRouteModelBinding.reading decodeSelectionRecord

/-- 罢免动作由实际记录提供；候选人名单的提名条件不会迁入罢免。 -/
@[legal_model] def decodeRemovalRecord (text : String) : Option (List Power) := do
  let offices ← text.dropPrefix? "罢免"
  removalPowerMapping.decode offices.toString

@[legal_model] def removalDecoderBinding :=
  CnLaw.LegalModel.mk removalRouteModelBinding.reading decodeRemovalRecord


@[legal_model] def selectionItem4 : CnLaw.LegalModel (List Power) :=
  ⟨{ source := constitutionFamily.source .amended2018 62 "1.4" "（四）选举中华人民共和国主席、副主席；"
     methods := [.literal],conclusion := "本项列明具体选择行为、职位及明文提名路线。"
     scopeNote := "实际任职资格、提名事实与有效性另查。" },([.president,.vicePresident] : List Office).map selection⟩

@[legal_model] def selectionItem4Mapping : EnumerationMapping selectionItem4 :=
  { entries := [("选举中华人民共和国主席、副主席",[⟨npcOrgId,.elect,.president,none⟩,⟨npcOrgId,.elect,.vicePresident,none⟩])]
    termsPresent := by simp }

@[norm_projection] def selectionItem4Projection : EnumerationProjection selectionItem4 :=
  { relation := .authority,actor := "全国人民代表大会",prerequisites := [],auditModelOmissions := true
    decode := decodeSelectionRecord }

@[legal_model] def selectionItem5 : CnLaw.LegalModel (List Power) :=
  ⟨{ source := constitutionFamily.source .amended2018 62 "1.5" "（五）根据中华人民共和国主席的提名，决定国务院总理的人选；根据国务院总理的提名，决定国务院副总理、国务委员、各部部长、各委员会主任、审计长、秘书长的人选；"
     methods := [.literal],conclusion := "本项列明具体选择行为、职位及明文提名路线。"
     scopeNote := "实际任职资格、提名事实与有效性另查。" },([.premier,.vicePremier,.stateCouncillor,.minister,.commissionDirector,.auditorGeneral,.secretaryGeneral] : List Office).map selection⟩

@[legal_model] def selectionItem5Mapping : EnumerationMapping selectionItem5 :=
  { entries := [("根据中华人民共和国主席的提名，决定国务院总理的人选；根据国务院总理的提名，决定国务院副总理、国务委员、各部部长、各委员会主任、审计长、秘书长的人选",[⟨npcOrgId,.decideNominee,.premier,some .president⟩,⟨npcOrgId,.decideNominee,.vicePremier,some .premier⟩,⟨npcOrgId,.decideNominee,.stateCouncillor,some .premier⟩,⟨npcOrgId,.decideNominee,.minister,some .premier⟩,⟨npcOrgId,.decideNominee,.commissionDirector,some .premier⟩,⟨npcOrgId,.decideNominee,.auditorGeneral,some .premier⟩,⟨npcOrgId,.decideNominee,.secretaryGeneral,some .premier⟩])]
    termsPresent := by simp }

@[norm_projection] def selectionItem5Projection : EnumerationProjection selectionItem5 :=
  { relation := .authority,actor := "全国人民代表大会",prerequisites := [],auditModelOmissions := true
    decode := decodeSelectionRecord
    variants := [(fun t => t.replace "中华人民共和国主席的提名" "国务院总理的提名",some false)] }

@[legal_model] def selectionItem6 : CnLaw.LegalModel (List Power) :=
  ⟨{ source := constitutionFamily.source .amended2018 62 "1.6" "（六）选举中央军事委员会主席；根据中央军事委员会主席的提名，决定中央军事委员会其他组成人员的人选；"
     methods := [.literal],conclusion := "本项列明具体选择行为、职位及明文提名路线。"
     scopeNote := "实际任职资格、提名事实与有效性另查。" },([.militaryChair,.militaryMember] : List Office).map selection⟩

@[legal_model] def selectionItem6Mapping : EnumerationMapping selectionItem6 :=
  { entries := [("选举中央军事委员会主席；根据中央军事委员会主席的提名，决定中央军事委员会其他组成人员的人选",[⟨npcOrgId,.elect,.militaryChair,none⟩,⟨npcOrgId,.decideNominee,.militaryMember,some .militaryChair⟩])]
    termsPresent := by simp }

@[norm_projection] def selectionItem6Projection : EnumerationProjection selectionItem6 :=
  { relation := .authority,actor := "全国人民代表大会",prerequisites := [],auditModelOmissions := true
    decode := decodeSelectionRecord }

@[legal_model] def selectionItem7 : CnLaw.LegalModel (List Power) :=
  ⟨{ source := constitutionFamily.source .amended2018 62 "1.7" "（七）选举国家监察委员会主任；"
     methods := [.literal],conclusion := "本项列明具体选择行为、职位及明文提名路线。"
     scopeNote := "实际任职资格、提名事实与有效性另查。" },([.supervisionDirector] : List Office).map selection⟩

@[legal_model] def selectionItem7Mapping : EnumerationMapping selectionItem7 :=
  { entries := [("选举国家监察委员会主任",[⟨npcOrgId,.elect,.supervisionDirector,none⟩])]
    termsPresent := by simp }

@[norm_projection] def selectionItem7Projection : EnumerationProjection selectionItem7 :=
  { relation := .authority,actor := "全国人民代表大会",prerequisites := [],auditModelOmissions := true
    decode := decodeSelectionRecord }

@[legal_model] def selectionItem8 : CnLaw.LegalModel (List Power) :=
  ⟨{ source := constitutionFamily.source .amended2018 62 "1.8" "（八）选举最高人民法院院长；"
     methods := [.literal],conclusion := "本项列明具体选择行为、职位及明文提名路线。"
     scopeNote := "实际任职资格、提名事实与有效性另查。" },([.courtPresident] : List Office).map selection⟩

@[legal_model] def selectionItem8Mapping : EnumerationMapping selectionItem8 :=
  { entries := [("选举最高人民法院院长",[⟨npcOrgId,.elect,.courtPresident,none⟩])]
    termsPresent := by simp }

@[norm_projection] def selectionItem8Projection : EnumerationProjection selectionItem8 :=
  { relation := .authority,actor := "全国人民代表大会",prerequisites := [],auditModelOmissions := true
    decode := decodeSelectionRecord }

@[legal_model] def selectionItem9 : CnLaw.LegalModel (List Power) :=
  ⟨{ source := constitutionFamily.source .amended2018 62 "1.9" "（九）选举最高人民检察院检察长；"
     methods := [.literal],conclusion := "本项列明具体选择行为、职位及明文提名路线。"
     scopeNote := "实际任职资格、提名事实与有效性另查。" },([.procuratorGeneral] : List Office).map selection⟩

@[legal_model] def selectionItem9Mapping : EnumerationMapping selectionItem9 :=
  { entries := [("选举最高人民检察院检察长",[⟨npcOrgId,.elect,.procuratorGeneral,none⟩])]
    termsPresent := by simp }

@[norm_projection] def selectionItem9Projection : EnumerationProjection selectionItem9 :=
  { relation := .authority,actor := "全国人民代表大会",prerequisites := [],auditModelOmissions := true
    decode := decodeSelectionRecord }

@[legal_model] def removalItem1 : CnLaw.LegalModel (List Power) :=
  ⟨{ source := constitutionFamily.source .amended2018 63 "1.1" "（一）中华人民共和国主席、副主席；"
     methods := [.literal],conclusion := "本项明列全国人大有权罢免的职务。"
     scopeNote := "本条未规定提名条件；个案程序另依法核验。"
     supporting := [⟨removalPowers.reading.source,.relatedProvision,"本条统领句明确罢免主体及动作。"⟩] },([.president,.vicePresident] : List Office).map removal⟩

@[legal_model] def removalItem1Mapping : EnumerationMapping removalItem1 :=
  { entries := [("中华人民共和国主席、副主席",[⟨npcOrgId,.remove,.president,none⟩,⟨npcOrgId,.remove,.vicePresident,none⟩])] }

@[norm_projection] def removalItem1Projection : EnumerationProjection removalItem1 :=
  { relation := .authority,actor := "全国人民代表大会",prerequisites := [],auditModelOmissions := true
    decode := decodeRemovalRecord }


@[legal_model] def removalItem2 : CnLaw.LegalModel (List Power) :=
  ⟨{ source := constitutionFamily.source .amended2018 63 "1.2" "（二）国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长；"
     methods := [.literal],conclusion := "本项明列全国人大有权罢免的职务。"
     scopeNote := "本条未规定提名条件；个案程序另依法核验。"
     supporting := [⟨removalPowers.reading.source,.relatedProvision,"本条统领句明确罢免主体及动作。"⟩] },([.premier,.vicePremier,.stateCouncillor,.minister,.commissionDirector,.auditorGeneral,.secretaryGeneral] : List Office).map removal⟩

@[legal_model] def removalItem2Mapping : EnumerationMapping removalItem2 :=
  { entries := [("国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长",[⟨npcOrgId,.remove,.premier,none⟩,⟨npcOrgId,.remove,.vicePremier,none⟩,⟨npcOrgId,.remove,.stateCouncillor,none⟩,⟨npcOrgId,.remove,.minister,none⟩,⟨npcOrgId,.remove,.commissionDirector,none⟩,⟨npcOrgId,.remove,.auditorGeneral,none⟩,⟨npcOrgId,.remove,.secretaryGeneral,none⟩])] }

@[norm_projection] def removalItem2Projection : EnumerationProjection removalItem2 :=
  { relation := .authority,actor := "全国人民代表大会",prerequisites := [],auditModelOmissions := true
    decode := decodeRemovalRecord }


@[legal_model] def removalItem3 : CnLaw.LegalModel (List Power) :=
  ⟨{ source := constitutionFamily.source .amended2018 63 "1.3" "（三）中央军事委员会主席和中央军事委员会其他组成人员；"
     methods := [.literal],conclusion := "本项明列全国人大有权罢免的职务。"
     scopeNote := "本条未规定提名条件；个案程序另依法核验。"
     supporting := [⟨removalPowers.reading.source,.relatedProvision,"本条统领句明确罢免主体及动作。"⟩] },([.militaryChair,.militaryMember] : List Office).map removal⟩

@[legal_model] def removalItem3Mapping : EnumerationMapping removalItem3 :=
  { entries := [("中央军事委员会主席和中央军事委员会其他组成人员",[⟨npcOrgId,.remove,.militaryChair,none⟩,⟨npcOrgId,.remove,.militaryMember,none⟩])] }

@[norm_projection] def removalItem3Projection : EnumerationProjection removalItem3 :=
  { relation := .authority,actor := "全国人民代表大会",prerequisites := [],auditModelOmissions := true
    decode := decodeRemovalRecord }


@[legal_model] def removalItem4 : CnLaw.LegalModel (List Power) :=
  ⟨{ source := constitutionFamily.source .amended2018 63 "1.4" "（四）国家监察委员会主任；"
     methods := [.literal],conclusion := "本项明列全国人大有权罢免的职务。"
     scopeNote := "本条未规定提名条件；个案程序另依法核验。"
     supporting := [⟨removalPowers.reading.source,.relatedProvision,"本条统领句明确罢免主体及动作。"⟩] },([.supervisionDirector] : List Office).map removal⟩

@[legal_model] def removalItem4Mapping : EnumerationMapping removalItem4 :=
  { entries := [("国家监察委员会主任",[⟨npcOrgId,.remove,.supervisionDirector,none⟩])] }

@[norm_projection] def removalItem4Projection : EnumerationProjection removalItem4 :=
  { relation := .authority,actor := "全国人民代表大会",prerequisites := [],auditModelOmissions := true
    decode := decodeRemovalRecord }


@[legal_model] def removalItem5 : CnLaw.LegalModel (List Power) :=
  ⟨{ source := constitutionFamily.source .amended2018 63 "1.5" "（五）最高人民法院院长；"
     methods := [.literal],conclusion := "本项明列全国人大有权罢免的职务。"
     scopeNote := "本条未规定提名条件；个案程序另依法核验。"
     supporting := [⟨removalPowers.reading.source,.relatedProvision,"本条统领句明确罢免主体及动作。"⟩] },([.courtPresident] : List Office).map removal⟩

@[legal_model] def removalItem5Mapping : EnumerationMapping removalItem5 :=
  { entries := [("最高人民法院院长",[⟨npcOrgId,.remove,.courtPresident,none⟩])] }

@[norm_projection] def removalItem5Projection : EnumerationProjection removalItem5 :=
  { relation := .authority,actor := "全国人民代表大会",prerequisites := [],auditModelOmissions := true
    decode := decodeRemovalRecord }


@[legal_model] def removalItem6 : CnLaw.LegalModel (List Power) :=
  ⟨{ source := constitutionFamily.source .amended2018 63 "1.6" "（六）最高人民检察院检察长。"
     methods := [.literal],conclusion := "本项明列全国人大有权罢免的职务。"
     scopeNote := "本条未规定提名条件；个案程序另依法核验。"
     supporting := [⟨removalPowers.reading.source,.relatedProvision,"本条统领句明确罢免主体及动作。"⟩] },([.procuratorGeneral] : List Office).map removal⟩

@[legal_model] def removalItem6Mapping : EnumerationMapping removalItem6 :=
  { entries := [("最高人民检察院检察长",[⟨npcOrgId,.remove,.procuratorGeneral,none⟩])] }

@[norm_projection] def removalItem6Projection : EnumerationProjection removalItem6 :=
  { relation := .authority,actor := "全国人民代表大会",prerequisites := [],auditModelOmissions := true
    decode := decodeRemovalRecord }


/-- 第63条统领句只确认共同的罢免机关及行为，子项对象各自核验。 -/
@[legal_model] def removalIntroduction : CnLaw.LegalModel (List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  ⟨removalPowers.reading,[.remove]⟩

@[legal_model] def removalIntroductionMapping : EnumerationMapping removalIntroduction :=
  { entries := [("全国人民代表大会有权罢免下列人员",[.remove])] }

@[norm_projection] def removalIntroductionProjection : EnumerationProjection removalIntroduction :=
  { relation := .authority,actor := "全国人民代表大会",prerequisites := [],
    decode := fun text => removalIntroductionMapping.decode ("全国人民代表大会" ++ text) }

end CnLaw.Semantics.Constitution.Personnel
