import CnLaw.Semantics.Shared.ActionManners
import CnLaw.Semantics.Constitution.Editions
import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers

/-!
# 全国人大代表保障、义务及监督（第75—78条）

第75条会议发言及表决保障；第76条责任和活动范围；第77条监督与罢免；第78条组织和工作程序。
以2018年文本为锚点；个人身份、实际事件及具体法律程序须另行认定。

## 保障、义务及选举单位关系
第75条的免追究限定于人大代表在人大各种会议中的发言与表决，不与第74条的人身措施保障混同。
第76条把遵法保密、协助实施、联系群众及服务等义务分开；生产、工作和社会活动的限定只施加于协助实施一项。
第77条监督与依法罢免分列；实际选举单位及程序状态须核实。第78条组织和工作程序由法律规定，不能由形式化自行补造程序。
各谓词只判断所引条文所涉事项，不认定特定个人承担法律责任或罢免已经生效。
-/

namespace CnLaw.Semantics.Constitution.DeputyMandate

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 第75条：会议发言及表决保障 -/

/-- 发言及表决是第75条明文保障行为，other 为对照用的未明列行为类型，不表示会外行为当然违法。 -/
@[legal_model, legal_action] inductive Conduct where | speech | vote | other deriving DecidableEq, Repr

/-- 第75条保障的是代表在全国人大各种会议上的发言和表决；与第74条的人身措施保障分开。 -/
@[legal_model] def meetingProtection (deputy atNpcMeeting : FactStatus) (act : Conduct) :=
  FactStatus.all [deputy, atNpcMeeting, .ofBool (act != .other)]


@[legal_model] def speechVoteBinding :=
  CnLaw.LegalModel.mk
    { source := (constitutionFamily.source .amended2018 (.ordinary 75) "1" "全国人民代表大会代表在全国人民代表大会各种会议上的发言和表决，不受法律追究。"), methods := [.literal]
      conclusion := "全国人大代表在全国人大各种会议上的发言和表决不受法律追究。"
      scopeNote := "仅所列行为和会议范围，不扩展到会外行为。" }
    ((meetingProtection))

/- other 表示会外或其他未明列行为的比较类别。 -/
attribute [legal_auxiliary "并非第75条明列发言和表决的行为"] Conduct.other

@[legal_model] def protectedConduct : CnLaw.LegalModel (List Conduct) :=
  CnLaw.LegalModel.mk speechVoteBinding.reading
    ([Conduct.speech,.vote,.other].filter fun act => meetingProtection .established .established act == .established)

@[legal_model] def protectedConductMapping : CnLaw.LegalModel.EnumerationMapping protectedConduct :=
  { entries := [("全国人民代表大会代表在全国人民代表大会各种会议上的发言",[.speech]), ("和表决，不受法律追究",[.vote])] }

/-- 真实抽取的法律效果为免于追究，不是一般发言或表决许可；
会期条件单独比较，不能把会外行为算作本条保障。 -/
@[norm_projection] def protectedConductProjection : CnLaw.LegalModel.EnumerationProjection protectedConduct :=
  { relation := .exemption,actor := "全国人民代表大会代表",prerequisites := ["在全国人民代表大会各种会议上"]
    decode := fun text => do
      let conduct ← text.dropSuffix? "不受法律追究"
      let [first, second] := conduct.toString.splitOn "和" | none
      let a ← protectedConductMapping.decode ("全国人民代表大会代表在全国人民代表大会各种会议上的" ++ first)
      let b ← protectedConductMapping.decode ("和" ++ second ++ "，不受法律追究")
      return a ++ b
    auditModelOmissions := true }


/-! ## 第76条：代表的法定义务 -/

/-- 第76条把遵法、秘密保护、协助实施、联系选举单位和群众、听取反映意见、服务各项义务分别记录。 -/
@[legal_model, legal_action] inductive Duty where
  | observeConstitutionAndLaw | preserveStateSecrets | assistImplementation
  | contactElectingUnit | contactPeople | hearViewsAndRequests | conveyViewsAndRequests | striveToServe
  deriving DecidableEq, Repr

/-- 第76条“在生产、工作和社会活动中”的限定对应协助宪法和法律实施。 -/
@[legal_model] def dutyApplies (d : Duty) (deputy inOwnProductionWorkOrSocialActivity : FactStatus) :=
  if d == .assistImplementation then deputy.and inOwnProductionWorkOrSocialActivity else deputy


@[legal_model] def deputyDutiesModelBinding :=
  CnLaw.LegalModel.mk
    { source := (constitutionFamily.source .amended2018 (.ordinary 76) "1" "全国人民代表大会代表必须模范地遵守宪法和法律，保守国家秘密，并且在自己参加的生产、工作和社会活动中，协助宪法和法律的实施。"), methods := [.literal]
      conclusion := "代表遵法保密、在自己的生产工作社会活动中协助实施，以及联系群众、听取反映意见和服务义务分列。"
      scopeNote := "活动范围限定协助实施一项；个案代表身份须核实。"
      supporting := [⟨(constitutionFamily.source .amended2018 (.ordinary 76) "2" "全国人民代表大会代表应当同原选举单位和人民保持密切的联系，听取和反映人民的意见和要求，努力为人民服务。"),.relatedProvision,"同一判断所涉独立条文。"⟩] }
    ((dutyApplies))

@[legal_model] def deputyDutiesFirst : CnLaw.LegalModel (List Duty) :=
  ⟨{ source := deputyDutiesModelBinding.reading.source, methods := [.literal]
     conclusion := "第76条第一款列遵法、保密、协助实施。"
     scopeNote := "协助实施的活动场合须另核。" }, [.observeConstitutionAndLaw,.preserveStateSecrets,.assistImplementation]⟩

@[legal_model] def deputyDutiesFirstMapping : CnLaw.LegalModel.EnumerationMapping deputyDutiesFirst :=
  { entries := [("全国人民代表大会代表必须模范地遵守宪法和法律",[.observeConstitutionAndLaw]), ("保守国家秘密",[.preserveStateSecrets]), ("并且在自己参加的生产、工作和社会活动中，协助宪法和法律的实施",[.assistImplementation])] }

@[legal_model] def deputyDutiesSecond : CnLaw.LegalModel (List Duty) :=
  ⟨{ source := (constitutionFamily.source .amended2018 (.ordinary 76) "2" "全国人民代表大会代表应当同原选举单位和人民保持密切的联系，听取和反映人民的意见和要求，努力为人民服务。"), methods := [.literal]
     conclusion := "第76条第二款列联系、听取反映和服务义务。"
     scopeNote := "针对代表身份及具体义务，不能移入第一款活动范围限制。" }, [.contactElectingUnit,.contactPeople,.hearViewsAndRequests,.conveyViewsAndRequests,.striveToServe]⟩

@[legal_model] def deputyDutiesSecondMapping : CnLaw.LegalModel.EnumerationMapping deputyDutiesSecond :=
  { entries := [("全国人民代表大会代表应当同原选举单位和人民保持密切的联系",[.contactElectingUnit,.contactPeople]), ("听取和反映人民的意见和要求",[.hearViewsAndRequests,.conveyViewsAndRequests]), ("努力为人民服务",[.striveToServe])] }

@[norm_projection] def deputyDutiesSecondProjection : CnLaw.LegalModel.EnumerationProjection deputyDutiesSecond :=
  { relation := .duty,actor := "全国人民代表大会代表",prerequisites := []
    decode := fun text => CnLaw.LegalModel.decodeCoveredClauses "，" deputyDutiesSecondMapping.decode ("全国人民代表大会代表应当" ++ text)
    auditModelOmissions := true }

/-- 第一款抽取将三个动作并为一条并在 cond 记录活动范围，
未单独标明该条件仅限制协助实施。保留真实模型的区分，
不将一个条款级条件静默解释为三个动作的共同前提。 -/
example : dutyApplies .observeConstitutionAndLaw .established .undetermined = .established ∧
    dutyApplies .preserveStateSecrets .established .undetermined = .established ∧
    dutyApplies .assistImplementation .established .undetermined = .undetermined := by decide


/-- 穷尽代表身份与活动事实的三个状态及所有本条义务。
活动限定只约束协助实施；遵法、保密和第二款义务不因活动场合未知而消失。
身份否定或待定仍按原状态传播，不以义务文字代替个案身份核实。 -/
example : ∀ (d : Duty) (deputy activity : FactStatus),
    dutyApplies d deputy activity =
      match d with
      | .assistImplementation => deputy.and activity
      | .observeConstitutionAndLaw | .preserveStateSecrets | .contactElectingUnit |
        .contactPeople | .hearViewsAndRequests | .conveyViewsAndRequests | .striveToServe => deputy := by
  intro d deputy activity
  cases d <;> cases deputy <;> cases activity <;> decide

/-! ### 程度与方式不能由一般动作代替
模范遵法、密切联系、努力服务分别记录。这里不为“模范”“密切”“努力”
编造次数或效果保证。保密是否也受“模范地”修饰未在本接口裁定，需另行解释审阅。
-/
open CnLaw.Semantics.Shared.ActionManners

@[legal_model] def secondParagraphManners : CnLaw.LegalModel (List (Duty × Manner)) :=
  ⟨{ deputyDutiesSecond.reading with
      conclusion := "联系选举单位及人民要求密切，服务要求努力，不从一次联系或服务结果自动推出。"
      scopeNote := "程度认定须有具体适用依据与事实；努力不等于保证任何请求均获满足。" },
    [(.contactElectingUnit,.closeContact),(.contactPeople,.closeContact),(.striveToServe,.effort)]⟩

@[legal_model] def secondParagraphMannersMapping : CnLaw.LegalModel.EnumerationMapping secondParagraphManners :=
  { entries := [("同原选举单位和人民保持密切的联系",[(.contactElectingUnit,.closeContact),(.contactPeople,.closeContact)]),
      ("努力为人民服务",[(.striveToServe,.effort)])] }

@[norm_projection] def secondParagraphMannersProjection : CnLaw.LegalModel.EnumerationProjection secondParagraphManners :=
  { relation := .duty,actor := "全国人民代表大会代表",prerequisites := []
    decode := fun text => do
      let [contact,_,service] := text.splitOn "，" | none
      let a ← secondParagraphMannersMapping.decode contact
      let b ← secondParagraphMannersMapping.decode service
      return a ++ b
    auditModelOmissions := true }

@[legal_model] def exemplaryCompliance : CnLaw.LegalModel
    (List (CnLaw.Semantics.Shared.ActionVocabulary.Action × Manner)) :=
  ⟨{ deputyDutiesFirst.reading with
      conclusion := "模范地遵守具有超过仅列一般遵法动作的方式要求。"
      scopeNote := "只记录直接修饰遵法这一共同部分；是否同时修饰保密待解释，不作否定判断。" },
    [(.comply,.exemplary)]⟩

@[legal_model] def exemplaryComplianceMapping : CnLaw.LegalModel.EnumerationMapping exemplaryCompliance :=
  { entries := [("模范地遵守宪法和法律",[(.comply,.exemplary)])] }

@[legal_model] def deputyMannerRule : CnLaw.LegalModel (Duty → Option (MannerRule CnLaw.Organization.FactStatus)) :=
  ⟨{ deputyDutiesModelBinding.reading with
      conclusion := "核验本接口明确登记的模范、密切及努力要求；不由动作存在推定方式认定。"
      scopeNote := "未登记方式的义务保持未决，不表示原文没有任何限定；保密的模范作用域待审。"
      externalFacts := ["同一代表、事项、适用标准及其模范／密切／努力程度的独立认定。"] },
    fun
      | .observeConstitutionAndLaw => some ⟨.comply,.exemplary,id⟩
      | .contactElectingUnit | .contactPeople => some ⟨.contact,.closeContact,id⟩
      | .striveToServe => some ⟨.serve,.effort,id⟩
      | _ => none⟩

@[legal_model] def deputyMannerSatisfied (duty : Duty) (deputy activity judgment : FactStatus) : FactStatus :=
  match deputyMannerRule.expected duty with
  | none => .undetermined
  | some rule => qualify (some rule) rule.action rule.qualifier (dutyApplies duty deputy activity) judgment

@[legal_model] def deputyMannerSatisfiedBinding :
    CnLaw.LegalModel (Duty → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨deputyMannerRule.reading,deputyMannerSatisfied⟩

/-- 一项一般性质核验三类第二款义务；活动范围不被误加进来，程度缺证不自动成立。 -/
example (duty : Duty) (selected : duty = .contactElectingUnit ∨ duty = .contactPeople ∨ duty = .striveToServe)
    (deputy activity judgment : FactStatus) :
    deputyMannerSatisfied duty deputy activity judgment = deputy.and judgment := by
  rcases selected with rfl | rfl | rfl <;> cases deputy <;> cases activity <;> cases judgment <;> rfl

/-! ## 第77条：原选举单位监督及依法罢免 -/

/-- 原选举单位监督以代表身份和由本单位选出的事实为前提；不从所在地域或现居地推知原选举单位。 -/
@[legal_model] def supervision (isDeputy electedByThisUnit : FactStatus) := isDeputy.and electedByThisUnit

/-- 第77条原选举单位的罢免权另须依法定程序；监督关系本身不证明已完成程序。
在原选举单位监督关系成立之外，还核验本次罢免的适用法定程序。三态缺证不自动成立。 -/
@[legal_model] def mayRecall (isDeputy electedByThisUnit applicableProcedureSatisfied : FactStatus) :=
  (supervision isDeputy electedByThisUnit).and applicableProcedureSatisfied


@[legal_model] def deputySupervisionModelBinding :=
  CnLaw.LegalModel.mk
    { source := (constitutionFamily.source .amended2018 (.ordinary 77) "1" "全国人民代表大会代表受原选举单位的监督。原选举单位有权依照法律规定的程序罢免本单位选出的代表。"), methods := [.literal]
      conclusion := "代表受原选举单位监督，原选举单位有权依法罢免。"
      scopeNote := "监督不自动证明罢免程序已满足。" }
    (((supervision, mayRecall)))

/-- 第77条两句的主体不同。原选举单位表示真实选举关系中的单位，
不是一个全国固定具名机关，也不是代表现所在单位。 -/
@[legal_model, legal_non_action] inductive ElectionParty where
  | deputy | originalElectingUnit deriving DecidableEq, Repr

@[legal_model] def supervisedParty : CnLaw.LegalModel (List ElectionParty) :=
  ⟨{ deputySupervisionModelBinding.reading with
      source := constitutionFamily.source .amended2018 77 "1" "全国人民代表大会代表受原选举单位的监督。" },
    [.deputy]⟩

@[legal_model] def supervisedPartyMapping : CnLaw.LegalModel.EnumerationMapping supervisedParty :=
  { entries := [("全国人民代表大会代表",[.deputy])] }

@[norm_projection] def supervisedPartyProjection : CnLaw.LegalModel.EnumerationProjection supervisedParty :=
  { relation := .duty, focus := .subject "受原选举单位的监督"
    prerequisites := [], decode := supervisedPartyMapping.decode }

@[legal_model] def supervisionRelation : CnLaw.LegalModel
    (List (CnLaw.Semantics.Shared.ActionVocabulary.Action × ElectionParty)) :=
  ⟨supervisedParty.reading,[(.supervise,.originalElectingUnit)]⟩

@[legal_model] def supervisionRelationMapping : CnLaw.LegalModel.EnumerationMapping supervisionRelation :=
  { entries := [("受原选举单位的监督",[(.supervise,.originalElectingUnit)])] }

@[norm_projection] def supervisionRelationProjection : CnLaw.LegalModel.EnumerationProjection supervisionRelation :=
  { relation := .duty, actor := "全国人民代表大会代表"
    prerequisites := [], decode := supervisionRelationMapping.decode }

/-- 罢免句独立核验其有权主体及法定程序、选出代表两个明示条件。 -/
@[legal_model] def recallParty : CnLaw.LegalModel (List ElectionParty) :=
  ⟨{ deputySupervisionModelBinding.reading with
      source := constitutionFamily.source .amended2018 77 "1"
        "原选举单位有权依照法律规定的程序罢免本单位选出的代表。" },
    [.originalElectingUnit]⟩

@[legal_model] def recallPartyMapping : CnLaw.LegalModel.EnumerationMapping recallParty :=
  { entries := [("原选举单位",[.originalElectingUnit])] }

@[norm_projection] def recallPartyProjection : CnLaw.LegalModel.EnumerationProjection recallParty :=
  { relation := .authority,
    focus := .subject "依照法律规定的程序罢免本单位选出的代表"
    prerequisites := [], decode := recallPartyMapping.decode }

@[legal_model, legal_non_action] inductive RecallRequirement where
  | lawfulProcedure | electedByUnit deriving DecidableEq, Repr

@[legal_model] def recallRequirements : CnLaw.LegalModel (List RecallRequirement) :=
  ⟨recallParty.reading,[.lawfulProcedure,.electedByUnit]⟩

@[legal_model] def recallRequirementsMapping : CnLaw.LegalModel.EnumerationMapping recallRequirements :=
  { entries := [("有权依照法律规定的程序",[.lawfulProcedure]),("罢免本单位选出的代表",[.electedByUnit])] }

@[norm_projection] def recallRequirementsProjection : CnLaw.LegalModel.EnumerationProjection recallRequirements :=
  { relation := .authority, actor := "原选举单位"
    prerequisites := [], decode := fun text => do
      let suffix ← text.dropPrefix? "依照法律规定的程序"
      let procedure ← recallRequirementsMapping.decode "有权依照法律规定的程序"
      let election ← recallRequirementsMapping.decode suffix.toString
      return procedure ++ election
    auditModelOmissions := true }

@[legal_model] def recallAction : CnLaw.LegalModel
    (List (CnLaw.Semantics.Shared.ActionVocabulary.Action × ElectionParty)) :=
  ⟨recallParty.reading,[(.recall,.deputy)]⟩

@[legal_model] def recallActionMapping : CnLaw.LegalModel.EnumerationMapping recallAction :=
  { entries := [("罢免本单位选出的代表",[(.recall,.deputy)])] }

@[norm_projection] def recallActionProjection : CnLaw.LegalModel.EnumerationProjection recallAction :=
  { relation := .authority, actor := "原选举单位"
    prerequisites := [], decode := fun text => do
      let suffix ← text.dropPrefix? "依照法律规定的程序"
      recallActionMapping.decode suffix.toString }

-- 原选举单位的监督事实不能单独确定本次依法罢免的权力。
example : supervision .established .established = .established ∧
    mayRecall .established .established .undetermined = .undetermined ∧
    mayRecall .established .negated .established = .negated := by decide

/-! ## 第78条：组织与工作程序的法定依据 -/

@[legal_model, legal_non_action] inductive StatutorySubject where | organization | workingProcedure | other deriving DecidableEq, Repr

/-- 第78条指向法律规定，须核对适用于具体组织安排或工作程序的法律条款。 -/
@[legal_model] def statutoryBasis (organ : OrgId) (s : StatutorySubject) (applicableLaw : FactStatus) :=
  (FactStatus.ofBool ((organ == npcOrgId || organ == npcscOrgId) && s != .other)).and applicableLaw


@[legal_model] def statutoryOrganizationModelBinding :=
  CnLaw.LegalModel.mk
    { source := (constitutionFamily.source .amended2018 (.ordinary 78) "1" "全国人民代表大会和全国人民代表大会常务委员会的组织和工作程序由法律规定。"), methods := [.literal]
      conclusion := "全国人大和常委会组织与工作程序由法律规定。"
      scopeNote := "具体适用法律须另行确认。" }
    ((statutoryBasis))

/- other 为不属于本条组织/工作程序的比较事项。 -/
attribute [legal_auxiliary "不属于第78条两个明列法定事项"] StatutorySubject.other

@[legal_model] def statutorySubjects : CnLaw.LegalModel (List StatutorySubject) :=
  CnLaw.LegalModel.mk statutoryOrganizationModelBinding.reading [.organization,.workingProcedure]

@[legal_model] def statutorySubjectMapping : CnLaw.LegalModel.EnumerationMapping statutorySubjects :=
  { entries := [("组织",[.organization]), ("工作程序",[.workingProcedure])] }


/-- 同一法定保留覆盖两个主体与两项事项，语法所属“的”明确作用于
这两个组织，而不是第三个独立机关。 -/
@[legal_model] def statutoryActors : CnLaw.LegalModel (List OrgId) :=
  ⟨statutoryOrganizationModelBinding.reading,[npcOrgId,npcscOrgId]⟩

@[legal_model] def statutoryActorsMapping : CnLaw.LegalModel.EnumerationMapping statutoryActors :=
  { entries := [("全国人民代表大会和全国人民代表大会常务委员会的",[npcOrgId,npcscOrgId])] }

@[legal_model, legal_organization_use] def statutoryActorsRefs :
    OrganizationReferences statutoryActorsMapping := ⟨fun id => some (.organization id)⟩

@[norm_projection] def statutoryActorsProjection : CnLaw.LegalModel.EnumerationProjection statutoryActors :=
  { relation := .other
    focus := .subject "组织和工作程序由法律规定", prerequisites := []
    decode := fun text => statutoryActorsMapping.decode (text ++ "的"), auditModelOmissions := true }

@[legal_model] def statutoryReservationMapping : CnLaw.LegalModel.EnumerationMapping statutorySubjects :=
  { entries := [("组织和工作程序由法律规定",[.organization,.workingProcedure])] }

@[norm_projection] def statutoryReservationProjection : CnLaw.LegalModel.EnumerationProjection statutorySubjects :=
  { relation := .other
    actor := "全国人民代表大会和全国人民代表大会常务委员会", prerequisites := []
    decode := statutoryReservationMapping.decode, auditModelOmissions := true }

/-! ## 共享动作概念的本条解释适配
只提供该法律语境下的动作词义成分，不改变主体、对象、程序及外部事实条件。 -/

@[legal_model] def deputyConductConcepts : CnLaw.LegalModel (Conduct → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk speechVoteBinding.reading
    (fun
      | .speech => [.speak]
      | .vote => [.vote]
      | .other => [])

@[legal_model] def deputyDutyConcepts : CnLaw.LegalModel (Duty → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk deputyDutiesModelBinding.reading
    (fun
      | .observeConstitutionAndLaw => [.comply]
      | .preserveStateSecrets => [.preserveSecret]
      | .assistImplementation => [.assist,.implement]
      | .contactElectingUnit => [.contact]
      | .contactPeople => [.contact]
      | .hearViewsAndRequests => [.hear]
      | .conveyViewsAndRequests => [.convey]
      | .striveToServe => [.serve])


end CnLaw.Semantics.Constitution.DeputyMandate
