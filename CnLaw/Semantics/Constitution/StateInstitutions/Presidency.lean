import CnLaw.Kernel.OfficeHolding
import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Semantics.Constitution.Editions
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Personnel
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.StandingCommitteeTerm

/-!
# 国家主席与副主席（第79—84条）

第79条选举资格与各版届期；第80、81条行权及适用决定；第82条协助与委托；第83条履职终点；第84条缺位处理。
现行2018年来源与1982、2004年任职限制分别保留，缺少具体决定或事实不能推定成立。

## 职权来源、任期与缺位的解释
第79条第2款资格为中国公民、选举权、被选举权和年满四十五周岁四项合取；年龄缺失不归零。
1982及2004年第79条第3款明列连续任职不超过两届；2018删除这部分文字但保留每届任期同全国人大相同。
第80条所列国家主席行为须对应全国人大或常委会的适用决定；不由条文名单推定主席自行决定事项。
第81条部分对外行为附常委会决定条件，并区分全权代表、缔约方及重要协定等外部认定。
第82—84条区分副主席协助、受委托部分代行、履职终点与三种缺位场景；不自动产生普遍代理授权。
回归验证年龄四十五岁边界、缺少选举权以及2018明示上限删除；具体选举、就职、授权与补选事实由调用方核定。
-/

namespace CnLaw.Semantics.Constitution.Presidency

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority CnLaw.Semantics.ComparisonConditions

/-! ## 第79条第1款：由全国人大选举主席、副主席 -/

/-- 选举机关与两职务分别保留；不是主席本人任命副主席。 -/
@[legal_model] def presidentialElection : CnLaw.LegalModel
    (List (CnLaw.Semantics.Shared.ActionVocabulary.Action × OrgId)) :=
  ⟨{ source := constitutionFamily.source .amended2018 79 "1"
        "中华人民共和国主席、副主席由全国人民代表大会选举。"
     methods := [.literal]
     conclusion := "全国人大选举主席、副主席。"
     scopeNote := "实际选举事实、资格及程序另核。" },[(.elect,npcOrgId)]⟩

/-- 国家主席这一具体职位与自然人身份分离。任职档案及代理依据由
OfficeHolding 记录，不把此职位标识直接当作某个现实人员已经当选。 -/
@[legal_model] def presidentOffice : CnLaw.LegalModel CnLaw.OfficeHolding.OfficeId :=
  ⟨{ presidentialElection.reading with
      conclusion := "此标识指国家主席职位，不与副主席或具体任职人员合并。"
      scopeNote := "具体人员的选举、继任或合法代理、期间和资格须另有证据。" },
    ⟨"prc.office.president"⟩⟩

@[legal_model] def presidentialElectionMapping : CnLaw.LegalModel.EnumerationMapping presidentialElection :=
  { entries := [("由全国人民代表大会选举",[(.elect,npcOrgId)])] }

@[norm_projection] def presidentialElectionProjection : CnLaw.LegalModel.EnumerationProjection presidentialElection :=
  { relation := .procedure, focus := .subject "选举中华人民共和国主席、副主席"
    prerequisites := [], decode := fun text => presidentialElectionMapping.decode ("由" ++ text ++ "选举") }

@[legal_model] def presidentialElectionOffices : CnLaw.LegalModel (List Personnel.Office) :=
  ⟨presidentialElection.reading,[.president,.vicePresident]⟩

@[legal_model] def presidentialElectionOfficesMapping : CnLaw.LegalModel.EnumerationMapping presidentialElectionOffices :=
  { entries := [("中华人民共和国主席、副主席",[.president,.vicePresident])] }

@[norm_projection] def presidentialElectionOfficesProjection : CnLaw.LegalModel.EnumerationProjection presidentialElectionOffices :=
  { relation := .procedure, actor := "全国人民代表大会"
    prerequisites := [], decode := fun text => do
      let offices ← text.dropPrefix? "选举"
      presidentialElectionOfficesMapping.decode offices.toString, auditModelOmissions := true }

/-! ## 第79条第2款：选举资格与年龄条件 -/

/-- 法定下限为已满45周岁，以整数计量，比较符为包含等号。出生日期及周岁计算须另有经核实的事实。 -/
@[legal_model] def minimumAge : Bound := ⟨.ge,45,.count,⟨"candidate","completed years of age"⟩⟩

/-- 第79条第2款的四项资格取合取；年龄为已满周岁，缺少年龄或其他资格不能默认为满足。 -/
@[legal_model] def candidate (prcCitizen voteRight standRight : FactStatus) (age : Option Nat) :=
  FactStatus.all [prcCitizen,voteRight,standRight,
    (age.map (fun a => FactStatus.ofBool (minimumAge.holds a))).getD .undetermined]


@[legal_model] def eligibilityBinding : CnLaw.LegalModel (Bound) :=
  ⟨{ source := (constitutionFamily.source .amended2018 (.ordinary 79) "2" "有选举权和被选举权的年满四十五周岁的中华人民共和国公民可以被选为中华人民共和国主席、副主席。"), methods := [.literal]
     conclusion := "年满四十五周岁，包含四十五周岁。"
     scopeNote := "仅年龄门槛，其他资格须独立判断。" },
   minimumAge⟩

@[legal_model] def presidentEligibilityModelBinding : CnLaw.LegalModel (FactStatus → FactStatus → FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := eligibilityBinding.reading.source, methods := [.literal]
     conclusion := "中国公民、有选举权和被选举权、年满四十五周岁四项合取。"
     scopeNote := "实际公民身份、选举权、被选举权和年龄均须认定。" },
   candidate⟩

/-- 四项资格不能以年龄这一项代替；同一结构化抽取将年龄同时列为数量。 -/
@[legal_model, legal_non_action] inductive Qualification where
  | voter | eligibleForElection | ageThreshold (threshold : Nat) | citizen
  deriving DecidableEq, Repr

@[legal_model] def presidentialQualifications : CnLaw.LegalModel (List Qualification) :=
  ⟨presidentEligibilityModelBinding.reading,[.voter,.eligibleForElection,.ageThreshold minimumAge.value,.citizen]⟩

@[legal_model] def presidentialQualificationsMapping : CnLaw.LegalModel.EnumerationMapping presidentialQualifications :=
  { entries := [("有选举权和被选举权的",[.voter,.eligibleForElection]),
    ("年满四十五周岁的",[.ageThreshold 45]),("中华人民共和国公民",[.citizen])] }

@[norm_projection] def presidentialQualificationsProjection : CnLaw.LegalModel.EnumerationProjection presidentialQualifications :=
  { relation := .permission, focus := .subject "可以被选为中华人民共和国主席、副主席"
    prerequisites := ["有选举权和被选举权","年满四十五周岁","中华人民共和国公民"]
    quantityConstraint := some "年满四十五周岁"
    decode := fun text => do
      let rest ← text.dropPrefix? "有选举权和被选举权的"
      let citizenship ← rest.toString.dropPrefix? "年满四十五周岁的"
      let rights ← presidentialQualificationsMapping.decode "有选举权和被选举权的"
      let age ← presidentialQualificationsMapping.decode "年满四十五周岁的"
      let citizen ← presidentialQualificationsMapping.decode citizenship.toString
      return rights ++ age ++ citizen
    auditModelOmissions := true }

@[legal_model] def qualifiedElectionOffices : CnLaw.LegalModel
    (List (CnLaw.Semantics.Shared.ActionVocabulary.Action × Personnel.Office)) :=
  ⟨presidentEligibilityModelBinding.reading,[(.elect,.president),(.elect,.vicePresident)]⟩

@[legal_model] def qualifiedElectionOfficesMapping : CnLaw.LegalModel.EnumerationMapping qualifiedElectionOffices :=
  { entries := [("可以被选为中华人民共和国主席、副主席",[(.elect,.president),(.elect,.vicePresident)])] }

@[norm_projection] def qualifiedElectionOfficesProjection : CnLaw.LegalModel.EnumerationProjection qualifiedElectionOffices :=
  { relation := .permission,
    actor := "有选举权和被选举权的年满四十五周岁的中华人民共和国公民"
    prerequisites := ["有选举权和被选举权","年满四十五周岁","中华人民共和国公民"]
    quantityConstraint := some "年满四十五周岁", decode := qualifiedElectionOfficesMapping.decode,
    auditModelOmissions := true }

/-! ## 第79条第3款：各版届期及连任限制 -/

/-- 同一法律问题只登记一个模型。各版直接引用统一家族中的版别，
构造主法源后以相同方式取明示上限；2018年不明列上限并非无条件连任。
已绑定历史正文，但本条确切沿革组尚未登记，不从条号相同推定。 -/
@[legal_versioned_model]
def termCeilingModel :=
  CnLaw.LegalModel.Versioned.fromEditions constitutionFamily (fun (ceiling : Option Nat) => ceiling) [
    .at .enacted1982 (.ordinary 79) "3"
      "中华人民共和国主席、副主席每届任期同全国人民代表大会每届任期相同，连续任职不得超过两届。"
      (fun source =>
        { source := source, methods := [.literal]
          conclusion := "1982年连续任职不得超过两届。"
          scopeNote := "仅1982年正文上限。" }) (some 2),
    .at .amended2004 (.ordinary 79) "3"
      "中华人民共和国主席、副主席每届任期同全国人民代表大会每届任期相同，连续任职不得超过两届。"
      (fun source =>
        { source := source, methods := [.literal]
          conclusion := "2004年连续任职不得超过两届。"
          scopeNote := "仅2004年正文上限。" }) (some 2),
    .at .amended2018 (.ordinary 79) "3"
      "中华人民共和国主席、副主席每届任期同全国人民代表大会每届任期相同。"
      (fun source =>
        { source := source, methods := [.literal]
          conclusion := "2018年本款未明列连续任职届数上限。"
          scopeNote := "不等于无条件可以连任，也不删除每届任期。" }) none
  ] (namedProjections := [(.amended2018,"termCeilingBinding")])

/-- 仅接收实际绑定且唯一的规则版本，范围由 Kernel 派生。 -/
@[edition_selection]
abbrev Edition := CnLaw.Edition.Selection
  (termCeilingModel.supported)

/-- 仅对已绑定版本查询明示届数上限；内层 none 不表示未建模。 -/
@[legal_model] def consecutiveCeiling (e : Edition) : Option Nat :=
  termCeilingModel.expectedAt e

/-- 仅在所引版本明确上限时比较连续任职届数；无明示上限不推定个案有权连任。 -/
@[legal_model] def satisfiesExpressCeiling (e : Edition) (terms : Nat) :=
  (consecutiveCeiling e).map (fun n => decide (terms ≤ n))

/-- 复用届期相等的一般判断，由本条的解释关联确定适用机关。 -/
@[legal_model] abbrev sameTerm := StandingCommitteeTerm.sameTerm

@[legal_model] def presidentTermLimitModelBinding : CnLaw.LegalModel (Edition → Nat → Option Bool) :=
  ⟨{ source := termCeilingBinding.reading.source, methods := [.literal]
     conclusion := "各版明示连续任职限制分别适用；2018年本款未明列上限。"
     scopeNote := "仅所列版本与条文，不判断实际任职资格。"
     supporting := [⟨(termCeilingModel.ruleAt (CnLaw.Edition.select .enacted1982)).reading.source,.relatedProvision,"1982年明定两届。"⟩,⟨(termCeilingModel.ruleAt (CnLaw.Edition.select .amended2004)).reading.source,.relatedProvision,"2004年保留两届。"⟩] },
   satisfiesExpressCeiling⟩

@[legal_model] def presidentialTermCorrespondenceModelBinding : CnLaw.LegalModel (Nat → Nat → Bool) :=
  ⟨{ source := termCeilingBinding.reading.source, methods := [.literal]
     conclusion := "主席和副主席的每届任期同全国人大每届任期相同。"
     scopeNote := "任期相等，不推定实际起止。" },
   sameTerm⟩

/-- 现行届期相等的对象为主席和副主席；与历史连任上限并非同一数量。 -/
@[legal_model] def correspondingTermOffices : CnLaw.LegalModel (List Personnel.Office) :=
  ⟨presidentialTermCorrespondenceModelBinding.reading,[.president,.vicePresident]⟩

@[legal_model] def correspondingTermOfficesMapping : CnLaw.LegalModel.EnumerationMapping correspondingTermOffices :=
  { entries := [("中华人民共和国主席、副主席",[.president,.vicePresident])] }

@[norm_projection] def correspondingTermOfficesProjection : CnLaw.LegalModel.EnumerationProjection correspondingTermOffices :=
  { relation := .other,
    focus := .subject "每届任期同全国人民代表大会每届任期相同", prerequisites := [],
    decode := correspondingTermOfficesMapping.decode, auditModelOmissions := true }

@[legal_model, legal_non_action] inductive TermCorrespondence where
  | equalDuration deriving DecidableEq, Repr

@[legal_model] def correspondingTermCriterion : CnLaw.LegalModel (List (OrgId × TermCorrespondence)) :=
  ⟨presidentialTermCorrespondenceModelBinding.reading,[(npcOrgId,.equalDuration)]⟩

@[legal_model] def correspondingTermCriterionMapping : CnLaw.LegalModel.EnumerationMapping correspondingTermCriterion :=
  { entries := [("每届任期同全国人民代表大会每届任期相同",[(npcOrgId,.equalDuration)])] }

@[norm_projection] def correspondingTermCriterionProjection : CnLaw.LegalModel.EnumerationProjection correspondingTermCriterion :=
  { relation := .other, actor := "中华人民共和国主席、副主席"
    prerequisites := [], decode := correspondingTermCriterionMapping.decode }

/-! ### 版别与规则绑定的边界回归 -/

-- 现行版已有模型但明文没有上限；不得将未建模版本混为同一个结果。
example : CnLaw.LegalModel.expectedAtEdition? CnLaw.Semantics.Constitution.constitutionFamily
    termCeilingModel.rules .amended2018 = some none := by decide
example : CnLaw.LegalModel.expectedAtEdition? CnLaw.Semantics.Constitution.constitutionFamily
    termCeilingModel.rules .amended1993 = none := by decide
example : CnLaw.LegalModel.expectedAtEdition? CnLaw.Semantics.Constitution.constitutionFamily
    termCeilingModel.rules .amended2004 = some (some 2) := by decide

-- 只保留现行规则，即便补上旧版历史引文，仍不能取得2004版模型。
example : CnLaw.LegalModel.expectedAtEdition? CnLaw.Semantics.Constitution.constitutionFamily
    [{ termCeilingBinding with reading := { termCeilingBinding.reading with
       supporting := [⟨(termCeilingModel.ruleAt (CnLaw.Edition.select .amended2004)).reading.source, .historicalText, "旧版说明"⟩] } }]
    .amended2004 = none := by decide

-- 同版真实的第79条第2款是选举资格，不是第3款的连任上限；
-- 即便法律身份和版本没有变化，错换款号也不能成为这一规则组的案例。
example : CnLaw.LegalModel.ReviewedProvisionChange.coherentGroup
    [(termCeilingModel.ruleAt (CnLaw.Edition.select .enacted1982)),
      { termCeilingBinding with reading := { termCeilingBinding.reading with
        source := eligibilityBinding.reading.source } }] [] = false := by decide

-- 同版重复输入不是授权选择其中之一，也不扩大受限版本范围。
example : CnLaw.LegalModel.expectedAtEdition? CnLaw.Semantics.Constitution.constitutionFamily
    (termCeilingModel.rules ++ [termCeilingBinding]) .amended2018 = none := by decide
example : CnLaw.LegalModel.supportedEditions CnLaw.Semantics.Constitution.constitutionFamily
    termCeilingModel.rules = [.enacted1982, .amended2004, .amended2018] := by decide

/-! ## 第80条：根据有权机关决定实施明列行为 -/

/-- 第80条列举主席按有权机关决定实施的行为；人事任免带有职位参数，不能扩张为任意人员。 -/
@[legal_model, legal_action] inductive Act where
  | promulgate | appointOrRemove (office : Personnel.Office) | awardHonor | issuePardon
  | announceEmergency | announceWarState | issueMobilization
  deriving DecidableEq, Repr

/-- 证据须针对该行为及其对象，并证明有权机关作出了适用的决定。第80条列出决定机关，具体事项上的权限须另查依据。
applicableDecision 是针对实际决定机关、行为和对象的适用证据。机关虽在明列范围内，仍不能凭机关名称代替实际决定。 -/
@[legal_model] def exercise (office : Personnel.Office) (act : Act) (issuer : OrgId)
    (applicableDecision : OrgId → Act → FactStatus) : FactStatus :=
  let listed := match act with
    | .appointOrRemove o => [Personnel.Office.premier,.vicePremier,.stateCouncillor,
        .minister,.commissionDirector,.auditorGeneral,.secretaryGeneral].contains o
    | _ => true
  (FactStatus.ofBool (office == .president && listed && (issuer == npcOrgId || issuer == npcscOrgId))).and
    (applicableDecision issuer act)


@[legal_model] def presidentialActionsModelBinding : CnLaw.LegalModel (Personnel.Office → Act → OrgId → (OrgId → Act → FactStatus) → FactStatus) :=
  ⟨{ source := (constitutionFamily.source .amended2018 (.ordinary 80) "1" "中华人民共和国主席根据全国人民代表大会的决定和全国人民代表大会常务委员会的决定，公布法律，任免国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长，授予国家的勋章和荣誉称号，发布特赦令，宣布进入紧急状态，宣布战争状态，发布动员令。"), methods := [.literal]
     conclusion := "主席根据全国人大或常委会的适用决定实施明列行为。"
     scopeNote := "列出决定机关不等于两机关均有各项决定权；须核对具体事项。"
     externalFacts := ["针对行为及对象的适用决定。"] },
   exercise⟩

/-- 直接列举行为及任免参数，依现有行权模型过滤无对应决定权限的值。 -/
@[legal_model] def presidentialActs : CnLaw.LegalModel (List Act) :=
  CnLaw.LegalModel.mk presidentialActionsModelBinding.reading (([Act.promulgate,.awardHonor,.issuePardon,.announceEmergency,.announceWarState,.issueMobilization] ++
    Personnel.officeUniverse.map Act.appointOrRemove).filter
      (fun act => exercise .president act npcOrgId (fun _ _ => .established) == .established))

@[legal_model] def presidentialActMapping : CnLaw.LegalModel.EnumerationMapping presidentialActs :=
  { entries := [("中华人民共和国主席根据全国人民代表大会的决定和全国人民代表大会常务委员会的决定，公布法律",[.promulgate]), ("任免国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长",[.appointOrRemove .premier,.appointOrRemove .vicePremier,.appointOrRemove .stateCouncillor,.appointOrRemove .minister,.appointOrRemove .commissionDirector,.appointOrRemove .auditorGeneral,.appointOrRemove .secretaryGeneral]),
      ("授予国家的勋章和荣誉称号",[.awardHonor]), ("发布特赦令",[.issuePardon]), ("宣布进入紧急状态",[.announceEmergency]), ("宣布战争状态",[.announceWarState]), ("发布动员令",[.issueMobilization])]
    termsPresent := by simp
    distinctTerms := by simp }


/-- 真实抽取的决定机关短语作为独立条件核验，事项逐项解码。
所列机关不是每项职权的当然决定者；实际决定权限及证据由 exercise 核验。 -/
@[norm_projection] def presidentialActProjection : CnLaw.LegalModel.EnumerationProjection presidentialActs :=
  { relation := .authority,actor := "中华人民共和国主席"
    prerequisites := ["根据全国人民代表大会的决定和全国人民代表大会常务委员会的决定"]
    decode := fun text => do
      let first :: rest := text.splitOn "，" | none
      let firstValues ← presidentialActMapping.decode ("中华人民共和国主席根据全国人民代表大会的决定和全国人民代表大会常务委员会的决定，" ++ first)
      let others ← rest.mapM presidentialActMapping.decode
      return firstValues ++ others.flatten
    auditModelOmissions := true }

/-! ## 第81条：对外职权及相应决定 -/

/-- 区分代表国家、国事活动、接受使节和须常委会决定的代表、条约与重要协定事项。 -/
@[legal_model, legal_action] inductive ForeignAct where
  | representState | conductStateAffairs | receiveEnvoy | dispatchEnvoy | recallEnvoy
  | ratifyTreaty | abrogateTreaty | ratifyAgreement | abrogateAgreement
  deriving DecidableEq, Repr

/-- 第81条的代表身份、外国相对方及协定重要性均须针对具体对象核定，决定也须适用于该行为。
committeeDecision、plenipotentiary、concludedWithForeignState、important 分别核验常委会决定、代表资格、外国缔约和协定重要性，各条件只用于相应动作。 -/
@[legal_model] def foreignPower (office : Personnel.Office) (act : ForeignAct)
    (committeeDecision plenipotentiary concludedWithForeignState important : FactStatus) :=
  (FactStatus.ofBool (office == .president)).and <| match act with
    | .representState | .conductStateAffairs | .receiveEnvoy => .established
    | .dispatchEnvoy | .recallEnvoy => committeeDecision.and plenipotentiary
    | .ratifyTreaty | .abrogateTreaty => committeeDecision.and concludedWithForeignState
    | .ratifyAgreement | .abrogateAgreement => FactStatus.all [committeeDecision,concludedWithForeignState,important]


@[legal_model] def foreignPresidentialActionsModelBinding : CnLaw.LegalModel (Personnel.Office → ForeignAct → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := (constitutionFamily.source .amended2018 (.ordinary 81) "1" "中华人民共和国主席代表中华人民共和国，进行国事活动，接受外国使节；根据全国人民代表大会常务委员会的决定，派遣和召回驻外全权代表，批准和废除同外国缔结的条约和重要协定。"), methods := [.literal]
     conclusion := "代表、国事活动和接受使节与须常委会决定的派遣召回、条约协定事项分列。"
     scopeNote := "全权代表、外国缔约方、协定重要性和决定须针对具体对象认定。" },
   foreignPower⟩

@[legal_model] def foreignActs : CnLaw.LegalModel (List ForeignAct) :=
  CnLaw.LegalModel.mk foreignPresidentialActionsModelBinding.reading [.representState,.conductStateAffairs,.receiveEnvoy,.dispatchEnvoy,.recallEnvoy,.ratifyTreaty,.abrogateTreaty,.ratifyAgreement,.abrogateAgreement]

@[legal_model] def foreignActMapping : CnLaw.LegalModel.EnumerationMapping foreignActs :=
  { entries := [("中华人民共和国主席代表中华人民共和国",[.representState]), ("进行国事活动",[.conductStateAffairs]), ("接受外国使节",[.receiveEnvoy]), ("根据全国人民代表大会常务委员会的决定，派遣和召回驻外全权代表",[.dispatchEnvoy,.recallEnvoy]), ("批准和废除同外国缔结的条约和重要协定",[.ratifyTreaty,.abrogateTreaty,.ratifyAgreement,.abrogateAgreement])] }


/-- 真实抽取显式限定常委会决定仅及后半句的派遣、召回、批准及废除；
分别切分两个分句，不把条件扩张到代表国家和接受外国使节。 -/
@[norm_projection] def foreignActProjection : CnLaw.LegalModel.EnumerationProjection foreignActs :=
  { relation := .authority,actor := "中华人民共和国主席"
    prerequisites := ["根据全国人民代表大会常务委员会的决定（派遣和召回驻外全权代表、批准和废除条约和重要协定）"]
    decode := fun text => do
      let [independent, dependent] := text.splitOn "；" | none
      let first :: others := independent.splitOn "，" | none
      let firstValues ← foreignActMapping.decode ("中华人民共和国主席" ++ first)
      let middle ← others.mapM foreignActMapping.decode
      let dispatch :: treaties := dependent.splitOn "，" | none
      let dispatchValues ← foreignActMapping.decode ("根据全国人民代表大会常务委员会的决定，" ++ dispatch)
      let remaining ← treaties.mapM foreignActMapping.decode
      return firstValues ++ middle.flatten ++ dispatchValues ++ remaining.flatten
    auditModelOmissions := true }

/-- 缺少常委会决定并不影响第一分句的代表国家权限；缺少实际外部证据，
不能认定以常委会决定为前提的派遣及批准已经具备条件。 -/
example : foreignPower .president .representState .undetermined .undetermined .undetermined .undetermined = .established ∧
    foreignPower .president .dispatchEnvoy .undetermined .established .established .established = .undetermined ∧
    foreignPower .president .ratifyAgreement .established .established .established .undetermined = .undetermined := by decide

/-! ## 第82条第1款：副主席协助 -/

/-- 第82条区分协助主席工作与受委托代行主席的部分职权。 -/
@[legal_model] def assistsPresident (helper recipient : Personnel.Office) := helper == .vicePresident && recipient == .president


@[legal_model] def viceAssistanceModelBinding : CnLaw.LegalModel (Personnel.Office → Personnel.Office → Bool) :=
  ⟨{ source := (constitutionFamily.source .amended2018 (.ordinary 82) "1" "中华人民共和国副主席协助主席工作。"), methods := [.literal]
     conclusion := "副主席协助主席工作。"
     scopeNote := "协助并非自动代行职权。" },
   assistsPresident⟩

/-- 协助义务的职务双方分别核验；不能从协助推定有独立代行权。 -/
@[legal_model] def assistantOffice : CnLaw.LegalModel (List Personnel.Office) :=
  ⟨viceAssistanceModelBinding.reading,[.vicePresident]⟩

@[legal_model] def assistantOfficeMapping : CnLaw.LegalModel.EnumerationMapping assistantOffice :=
  { entries := [("中华人民共和国副主席",[.vicePresident])] }

@[norm_projection] def assistantOfficeProjection : CnLaw.LegalModel.EnumerationProjection assistantOffice :=
  { relation := .duty, focus := .subject "协助主席工作"
    prerequisites := [], decode := assistantOfficeMapping.decode }

@[legal_model] def assistantDuty : CnLaw.LegalModel
    (List (CnLaw.Semantics.Shared.ActionVocabulary.Action × Personnel.Office)) :=
  ⟨viceAssistanceModelBinding.reading,
    ([Personnel.Office.president].filter (assistsPresident .vicePresident)).map (fun o => (.assist,o))⟩

@[legal_model] def assistantDutyMapping : CnLaw.LegalModel.EnumerationMapping assistantDuty :=
  { entries := [("协助主席工作",[(.assist,.president)])] }

@[norm_projection] def assistantDutyProjection : CnLaw.LegalModel.EnumerationProjection assistantDuty :=
  { relation := .duty, actor := "中华人民共和国副主席"
    prerequisites := [], decode := assistantDutyMapping.decode,
    wrongActors := ["中华人民共和国主席"] }

/-! ## 第82条第2款：受委托代行部分职权 -/

/-- 要求副主席受主席委托且在部分授权范围内；缺委托或范围事实不自动转为一般代行权。 -/
@[legal_model] def entrustedExercise (office entrustingOffice : Personnel.Office) (entrusted withinPartialScope : FactStatus) :=
  FactStatus.all [.ofBool (office == .vicePresident && entrustingOffice == .president), entrusted, withinPartialScope]


@[legal_model] def delegatedPresidentPowerModelBinding : CnLaw.LegalModel (Personnel.Office → Personnel.Office → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := (constitutionFamily.source .amended2018 (.ordinary 82) "2" "中华人民共和国副主席受主席的委托，可以代行主席的部分职权。"), methods := [.literal]
     conclusion := "副主席受主席委托可代行部分职权。"
     scopeNote := "委托及范围须另有证据。" },
   entrustedExercise⟩

/-- 代行权限不是独立或全面的权力。委托的职务与部分职权范围
分别建模，即使有委托也不能推定超越范围的行为合法。 -/
@[legal_model, legal_non_action] inductive DelegationElement where
  | entrustingOffice (office : Personnel.Office) | partialScope deriving DecidableEq, Repr

@[legal_model] def delegatedOffice : CnLaw.LegalModel (List Personnel.Office) :=
  ⟨delegatedPresidentPowerModelBinding.reading,[.vicePresident]⟩

@[legal_model] def delegatedOfficeMapping : CnLaw.LegalModel.EnumerationMapping delegatedOffice :=
  { entries := [("中华人民共和国副主席",[.vicePresident])] }

@[norm_projection] def delegatedOfficeProjection : CnLaw.LegalModel.EnumerationProjection delegatedOffice :=
  { relation := .permission, focus := .subject "代行主席的部分职权"
    prerequisites := ["受主席的委托"], decode := delegatedOfficeMapping.decode }

@[legal_model] def delegationElements : CnLaw.LegalModel (List DelegationElement) :=
  ⟨delegatedPresidentPowerModelBinding.reading,[.entrustingOffice .president,.partialScope]⟩

@[legal_model] def delegationElementsMapping : CnLaw.LegalModel.EnumerationMapping delegationElements :=
  { entries := [("受主席的委托",[.entrustingOffice .president]),("可以代行主席的部分职权",[.partialScope])] }

@[norm_projection] def delegationElementsProjection : CnLaw.LegalModel.EnumerationProjection delegationElements :=
  { relation := .permission, actor := "中华人民共和国副主席"
    prerequisites := ["受主席的委托"], decode := fun text => do
      let entruster ← delegationElementsMapping.decode "受主席的委托"
      let scope ← delegationElementsMapping.decode ("可以" ++ text)
      return entruster ++ scope
    auditModelOmissions := true }

@[legal_model] def delegationAction : CnLaw.LegalModel
    (List (CnLaw.Semantics.Shared.ActionVocabulary.Action × Personnel.Office)) :=
  ⟨delegatedPresidentPowerModelBinding.reading,[(.exerciseDelegatedAuthority,.president)]⟩

@[legal_model] def delegationActionMapping : CnLaw.LegalModel.EnumerationMapping delegationAction :=
  { entries := [("代行主席的部分职权",[(.exerciseDelegatedAuthority,.president)])] }

@[norm_projection] def delegationActionProjection : CnLaw.LegalModel.EnumerationProjection delegationAction :=
  { relation := .permission, actor := "中华人民共和国副主席"
    prerequisites := ["受主席的委托"], decode := delegationActionMapping.decode }

example : entrustedExercise .vicePresident .president .established .undetermined = .undetermined ∧
    entrustedExercise .vicePresident .president .established .negated = .negated := by decide

/-! ## 第83条：履职延续终点 -/

/-- 第83条以新一届全国人大选出的主席、副主席就职作为上一届继续行使职权的终点。
successorElectedByNextNpcAndInOffice 表示继任者由下届人大选出并已就职两个事实的共同认定，否定时才得到延续判断。 -/
@[legal_model] def continuesUntilInauguration (successorElectedByNextNpcAndInOffice : FactStatus) :=
  successorElectedByNextNpcAndInOffice.not


@[legal_model] def presidentContinuanceModelBinding : CnLaw.LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := (constitutionFamily.source .amended2018 (.ordinary 83) "1" "中华人民共和国主席、副主席行使职权到下届全国人民代表大会选出的主席、副主席就职为止。"), methods := [.literal]
     conclusion := "下届人大选出的主席、副主席就职为继续行权终点。"
     scopeNote := "继任者选出且就职须核定。" },
   continuesUntilInauguration⟩

/-- 第83条两职务共同受延续终点限制。主席与副主席是职务，
其中主席职位机关复用已有身份，不在此新造机关。 -/
@[legal_model] def continuingOffices : CnLaw.LegalModel (List Personnel.Office) :=
  ⟨presidentContinuanceModelBinding.reading,[.president,.vicePresident]⟩

@[legal_model] def continuingOfficesMapping : CnLaw.LegalModel.EnumerationMapping continuingOffices :=
  { entries := [("中华人民共和国主席、副主席",[.president,.vicePresident])] }

@[norm_projection] def continuingOfficesProjection : CnLaw.LegalModel.EnumerationProjection continuingOffices :=
  { relation := .other
    focus := .subject "行使职权到下届全国人民代表大会选出的主席、副主席就职为止"
    prerequisites := [], proceduralTiming := some "到下届全国人民代表大会选出的主席、副主席就职为止",
    decode := continuingOfficesMapping.decode, auditModelOmissions := true }

/-- 终点包含选举主体、下届届别及两职务就职；该事件是否真实独立判断。 -/
@[legal_model, legal_non_action] inductive ContinuanceElement where
  | continuingAuthority | electionByNextCongress | successorsInOffice
  deriving DecidableEq, Repr

@[legal_model] def continuanceElements : CnLaw.LegalModel (List ContinuanceElement) :=
  ⟨presidentContinuanceModelBinding.reading,
    [.continuingAuthority,.electionByNextCongress,.successorsInOffice]⟩

@[legal_model] def continuanceElementsMapping : CnLaw.LegalModel.EnumerationMapping continuanceElements :=
  { entries := [("行使职权",[.continuingAuthority]),("到下届全国人民代表大会选出的",[.electionByNextCongress]),
    ("主席、副主席就职为止",[.successorsInOffice])] }

@[norm_projection] def continuanceElementsProjection : CnLaw.LegalModel.EnumerationProjection continuanceElements :=
  { relation := .other, actor := "中华人民共和国主席、副主席"
    prerequisites := [], proceduralTiming := some "到下届全国人民代表大会选出的主席、副主席就职为止",
    decode := fun text => do
      let rest ← text.dropPrefix? "行使职权"
      let last ← rest.toString.dropPrefix? "到下届全国人民代表大会选出的"
      let exercise ← continuanceElementsMapping.decode "行使职权"
      let election ← continuanceElementsMapping.decode "到下届全国人民代表大会选出的"
      let offices ← continuanceElementsMapping.decode last.toString
      return exercise ++ election ++ offices
    auditModelOmissions := true }

@[legal_model] def continuanceActions : CnLaw.LegalModel
    (List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  ⟨presidentContinuanceModelBinding.reading,[.exerciseAuthority,.elect,.takeOffice]⟩

@[legal_model] def continuanceActionsMapping : CnLaw.LegalModel.EnumerationMapping continuanceActions :=
  { entries := [("行使职权到下届全国人民代表大会选出的主席、副主席就职为止",
    [.exerciseAuthority,.elect,.takeOffice])] }

@[norm_projection] def continuanceActionsProjection : CnLaw.LegalModel.EnumerationProjection continuanceActions :=
  { relation := .other, actor := "中华人民共和国主席、副主席"
    prerequisites := [], proceduralTiming := some "到下届全国人民代表大会选出的主席、副主席就职为止",
    decode := continuanceActionsMapping.decode }

/-! ## 第84条：缺位、继任、补选及代理 -/

/-- 区分副主席继任、补选副主席、同时补选两者及常委会委员长暂时代理。类别不能以单纯主席缺位代替两个职位均缺位。 -/
@[legal_model, legal_action] inductive VacancyStep where | viceSucceeds | electVice | electBoth | chairActsTemporarily
  deriving DecidableEq, Repr

/-- 第84条临时代行主席职位者为全国人大常委会委员长；末项输入指主席、副主席均缺位时的补选。
presidentVacant、viceVacant 分别描述两个职务是否缺位，electionPending 仅限制两者缺位时的临时代理；未知具体缺位事实保留未定。 -/
@[legal_model] def vacancyStep (step : VacancyStep) (presidentVacant viceVacant electionPending : FactStatus) :=
  match step with
  | .viceSucceeds => presidentVacant.and viceVacant.not
  | .electVice => viceVacant.and presidentVacant.not
  | .electBoth => presidentVacant.and viceVacant
  | .chairActsTemporarily => FactStatus.all [presidentVacant,viceVacant,electionPending]


@[legal_model] def presidentialVacancyModelBinding : CnLaw.LegalModel (VacancyStep → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := (constitutionFamily.source .amended2018 (.ordinary 84) "1" "中华人民共和国主席缺位的时候，由副主席继任主席的职位。"), methods := [.literal]
     conclusion := "区分主席缺位、副主席缺位与两者缺位时的继任、补选、暂时代理。"
     scopeNote := "具体缺位与补选是否已完成为外部事实。"
     supporting := [⟨(constitutionFamily.source .amended2018 (.ordinary 84) "2" "中华人民共和国副主席缺位的时候，由全国人民代表大会补选。"),.relatedProvision,"副主席缺位。"⟩,⟨(constitutionFamily.source .amended2018 (.ordinary 84) "3" "中华人民共和国主席、副主席都缺位的时候，由全国人民代表大会补选；在补选以前，由全国人民代表大会常务委员会委员长暂时代理主席职位。"),.relatedProvision,"两者均缺位及暂时代理。"⟩] },
   vacancyStep⟩

@[legal_model] def vacancySteps : CnLaw.LegalModel (List VacancyStep) :=
  CnLaw.LegalModel.mk presidentialVacancyModelBinding.reading [.viceSucceeds,.electVice,.electBoth,.chairActsTemporarily]

@[legal_model] def vacancyStepMapping : CnLaw.LegalModel.EnumerationMapping vacancySteps :=
  { entries := [("由副主席继任主席的职位",[.viceSucceeds]), ("由全国人民代表大会补选",[.electVice,.electBoth]), ("由全国人民代表大会常务委员会委员长暂时代理主席职位",[.chairActsTemporarily])] }


/-- 主席缺位时的继任不同于补选和临时代理；原文指副主席继任主席职位。 -/
@[legal_model] def successionStep : CnLaw.LegalModel (List VacancyStep) :=
  ⟨presidentialVacancyModelBinding.reading,[.viceSucceeds]⟩

@[legal_model] def successionStepMapping : CnLaw.LegalModel.EnumerationMapping successionStep :=
  { entries := [("由副主席继任主席的职位",[.viceSucceeds])] }

@[norm_projection] def successionStepProjection : CnLaw.LegalModel.EnumerationProjection successionStep :=
  { relation := .procedure, actor := "中华人民共和国副主席"
    prerequisites := ["中华人民共和国主席缺位"], decode := fun text =>
      successionStepMapping.decode ("由副主席" ++ text) }

/-- 副主席缺位的补选由全国人大进行；本条语义既确定补选职务，
也确定能够补选的机关，不能用单一缺位替代两职务均缺位。 -/
@[legal_model] def viceVacancyElection : CnLaw.LegalModel (List (VacancyStep × OrgId)) :=
  ⟨{ presidentialVacancyModelBinding.reading with
      source := constitutionFamily.source .amended2018 84 "2"
        "中华人民共和国副主席缺位的时候，由全国人民代表大会补选。"
      supporting := [], conclusion := "副主席缺位时由全国人大补选。" },[(.electVice,npcOrgId)]⟩

@[legal_model] def viceVacancyElectionMapping : CnLaw.LegalModel.EnumerationMapping viceVacancyElection :=
  { entries := [("由全国人民代表大会补选",[(.electVice,npcOrgId)])] }

@[norm_projection] def viceVacancyElectionProjection : CnLaw.LegalModel.EnumerationProjection viceVacancyElection :=
  { relation := .procedure, focus := .subject "补选副主席"
    prerequisites := ["中华人民共和国副主席缺位"], decode := fun text =>
      viceVacancyElectionMapping.decode ("由" ++ text ++ "补选") }

@[legal_model, legal_non_action] inductive VacancyCondition where
  | officeVacant (office : Personnel.Office) | beforeReplacementElection
  deriving DecidableEq, Repr

@[legal_model] def successionRequirements : CnLaw.LegalModel (List VacancyCondition) :=
  ⟨successionStep.reading,[.officeVacant .president]⟩

@[legal_model] def successionRequirementsMapping : CnLaw.LegalModel.EnumerationMapping successionRequirements :=
  { entries := [("中华人民共和国主席缺位的时候",[.officeVacant .president])] }

@[norm_projection] def successionRequirementsProjection : CnLaw.LegalModel.EnumerationProjection successionRequirements :=
  { relation := .procedure, actor := "中华人民共和国副主席"
    prerequisites := ["中华人民共和国主席缺位"], decode := fun text => do
      guard (text == "继任主席的职位")
      successionRequirementsMapping.decode "中华人民共和国主席缺位的时候" }

@[legal_model] def viceVacancyRequirements : CnLaw.LegalModel (List VacancyCondition) :=
  ⟨viceVacancyElection.reading,[.officeVacant .vicePresident]⟩

@[legal_model] def viceVacancyRequirementsMapping : CnLaw.LegalModel.EnumerationMapping viceVacancyRequirements :=
  { entries := [("中华人民共和国副主席缺位的时候",[.officeVacant .vicePresident])] }

@[norm_projection] def viceVacancyRequirementsProjection : CnLaw.LegalModel.EnumerationProjection viceVacancyRequirements :=
  { relation := .procedure, actor := "全国人民代表大会"
    prerequisites := ["中华人民共和国副主席缺位"], decode := fun text => do
      guard (text == "补选副主席")
      viceVacancyRequirementsMapping.decode "中华人民共和国副主席缺位的时候" }

@[legal_model] def jointVacancyElection : CnLaw.LegalModel (List (VacancyStep × OrgId)) :=
  ⟨{ presidentialVacancyModelBinding.reading with
      source := constitutionFamily.source .amended2018 84 "3"
        "中华人民共和国主席、副主席都缺位的时候，由全国人民代表大会补选；在补选以前，由全国人民代表大会常务委员会委员长暂时代理主席职位。"
      supporting := [], conclusion := "主席、副主席都缺位时由全国人大补选。" },[(.electBoth,npcOrgId)]⟩

@[legal_model] def jointVacancyElectionMapping : CnLaw.LegalModel.EnumerationMapping jointVacancyElection :=
  { entries := [("由全国人民代表大会补选",[(.electBoth,npcOrgId)])] }

@[norm_projection] def jointVacancyElectionProjection : CnLaw.LegalModel.EnumerationProjection jointVacancyElection :=
  { relation := .procedure, focus := .subject "补选主席、副主席"
    prerequisites := ["中华人民共和国主席、副主席都缺位"], decode := fun text =>
      jointVacancyElectionMapping.decode ("由" ++ text ++ "补选") }

@[legal_model] def jointVacancyRequirements : CnLaw.LegalModel (List VacancyCondition) :=
  ⟨jointVacancyElection.reading,[.officeVacant .president,.officeVacant .vicePresident]⟩

@[legal_model] def jointVacancyRequirementsMapping : CnLaw.LegalModel.EnumerationMapping jointVacancyRequirements :=
  { entries := [("中华人民共和国主席、副主席都缺位的时候",[.officeVacant .president,.officeVacant .vicePresident])] }

@[norm_projection] def jointVacancyRequirementsProjection : CnLaw.LegalModel.EnumerationProjection jointVacancyRequirements :=
  { relation := .procedure, actor := "全国人民代表大会"
    prerequisites := ["中华人民共和国主席、副主席都缺位"], decode := fun text => do
      guard (text == "补选主席、副主席")
      jointVacancyRequirementsMapping.decode "中华人民共和国主席、副主席都缺位的时候"
    auditModelOmissions := true }

/-- 临时代行者为委员长职务而非常委会集体。第二项实际抽取引文节录仅含
补选以前的临时代行句；两职务均缺位来自该款前句，仍明确核验结构化先决条件。 -/
@[legal_model] def temporaryPresidency : CnLaw.LegalModel
    (List (CnLaw.Semantics.Shared.ActionVocabulary.Action × Personnel.Office)) :=
  ⟨{ jointVacancyElection.reading with
      source := constitutionFamily.source .amended2018 84 "3"
        "在补选以前，由全国人民代表大会常务委员会委员长暂时代理主席职位。"
      conclusion := "两职务均缺位且补选前，由常委会委员长暂时代理主席职位。"
      supporting := [⟨jointVacancyElection.reading.source,.relatedProvision,"同款两职务缺位条件。 "⟩] },
    [(.actTemporarily,.president)]⟩

@[legal_model] def temporaryPresidencyMapping : CnLaw.LegalModel.EnumerationMapping temporaryPresidency :=
  { entries := [("由全国人民代表大会常务委员会委员长暂时代理主席职位",[(.actTemporarily,.president)])] }

@[norm_projection] def temporaryPresidencyProjection : CnLaw.LegalModel.EnumerationProjection temporaryPresidency :=
  { relation := .procedure, focus := .subject "暂时代理主席职位"
    prerequisites := ["主席、副主席都缺位","在补选以前"], proceduralTiming := some "在补选以前"
    decode := fun text => temporaryPresidencyMapping.decode ("由" ++ text ++ "暂时代理主席职位") }

@[legal_model] def temporaryPresidencyTiming : CnLaw.LegalModel (List VacancyCondition) :=
  ⟨temporaryPresidency.reading,[.beforeReplacementElection]⟩

@[legal_model] def temporaryPresidencyTimingMapping : CnLaw.LegalModel.EnumerationMapping temporaryPresidencyTiming :=
  { entries := [("在补选以前",[.beforeReplacementElection])] }

@[norm_projection] def temporaryPresidencyTimingProjection : CnLaw.LegalModel.EnumerationProjection temporaryPresidencyTiming :=
  { relation := .procedure, actor := "全国人民代表大会常务委员会委员长"
    prerequisites := ["主席、副主席都缺位","在补选以前"], proceduralTiming := some "在补选以前"
    decode := fun text => do
      guard (text == "暂时代理主席职位")
      temporaryPresidencyTimingMapping.decode "在补选以前" }

/-! ## 模型回归 -/

-- 四项资格皆已成立且年龄45足岁，包含法定边界。
example : candidate .established .established .established (some 45) = .established := by decide

-- 年龄达到门槛但选举权已被否定，不满足合取资格。
example : candidate .established .negated .established (some 45) = .negated := by decide

-- 2018版删除明示连续上限，不表示所有任职事实与程序已合法。
example : consecutiveCeiling (CnLaw.Edition.select .amended2018) = none := by decide

/-! ## 共享动作概念的本条解释适配
只提供该法律语境下的动作词义成分，不改变主体、对象、程序及外部事实条件。 -/

@[legal_model] def presidentialActionConcepts : CnLaw.LegalModel (Act → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk presidentialActionsModelBinding.reading
    (fun
      | .promulgate => [.publish]
      | .appointOrRemove _ => [.appoint,.remove]
      | .awardHonor => [.award]
      | .issuePardon => [.issue,.pardon]
      | .announceEmergency => [.announce]
      | .announceWarState => [.announce]
      | .issueMobilization => [.issue,.mobilize])

@[legal_model] def foreignActionConcepts : CnLaw.LegalModel (ForeignAct → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk foreignPresidentialActionsModelBinding.reading
    (fun
      | .representState => [.represent]
      | .conductStateAffairs => [.conduct]
      | .receiveEnvoy => [.receive]
      | .dispatchEnvoy => [.dispatch]
      | .recallEnvoy => [.recall]
      | .ratifyTreaty => [.approve]
      | .abrogateTreaty => [.abrogate]
      | .ratifyAgreement => [.approve]
      | .abrogateAgreement => [.abrogate])

@[legal_model] def vacancyActionConcepts : CnLaw.LegalModel (VacancyStep → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk presidentialVacancyModelBinding.reading
    (fun
      | .viceSucceeds => [.succeed]
      | .electVice => [.elect]
      | .electBoth => [.elect]
      | .chairActsTemporarily => [.actTemporarily])


end CnLaw.Semantics.Constitution.Presidency
