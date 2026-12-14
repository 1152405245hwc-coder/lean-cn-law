import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.Editions
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Semantics.Shared.NumericBounds

/-!
# 监察委员会的宪法设立、条文沿革及主任任期（第124条）

法源范围：1982年宪法的2004及2018修正版本、2018年宪法修正案第52条。
旧版、修正案及现行版本的出处分别登记；不把修正案日期与另行制定法律的日期混同。

1. 2004年第124条第1款是人民法院设立条文；2018年该内容移至第129条第1款，
   同时新增第124条第1款规定国家及地方监察委员会的设立。
   courtRenumbering 验证旧法院条款的后继地址及新增监察条款没有旧前驱；
   amendmentDateBoundary 验证2018年3月10日与11日的版本选择边界。
2. 2018年第124条主任任期：各级主任每届任期与本级人大相同；
   连续不超过两届的明文限制仅针对国家监察委员会主任。
   nationalTerm_iff、localTerm_iff 分别证明两种层级的判断条件。

建模边界：条文沿革只表示已核实的两个变动，不声称完整编码第52条的全部修正动作。
设立机关不能自行推出具体监察权限；权限事项、地域、行权程序及适用法律需另有法源。
历史正文已用于版本见证，但未取得经审核的历史结构化 Norm，不将文本见证写成完整对照。

## 版本选择和证明的精确范围
2018年修正案第52条的增加章节动作与旧法院条款被移至第129条须分别记录；
同一条号在新版含义已经变化，不能仅凭数字相同建立继受关系。与旧法院条款区分的新增第124条首款不具有该旧前驱。
版本定理在3月10日与11日边界核对旧新版本，非关于每个历史版本的选择完备性定理。
第124条主任届期模型以实际已核定的层级和届数为输入，国家监察委员会主任还受连续两届限制；
地方主任未在本款获得同样明文限制，不表示其他法律均无此类规定。具体监察权限须另查普通法律。
-/
namespace CnLaw.Semantics.Constitution.SupervisionCommissions

open CnLaw CnLaw.TemporalValidity CnLaw.Semantics.OrganizationAuthority

/-! ## 第124条第1款：监察机关设立与旧法院条款移位 -/

/-- 第52条的两项可追踪变动：原法院条文移位（保留其后继），以及监察机关设立条文新增。
事件仅记录旧法院条款移至129和新监察条款首款增设这两个已核实变化，非整个修正案的完整动作列表。 -/
@[legal_model] def amendment : CnLaw.Edition.Event :=
  { id := "constitution-2018-amendment-52", kind := .amendment, decided := 20180311, effective := 20180311
    source := "https://www.cac.gov.cn/2018-03/11/c_1122521245.htm"
    oldEditions := [edition2004.corpusId], newEditions := [edition2018.corpusId]
    changes := [⟨[edition2004.position (.ordinary 124) [1]], [edition2018.position (.ordinary 129) [1]]⟩,
                ⟨[], [edition2018.position (.ordinary 124) [1]]⟩] }


@[legal_model] def supervisionEnactmentModelBinding :=
  CnLaw.LegalModel.mk
    { source := (constitutionFamily.source .amended2018 (.ordinary 124) "1" "中华人民共和国设立国家监察委员会和地方各级监察委员会。"), methods := [.literal]
      conclusion := "2018修正案增加监察委员会条文，原第124条法院条文移至第129条。"
      scopeNote := "只表示已核实修正动作和版本，不由机构设立推定具体权限。"
      supporting := [⟨(constitutionFamily.source .amended2004 (.ordinary 124) "1" "中华人民共和国设立最高人民法院、地方各级人民法院和军事法院等专门人民法院。"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨(constitutionFamily.source .amended2018 (.ordinary 129) "1" "中华人民共和国设立最高人民法院、地方各级人民法院和军事法院等专门人民法院。"),.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨({ provision := ⟨.pending "constitution-amendment-2018" "中华人民共和国宪法修正案","2018-03-11",(.ordinary 52),"1"⟩, quotation := "宪法第三章“国家机构”中增加一节，作为第七节“监察委员会”；增加五条，分别作为第一百二十三条至第一百二十七条。内容如下：" } : CnLaw.LawSource.SourceText),.relatedProvision,"同一判断所涉独立条文。"⟩] }
    ((amendment))

/-- 本专题只选择经核对的2004、2018版，不扩展到未纳入本模型的其他历史正文。 -/
@[legal_model] def supervisionVersionAt (day : Day) : CnLaw.Edition.Lookup :=
  constitutionFamily.textAt [.amended2004, .amended2018] day

@[legal_model] def supervisionVersionBinding :=
  CnLaw.LegalModel.mk
    { source := ({ provision := ⟨.pending "constitution-amendment-2018" "中华人民共和国宪法修正案","2018-03-11",(.ordinary 52),"1"⟩, quotation := "宪法第三章“国家机构”中增加一节，作为第七节“监察委员会”；增加五条，分别作为第一百二十三条至第一百二十七条。内容如下：" } : CnLaw.LawSource.SourceText), methods := [.historical,.literal]
      conclusion := "据已核对的修正案通过施行日，在2004版与2018版之间选择适用版别。"
      scopeNote := "依既有版别元数据，只对本专题选入的两个版本及修正时间边界作判断。"
      supporting := [⟨(constitutionFamily.source .amended2004 (.ordinary 124) "1" "中华人民共和国设立最高人民法院、地方各级人民法院和军事法院等专门人民法院。"),.relatedProvision,"修正前法院条文。"⟩,
        ⟨supervisionEnactmentModelBinding.reading.source,.relatedProvision,"修正后新增监察条文。"⟩] }
    supervisionVersionAt

/-- 修正案通过施行的日期边界：前一日选旧版，当日选新版。 -/
theorem amendmentDateBoundary : supervisionVersionAt 20180310 = .unique edition2004 ∧
    supervisionVersionAt 20180311 = .unique edition2018 := by decide

/-- 新增监察条款并非旧法院条款的后继；两版相同条号不能自动认定为同一条款。 -/
theorem courtRenumbering : amendment.successors (edition2004.position (.ordinary 124) [1]) = [edition2018.position (.ordinary 129) [1]] ∧
    amendment.predecessors (edition2018.position (.ordinary 124) [1]) = [] := by decide

/-- 明确新增与未记录并非同一状态：新增有记录的空前驱，其他未知条文没有沿革记录。 -/
example : amendment.origins? (edition2018.position (.ordinary 124) [1]) = some [] ∧
    amendment.origins? (edition2018.position (.ordinary 125) [1]) = none := by decide

/-- 错版或错摘要的同号条款不是这条法院后继记录的有效输入。 -/
example : amendment.successors? (edition2018.position (.ordinary 124) [1]) = none ∧
    amendment.successors? { (edition2004.position (.ordinary 124) [1]) with sha256 := "wrong" } = none := by decide

/-! ## 第124条第2—5款：监察委员会职务组成

单数“主任”按一席理解；“若干人”未给出确定人数。数量与职务合并映射，
不能仅核对三个职务名而丢失人数表述。
-/

@[legal_model, legal_non_action] inductive Seat where
  | director | deputyDirector | member deriving DecidableEq, Repr

@[legal_model] def commissionComposition : LegalModel (List (Seat × Option Nat)) :=
  ⟨{ source := constitutionFamily.source .amended2018 124 "2" "监察委员会由下列人员组成："
     methods := [.literal,.systematic]
     conclusion := "主任按单数职务读为一席；副主任、委员人数未确定。"
     scopeNote := "不是实际在任名单，也不从若干推出具体人数。"
     supporting := [
       ⟨constitutionFamily.source .amended2018 124 "3" "主任，",.relatedProvision,"主任职务。 "⟩,
       ⟨constitutionFamily.source .amended2018 124 "4" "副主任若干人，",.relatedProvision,"副主任人数。 "⟩,
       ⟨constitutionFamily.source .amended2018 124 "5" "委员若干人。",.relatedProvision,"委员人数。 "⟩] },
   [(.director,some 1),(.deputyDirector,none),(.member,none)]⟩

@[legal_model] def commissionCompositionMapping : LegalModel.EnumerationMapping commissionComposition :=
  { entries := [("主任，",[(.director,some 1)]),("副主任若干人",[(.deputyDirector,none)]),
    ("委员若干人",[(.member,none)])] }

@[norm_projection] def commissionCompositionProjection : LegalModel.EnumerationProjection commissionComposition :=
  { relation := .procedure, actor := "监察委员会", prerequisites := []
    decode := fun text => do
      let initial ← text.dropPrefix? "由"
      let terms ← initial.toString.dropSuffix? "组成"
      LegalModel.decodeCoveredClauses "、" (fun token =>
        commissionCompositionMapping.decode (if token == "主任" then "主任，" else token)) terms.toString
    auditModelOmissions := true }

@[legal_model] def directorSeat : LegalModel (List (Seat × Option Nat)) :=
  ⟨{ commissionComposition.reading with source := constitutionFamily.source .amended2018 124 "3" "主任，" },
   [(.director,some 1)]⟩

@[legal_model] def directorSeatMapping : LegalModel.EnumerationMapping directorSeat :=
  { entries := [("主任，",[(.director,some 1)])] }

@[norm_projection] def directorSeatProjection : LegalModel.EnumerationProjection directorSeat :=
  { relation := .procedure, actor := "监察委员会", prerequisites := []
    decode := fun text => do
      let term ← text.dropPrefix? "组成人员包括"
      directorSeatMapping.decode (if term.toString == "主任" then "主任，" else term.toString) }

@[legal_model] def deputySeat : LegalModel (List (Seat × Option Nat)) :=
  ⟨{ commissionComposition.reading with source := constitutionFamily.source .amended2018 124 "4" "副主任若干人，" },
   [(.deputyDirector,none)]⟩

@[legal_model] def deputySeatMapping : LegalModel.EnumerationMapping deputySeat :=
  { entries := [("副主任若干人",[(.deputyDirector,none)])] }

@[norm_projection] def deputySeatProjection : LegalModel.EnumerationProjection deputySeat :=
  { relation := .procedure, actor := "监察委员会", prerequisites := []
    decode := fun text => do
      let term ← text.dropPrefix? "组成人员包括"
      deputySeatMapping.decode (term.toString) }

@[legal_model] def memberSeat : LegalModel (List (Seat × Option Nat)) :=
  ⟨{ commissionComposition.reading with source := constitutionFamily.source .amended2018 124 "5" "委员若干人。" },
   [(.member,none)]⟩

@[legal_model] def memberSeatMapping : LegalModel.EnumerationMapping memberSeat :=
  { entries := [("委员若干人",[(.member,none)])] }

@[norm_projection] def memberSeatProjection : LegalModel.EnumerationProjection memberSeat :=
  { relation := .procedure, actor := "监察委员会", prerequisites := []
    decode := fun text => do
      let term ← text.dropPrefix? "组成人员包括"
      memberSeatMapping.decode (term.toString) }

/-! ## 第124条第6款：主任届期及连任限制 -/

/-- 第124条：国家和地方各级主任的每届任期与本级人大届期相同；仅国家监察委员会
主任在本条有连续两届的上限。参数为已经核定的连续届数，不判断个案选举或任命效力。 -/
@[legal_model, legal_non_action] inductive Level where
  | national | local
  deriving DecidableEq, Repr

/-- 第124条主任任期与本级人大相同，国家监察委员会主任连续任职另受两届限制。
level 确定国家或地方层级，directorTerm、congressTerm 采用同一届期长度口径，consecutiveTerms 表示已核定的连续届数。只有国家层级附两届限制。 -/
@[legal_model] def directorTermWithinArt124 (level : Level) (directorTerm congressTerm consecutiveTerms : Nat) : Prop :=
  directorTerm = congressTerm ∧ (level = .national → consecutiveTerms ≤ 2)


@[legal_model] def supervisionDirectorTermModelBinding :=
  CnLaw.LegalModel.mk
    { source := (constitutionFamily.source .amended2018 (.ordinary 124) "6" "监察委员会主任每届任期同本级人民代表大会每届任期相同。国家监察委员会主任连续任职不得超过两届。"), methods := [.literal]
      conclusion := "监察委员会主任每届任期同本级人大，国家监察委员会主任连续任职不得超过两届。"
      scopeNote := "两届限制仅国家监察委员会主任；个案职位及届数另查。" }
    ((directorTermWithinArt124))

/-- 设立条文明列国家和地方监察委员会；层级映射不自行推出主任任职事实。 -/
@[legal_model] def supervisionLevels : CnLaw.LegalModel (List Level) :=
  ⟨{ source := supervisionEnactmentModelBinding.reading.source, methods := [.literal]
     conclusion := "宪法明列国家及地方各级监察委员会两类层级。"
     scopeNote := "地方层级内具体机关及主任身份仍需核定。" }, [.national,.local]⟩
@[legal_model] def supervisionLevelMapping : CnLaw.LegalModel.EnumerationMapping supervisionLevels :=
  { entries := [("国家监察委员会",[.national]), ("地方各级监察委员会",[.local])] }

/-- 国家监察委员会主任：每届任期相等与连续届数上限为合取条件。 -/
theorem nationalTerm_iff (d c n : Nat) :
    directorTermWithinArt124 .national d c n ↔ d = c ∧ n ≤ 2 := by
  simp [directorTermWithinArt124]

/-- 地方监察委员会主任：本款不明定连续届数上限；并不排除其他适用法律。 -/
theorem localTerm_iff (d c n : Nat) :
    directorTermWithinArt124 .local d c n ↔ d = c := by
  simp [directorTermWithinArt124]

/-- 两种层级映射到已登记组织身份或类别，不重复定义机关。 -/
@[legal_model] def supervisionLevelRef : Level → Option CnLaw.Organization.OrgRef
  | .national => some (.organization nationalSupervisionCommissionOrgId)
  | .local => some (.organizationType localSupervisionType)

@[legal_model, legal_organization_use] def supervisionLevelRefs :
    CnLaw.Organization.OrganizationReferences supervisionLevelMapping :=
  ⟨supervisionLevelRef⟩

/-! ## 设立、组成标题及主任届期的实际抽取对照 -/
open CnLaw.Semantics.Shared.ActionVocabulary (Action)

@[legal_model] def supervisionEstablishmentLevelsMapping : CnLaw.LegalModel.EnumerationMapping supervisionLevels :=
  { entries := [("国家监察委员会和地方各级监察委员会",[.national,.local])] }

@[norm_projection] def supervisionEstablishmentLevelsProjection : CnLaw.LegalModel.EnumerationProjection supervisionLevels :=
  { relation := .authority, actor := "中华人民共和国", prerequisites := []
    decode := fun text => do
      let levels ← text.dropPrefix? "设立"
      supervisionEstablishmentLevelsMapping.decode levels.toString,
    auditModelOmissions := true }

@[legal_model] def supervisionEstablishmentAction : CnLaw.LegalModel (List Action) :=
  ⟨supervisionLevels.reading,[.establish]⟩

@[legal_model] def supervisionEstablishmentActionMapping : CnLaw.LegalModel.EnumerationMapping supervisionEstablishmentAction :=
  { entries := [("中华人民共和国设立",[.establish])] }

@[norm_projection] def supervisionEstablishmentActionProjection : CnLaw.LegalModel.EnumerationProjection supervisionEstablishmentAction :=
  { relation := .authority, focus := .subject "设立国家监察委员会和地方各级监察委员会"
    prerequisites := [], decode := fun text => supervisionEstablishmentActionMapping.decode (text ++ "设立") }

/-- 组成标题的“下列”指向随后三款；实际抽取已将三席类别写入事项字段。
标题及各款分别见证；不把标题本身当作人数值的独立来源。 -/
@[legal_model] def commissionCompositionHeadingMapping : CnLaw.LegalModel.EnumerationMapping commissionComposition :=
  { entries := [("监察委员会由下列人员组成",[(.director,some 1),(.deputyDirector,none),(.member,none)])] }

@[norm_projection] def commissionCompositionHeadingProjection : CnLaw.LegalModel.EnumerationProjection commissionComposition :=
  { relation := .procedure, actor := "监察委员会", prerequisites := []
    decode := fun text => do
      let initial ← text.dropPrefix? "由"
      let terms ← initial.toString.dropSuffix? "组成"
      CnLaw.LegalModel.decodeCoveredClauses "、" (fun token =>
        commissionCompositionMapping.decode (if token == "主任" then "主任，" else token)) terms.toString,
    auditModelOmissions := true }

/-- 届期相等覆盖各级主任；两届上限只适用于国家监察委员会主任。 -/
@[legal_model, legal_non_action] inductive DirectorTermRule where
  | equalSameLevelCongressTerm
  | consecutiveLimit (level : Level) (comparison : CnLaw.Semantics.ComparisonConditions.Comparison)
      (number : Nat) (unit : CnLaw.Semantics.ComparisonConditions.Unit)
  deriving DecidableEq

@[legal_model] def directorTermRules : CnLaw.LegalModel (List DirectorTermRule) :=
  ⟨supervisionDirectorTermModelBinding.reading,[.equalSameLevelCongressTerm,.consecutiveLimit .national .le 2 .count]⟩

@[legal_model] def directorTermRulesMapping : CnLaw.LegalModel.EnumerationMapping directorTermRules :=
  { entries := [("监察委员会主任每届任期同本级人民代表大会每届任期相同",[.equalSameLevelCongressTerm]),
    ("国家监察委员会主任连续任职不得超过两届",[.consecutiveLimit .national .le 2 .count])] }

@[norm_projection] def directorTermRulesProjection : CnLaw.LegalModel.EnumerationProjection directorTermRules :=
  { relation := .procedure, actor := "监察委员会主任"
    prerequisites := [], proceduralTiming := some "每届任期同本级人民代表大会每届任期相同",
    quantityConstraint := some "连续任职不得超过两届",
    decode := fun text => CnLaw.LegalModel.decodeCoveredClauses "；" directorTermRulesMapping.decode ("监察委员会主任" ++ text),
    auditModelOmissions := true }

end CnLaw.Semantics.Constitution.SupervisionCommissions
