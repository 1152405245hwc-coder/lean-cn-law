import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization
import CnLaw.Semantics.Shared.NumericBounds
import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Semantics.Constitution.Editions
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Establishment

/-!
# 形式化范围：中华人民共和国宪法第97—99条
- 第97条第一、二款：地方人大代表选举方式、法定名额及产生办法。
- 第98条：1982、1993、2004、2018版本的地方人大届期。
- 第99条第一至三款：地方人大职权及各款的地域、主体、依法等条件。
第100条的不抵触条件在 LocalLegislation 中另行建模；个案事实及有关授权须另核。

## 法定分类、版本与外部事实
第97条按条文明列的九类地方行政单位区分直接与下一级人大选举；设区的市和不设区的市必须区分。
第98条不复用选举方式推导届期：1982年县为三年、1993年改为五年，乡镇仍三年，2004年统一五年；
2018年保留。1993年“市”映射至现有两类市为已说明的建模读法，不宣称独立历史抽取已覆盖。
第99条的三款分别处理本行政区域、依法权限、县级以上审查批准、同级常委会不适当决定以及民族乡具体措施。
输入中的地域、法定权限、同级、不适当和适合民族特点均针对同一实际事项，未知必须保留待定。
局部例子证明县届期跨版变化、两类市选举方式不同，以及审查预算、改变决定在条件缺失时不自动成立。
-/
namespace CnLaw.Semantics.Constitution.LocalOrgans.DeputiesAndPowers

open CnLaw CnLaw.Organization

/-! ## 共用类型（非独立法律判断） -/

/-- 第97、98条共享的九类行政层级。设区市与不设区市、乡与民族乡分为不同构造子，供选择方法和历史届期使用。 -/
@[legal_model, legal_non_action] inductive District where
  | province | municipality | dividedCity | county | undividedCity | municipalDistrict
  | township | ethnicTownship | town
  deriving DecidableEq

/-- 第97条区分间接选举和直接选举，具体选举办法由法律另行规定。 -/
@[legal_model, legal_non_action] inductive Election where | direct | lowerCongress deriving DecidableEq

/-- 代表名额及产生办法是法律规定的事项，不据此确定一地具体名额。 -/
@[legal_model, legal_non_action] inductive ElectionMatter where | allocation | method deriving DecidableEq

/-- 第99条列举的地方人大职能；具体行权的地域、事实及依据分别作为条件。 -/
@[legal_model, legal_action] inductive Function where
  | ensureCompliance | publishResolution | passResolution | reviewLocalPlan | decideLocalPlan
  | reviewDevelopmentPlan | approveDevelopmentPlan | reviewBudget | approveBudget
  | reviewExecutionReport | approveExecutionReport | alterCommitteeDecision | revokeCommitteeDecision
  | ethnicMeasure
  deriving DecidableEq

/-! ## 第97条第一款：代表选举方式 -/


/-- 按第97条后半句保留六类直接选举单位，不能把设区市加入；选民资格由选举法及具体事实另外认定。 -/
@[legal_model] def directDistricts : List District := [.county,.undividedCity,.municipalDistrict,.township,.ethnicTownship,.town]

/-- 第97条第一款明列由下一级人大选举代表的地方层级，仅列举该条所称类别。 -/
@[legal_model] def indirectDistricts : List District := [.province,.municipality,.dividedCity]

/-- 按第97条明列层级区分选举方式，不判断某次选举的程序是否合法。 -/
@[legal_model] def electionMethod (d : District) : Election :=
  if directDistricts.contains d then .direct else .lowerCongress


def indirectElectionReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := (constitutionFamily.source .amended2018 (.ordinary 97) "1" "省、直辖市、设区的市的人民代表大会代表由下一级的人民代表大会选举；")
  methods := [.literal]
  conclusion := "省、直辖市和设区的市的人大代表由下一级人大选举。"
  scopeNote := "第97条第一款前段；不把间接选举泛化到未列举的单位。"

@[legal_model] def indirectElectionScope : CnLaw.LegalModel (List District) :=
  ⟨indirectElectionReading, indirectDistricts⟩

@[legal_model] def indirectElectionMapping : CnLaw.LegalModel.EnumerationMapping indirectElectionScope :=
  { entries := [("省",[.province]), ("直辖市",[.municipality]), ("设区的市的人民代表大会代表由下一级的人民代表大会选举",[.dividedCity])] }


def directElectionReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := (constitutionFamily.source .amended2018 (.ordinary 97) "1" "县、不设区的市、市辖区、乡、民族乡、镇的人民代表大会代表由选民直接选举。")
  methods := [.literal]
  conclusion := "县、不设区的市、市辖区、乡、民族乡和镇的人大代表由选民直接选举。"
  scopeNote := "第97条第一款后段；实际选民资格另行核定。"

@[legal_model] def directElectionScope : CnLaw.LegalModel (List District) :=
  ⟨directElectionReading, directDistricts⟩

@[legal_model] def directElectionMapping : CnLaw.LegalModel.EnumerationMapping directElectionScope :=
  { entries := [("县",[.county]), ("不设区的市",[.undividedCity]), ("市辖区",[.municipalDistrict]), ("乡",[.township]), ("民族乡",[.ethnicTownship]), ("镇的人民代表大会代表由选民直接选举",[.town])] }


/-- 真实抽取分别给出两段选举主体及选举方式。明确主体中的行政层级；
相同「市」字不把设区与不设区合并。 -/
@[norm_projection] def indirectElectionProjection : CnLaw.LegalModel.EnumerationProjection indirectElectionScope :=
  { relation := .procedure,focus := .subject "由下一级的人民代表大会选举",prerequisites := []
    decode := fun text =>
      CnLaw.LegalModel.decodeCoveredClauses "、" indirectElectionMapping.decode (text ++ "由下一级的人民代表大会选举")
    auditModelOmissions := true }

@[norm_projection] def directElectionProjection : CnLaw.LegalModel.EnumerationProjection directElectionScope :=
  { relation := .procedure,focus := .subject "由选民直接选举",prerequisites := []
    decode := fun text =>
      CnLaw.LegalModel.decodeCoveredClauses "、" directElectionMapping.decode (text ++ "由选民直接选举")
    auditModelOmissions := true }

def electionMethodReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := (constitutionFamily.source .amended2018 (.ordinary 97) "1" "省、直辖市、设区的市的人民代表大会代表由下一级的人民代表大会选举；县、不设区的市、市辖区、乡、民族乡、镇的人民代表大会代表由选民直接选举。")
  methods := [.literal]
  conclusion := "两段列举互相区分下一级人大选举与选民直接选举。"
  scopeNote := "按第97条第一款明列的九类行政单位；不推定未建模类别的规则。"
  externalFacts := ["具体人大所属行政单位。"]

@[legal_model] def electionMethodModelBinding :=
  CnLaw.LegalModel.mk electionMethodReading (electionMethod)

/-- 层级与选举方式的关联必须完整保留；不分别比较九个层级和两个选举方式。 -/
@[legal_model] def electionMethodPairs : CnLaw.LegalModel (List (District × Election)) :=
  CnLaw.LegalModel.mk electionMethodReading
    ((indirectDistricts ++ directDistricts).map (fun district => (district,electionMethod district)))

@[legal_model] def electionMethodPairMapping : CnLaw.LegalModel.EnumerationMapping electionMethodPairs :=
  { entries := [("由下一级的人民代表大会选举",[(.province,.lowerCongress),(.municipality,.lowerCongress),(.dividedCity,.lowerCongress)]),
      ("由选民直接选举",[(.county,.direct),(.undividedCity,.direct),(.municipalDistrict,.direct),(.township,.direct),(.ethnicTownship,.direct),(.town,.direct)])] }

/-! ### 模型回归 -/

-- 设置区的市走下一级人大选举路径，避免把所有市视为直接选举。
example : electionMethod .dividedCity = .lowerCongress := by decide
-- 不设区的市走直接选举路径；共同的“市”后缀不足以确定方式。
example : electionMethod .undividedCity = .direct := by decide

/-! ## 第97条第二款：名额与产生办法 -/


/-- 第97条第二款把名额和产生办法两个事项转交法律规定，类型列表不包含名额数字或选举程序细节。 -/
@[legal_model] def statutoryElectionMatters : List ElectionMatter := [.allocation,.method]


def electionMattersReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := (constitutionFamily.source .amended2018 (.ordinary 97) "2" "地方各级人民代表大会代表名额和代表产生办法由法律规定。")
  methods := [.literal]
  conclusion := "地方人大代表名额、代表产生办法两项均由法律规定。"
  scopeNote := "仅规定法定事项，不直接推定名额或具体程序。"

@[legal_model] def electionMattersScope : CnLaw.LegalModel (List ElectionMatter) :=
  ⟨electionMattersReading, statutoryElectionMatters⟩

@[legal_model] def electionMattersMapping : CnLaw.LegalModel.EnumerationMapping electionMattersScope :=
  { entries := [("地方各级人民代表大会代表名额",[.allocation]), ("和代表产生办法由法律规定",[.method])] }

/-- 名额与产生办法均由法律规定；只核验两个明列法定事项，不确定实际数量。 -/
@[norm_projection] def electionMattersProjection : CnLaw.LegalModel.EnumerationProjection electionMattersScope :=
  { relation := .other,actor := "地方各级人民代表大会代表",prerequisites := []
    decode := fun text => do
      let [first, second] := text.splitOn "和" | none
      let a ← electionMattersMapping.decode ("地方各级人民代表大会" ++ first)
      let b ← electionMattersMapping.decode ("和" ++ second)
      return a ++ b
    auditModelOmissions := true }


/-! ### 模型回归 -/

-- 第二款恰好列出名额与产生办法两个依法规定事项。
example : statutoryElectionMatters = [.allocation,.method] := by decide

/-! ## 第98条：各版届期（共用计算、不共用版别法源） -/


/-- 同一届期规则的解释模板；原文及结论随各版实际绑定。 -/
def termReadingFor (source : CnLaw.LawSource.SourceText) (conclusion : String) :
    CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText :=
  { source := source, methods := [.literal,.historical]
    conclusion := conclusion
    scopeNote := "各自宪法版本的通常届期，按届期条文选择范围，不以选举方式作为法律依据。"
    assumptions := ["1993年的市用现有两类市表示；2004和2018均在已建模的九类地方层级内核验。"]
    externalFacts := ["所适用的宪法版本和该人大实际行政层级。"] }

/-- 四版的五年届期范围共用后续计算。2004、2018同文同规则，
但各自有独立法源与解释；1993年的“市”仍沿用明确说明的类型化读法。 -/
@[legal_versioned_model]
def termScopeModel :=
  let allDistricts : List District :=
    [.province,.municipality,.dividedCity,.county,.undividedCity,.municipalDistrict,.township,.ethnicTownship,.town]
  CnLaw.LegalModel.Versioned.fromEditions constitutionFamily (fun (districts : List District) => districts) [
    .at .enacted1982 (.ordinary 98) "1" "省、直辖市、设区的市的人民代表大会每届任期五年。县、不设区的市、市辖区、乡、民族乡、镇的人民代表大会每届任期三年。"
      (fun source => termReadingFor source "省、直辖市、设区的市五年；其余明列地方人大三年。")
      [.province,.municipality,.dividedCity],
    -- 1993年修正案第11条的新文；并非独立公布的完整文本。
    .at .amended1993 (.ordinary 98) "1" "省、直辖市、县、市、市辖区的人民代表大会每届任期五年。乡、民族乡、镇的人民代表大会每届任期三年。"
      (fun source => termReadingFor source "省、直辖市、县、市、市辖区五年；乡、民族乡、镇三年。")
      [.province,.municipality,.dividedCity,.county,.undividedCity,.municipalDistrict],
    -- 2004年修正案第30条；另有2004版正文。
    .retained [.amended2004,.amended2018] (.ordinary 98) "1" "地方各级人民代表大会每届任期五年。"
      (fun source => termReadingFor source "地方各级人民代表大会每届任期均为五年。") allDistricts
  ] (namedProjections := [(.enacted1982,"enactedTermScope"),(.amended1993,"amended1993TermScope"),(.amended2004,"amended2004TermScope"),(.amended2018,"currentTermScope")])

/-- 根据上述实际规则绑定限定输入，不维护第二份版别名单。 -/
@[edition_selection]
abbrev Edition := CnLaw.Edition.Selection
  termScopeModel.supported

/-- 版本选择已绑定模型的解释，同文版本仍各有定位。 -/
def termReading (e : Edition) : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText :=
  (CnLaw.LegalModel.ruleAtSupportedEdition
    CnLaw.Semantics.Constitution.constitutionFamily termScopeModel.rules e).reading

/-- 各版只改变五年届期明列范围，不把选举办法当成届期依据。 -/
@[legal_model] def fiveYearDistricts (e : Edition) : List District :=
  CnLaw.LegalModel.expectedAtSupportedEdition
    CnLaw.Semantics.Constitution.constitutionFamily termScopeModel.rules e

/-- 共有届期计算，版本仅提供适用范围。 -/
@[legal_model] def termYears (e : Edition) (d : District) : Nat :=
  if (fiveYearDistricts e).contains d then 5 else 3

-- 缺少具体规则，不因相邻版本或历史原文存在而恢复该版模型。
example : CnLaw.LegalModel.supportedEditions CnLaw.Semantics.Constitution.constitutionFamily
    termScopeModel.rules = [.enacted1982, .amended1993, .amended2004, .amended2018] := by decide
example : CnLaw.LegalModel.expectedAtEdition? CnLaw.Semantics.Constitution.constitutionFamily
    [enactedTermScope, amended2004TermScope, currentTermScope] .amended1993 = none := by decide
example : currentTermScope.provision =
    ⟨.registered "cn_01_001", "2018-03-11", (.ordinary 98), "1"⟩ := by decide

/-- 历史版本无结构化 Norm 时，仍保留类型化模型及各版原文绑定。 -/
@[legal_model] def enactedTermBinding : CnLaw.LegalModel (District → Nat) :=
  ⟨termReading (CnLaw.Edition.select .enacted1982), termYears (CnLaw.Edition.select .enacted1982)⟩


@[legal_model] def enactedTermScopeMapping : CnLaw.LegalModel.EnumerationMapping enactedTermScope :=
  { entries := [("省",[.province]), ("直辖市",[.municipality]), ("设区的市",[.dividedCity])] }

@[legal_model] def enactedThreeYearScope : CnLaw.LegalModel (List District) :=
  ⟨{ (termReading (CnLaw.Edition.select .enacted1982)) with source := ⟨(termReading (CnLaw.Edition.select .enacted1982)).source.provision,
       "县、不设区的市、市辖区、乡、民族乡、镇的人民代表大会每届任期三年。"⟩ },
   (indirectDistricts ++ directDistricts).filter (fun district => termYears (CnLaw.Edition.select .enacted1982) district == 3)⟩

@[legal_model] def enactedThreeYearMapping : CnLaw.LegalModel.EnumerationMapping enactedThreeYearScope :=
  { entries := [("县",[.county]), ("不设区的市",[.undividedCity]), ("市辖区",[.municipalDistrict]), ("乡",[.township]), ("民族乡",[.ethnicTownship]), ("镇",[.town])] }


@[legal_model] def amended1993TermBinding : CnLaw.LegalModel (District → Nat) :=
  ⟨termReading (CnLaw.Edition.select .amended1993), termYears (CnLaw.Edition.select .amended1993)⟩


@[legal_model] def amended1993TermScopeMapping : CnLaw.LegalModel.EnumerationMapping amended1993TermScope :=
  { entries := [("省",[.province]), ("直辖市",[.municipality]), ("县",[.county]), ("市",[.dividedCity,.undividedCity]), ("市辖区",[.municipalDistrict])] }

@[legal_model] def amended1993ThreeYearScope : CnLaw.LegalModel (List District) :=
  ⟨{ (termReading (CnLaw.Edition.select .amended1993)) with source := ⟨(termReading (CnLaw.Edition.select .amended1993)).source.provision,
       "乡、民族乡、镇的人民代表大会每届任期三年。"⟩ },
   (indirectDistricts ++ directDistricts).filter (fun district => termYears (CnLaw.Edition.select .amended1993) district == 3)⟩

@[legal_model] def amended1993ThreeYearMapping : CnLaw.LegalModel.EnumerationMapping amended1993ThreeYearScope :=
  { entries := [("乡",[.township]), ("民族乡",[.ethnicTownship]), ("镇",[.town])] }


@[legal_model] def amended2004TermBinding : CnLaw.LegalModel (District → Nat) :=
  ⟨termReading (CnLaw.Edition.select .amended2004), termYears (CnLaw.Edition.select .amended2004)⟩


@[legal_model] def amended2004TermScopeMapping : CnLaw.LegalModel.EnumerationMapping amended2004TermScope :=
  { entries := [("地方各级人民代表大会",[.province,.municipality,.dividedCity,.county,.undividedCity,.municipalDistrict,.township,.ethnicTownship,.town])] }


/-- 2018年各类地方人大届期均以同一法定值核验。 -/
@[legal_model] def currentTermBinding : CnLaw.LegalModel (Nat) :=
  ⟨termReading (CnLaw.Edition.select .amended2018), termYears (CnLaw.Edition.select .amended2018) .county⟩


@[legal_model] def currentTermScopeMapping : CnLaw.LegalModel.EnumerationMapping currentTermScope :=
  { entries := [("地方各级人民代表大会",[.province,.municipality,.dividedCity,.county,.undividedCity,.municipalDistrict,.township,.ethnicTownship,.town])] }


/-- 现行届期的数量与自然年单位是联合语义值，不用“五”代替年。
任期起止日期及个案过渡适用另查，不将五年等于固定日数。 -/
@[legal_model] def currentTermQuantity :
    CnLaw.LegalModel (List (Nat × CnLaw.Semantics.ComparisonConditions.Unit)) :=
  ⟨currentTermBinding.reading,[(currentTermBinding.expected,.calendarYear)]⟩

@[legal_model] def currentTermQuantityMapping : CnLaw.LegalModel.EnumerationMapping currentTermQuantity :=
  { entries := [("每届任期五年",[(5,.calendarYear)])] }

@[norm_projection] def currentTermQuantityProjection : CnLaw.LegalModel.EnumerationProjection currentTermQuantity :=
  { relation := .other,actor := "地方各级人民代表大会"
    prerequisites := [],proceduralTiming := some "每届任期五年", quantityConstraint := some "五年",
    decode := currentTermQuantityMapping.decode }

@[norm_projection] def currentTermScopeProjection : CnLaw.LegalModel.EnumerationProjection currentTermScope :=
  { relation := .other,focus := .subject "每届任期五年"
    prerequisites := [],proceduralTiming := some "每届任期五年", quantityConstraint := some "五年",
    decode := currentTermScopeMapping.decode,auditModelOmissions := true }

/-- 届期对象是同一法定地方人大类别；九类地域不各自新设机关身份。 -/
@[legal_model, legal_organization_use] def currentTermScopeRefs :
    CnLaw.Organization.OrganizationReferences currentTermScopeMapping :=
  ⟨fun _ => some (.organizationType CnLaw.Semantics.Constitution.LocalOrgans.localCongressType)⟩

@[legal_model, legal_organization_use] def amended2004TermScopeRefs :
    CnLaw.Organization.OrganizationReferences amended2004TermScopeMapping :=
  ⟨fun _ => some (.organizationType CnLaw.Semantics.Constitution.LocalOrgans.localCongressType)⟩

/-! ### 模型回归 -/

-- 1982年县届期三年，不能将现行五年规则倒投旧版。
example : termYears (CnLaw.Edition.select .enacted1982) .county = 3 := by decide

-- 核验实际法源绑定和集中版别键，而不仅仅是底层 termYears 函数。
-- 两个已登记的键互换仍可通过结构检查，因此此条款还须核对绑定所选分支。
example :
    [some enactedTermBinding.provision.edition, some amended1993TermBinding.provision.edition,
     some amended2004TermBinding.provision.edition, some currentTermBinding.provision.edition] =
    ([CnLaw.Semantics.Constitution.Edition.enacted1982, .amended1993, .amended2004, .amended2018].map
      (fun e => (CnLaw.Semantics.Constitution.constitutionFamily.reference? e).map (·.key))) := by decide

-- 1982与1993县级界值不同，2004乡级届期又改变。若保留正确法源而错接旧/新版函数，
-- 该实际绑定的回归失败；这不是历史 Norm 已抽取的声明。
example :
    (enactedTermBinding.expected .county, amended1993TermBinding.expected .county,
      amended2004TermBinding.expected .township, currentTermBinding.expected) =
      (3, 5, 5, 5) := by decide
-- 1993修正后县届期五年，而非仍按1982年间接或直接选举推导。
example : termYears (CnLaw.Edition.select .amended1993) .county = 5 := by decide
-- 2004统一五年后乡人大同样五年。
example : termYears (CnLaw.Edition.select .amended2004) .township = 5 := by decide

/-! ## 第99条第一至三款：分别限定的地方人大职权（共用三态模型） -/


/-- 各事实对应同一拟议行为。第99条的条件按各款分别规定；
不适当、同级、行政区域、依法权限以及适合民族特点均须外部核定。
inRegion 表示行为涉及本行政区域，legalPower 表示对应行为具备法定权限，sameLevel 与 inappropriate 是本级常委会决定监督的两个前提，suitable 限民族乡具体措施。模型按不同行为使用相应参数，而不是把所有前提套用每款。 -/
@[legal_model] def competence (f : Function) (level : Option Level) (district : Option District)
    (inRegion legalPower sameLevel inappropriate suitable : FactStatus) : FactStatus :=
  let countyPlus := requiresStandingCommittee .congress level
  match f with
  | .ensureCompliance => inRegion
  | .publishResolution | .passResolution | .reviewLocalPlan | .decideLocalPlan => legalPower
  | .reviewDevelopmentPlan | .approveDevelopmentPlan | .reviewBudget | .approveBudget
  | .reviewExecutionReport | .approveExecutionReport => countyPlus.and inRegion
  | .alterCommitteeDecision | .revokeCommitteeDecision => FactStatus.all [countyPlus,sameLevel,inappropriate]
  | .ethnicMeasure => FactStatus.all [
      (district.map (fun d => FactStatus.ofBool (d == .ethnicTownship))).getD .undetermined,
      legalPower,suitable]


def localPowersReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := (constitutionFamily.source .amended2018 (.ordinary 99) "1" "地方各级人民代表大会在本行政区域内，保证宪法、法律、行政法规的遵守和执行；依照法律规定的权限，通过和发布决议，审查和决定地方的经济建设、文化建设和公共事业建设的计划。")
  methods := [.literal,.systematic]
  conclusion := "三款分别限定本区域遵守执行、依法决定事项、县级以上审查批准及改变撤销本级常委会不适当决定、民族乡依法采取适合民族特点措施。"
  scopeNote := "第99条三个独立适用范围，不能把同级或地域限制任意扩张至别款。"
  supporting := [⟨(constitutionFamily.source .amended2018 (.ordinary 99) "2" "县级以上的地方各级人民代表大会审查和批准本行政区域内的国民经济和社会发展计划、预算以及它们的执行情况的报告；有权改变或者撤销本级人民代表大会常务委员会不适当的决定。"),.relatedProvision,"审查批准与同级常委会决定的监督条件。"⟩,
    ⟨(constitutionFamily.source .amended2018 (.ordinary 99) "3" "民族乡的人民代表大会可以依照法律规定的权限采取适合民族特点的具体措施。"),.relatedProvision,"民族乡依法采取适合民族特点措施。"⟩]
  externalFacts := ["地域、层级、依法权限、决定是否同级及不适当、措施是否适合民族特点。"]

@[legal_model] def localPowersModelBinding :=
  CnLaw.LegalModel.mk localPowersReading (competence)

@[legal_model] def ordinaryLocalFunctions : CnLaw.LegalModel (List Function) :=
  ⟨{ source := localPowersReading.source, methods := [.literal]
     conclusion := "本款保证遵守执行、通过发布决议及审查决定地方建设计划。"
     scopeNote := "各前提与对应行为独立核验。" }, [.ensureCompliance,.publishResolution,.passResolution,.reviewLocalPlan,.decideLocalPlan]⟩

@[legal_model] def ordinaryLocalFunctionMapping : CnLaw.LegalModel.EnumerationMapping ordinaryLocalFunctions :=
  { entries := [("保证宪法、法律、行政法规的遵守和执行",[.ensureCompliance]), ("通过和发布决议",[.passResolution,.publishResolution]), ("审查和决定地方的经济建设、文化建设和公共事业建设的计划",[.reviewLocalPlan,.decideLocalPlan])] }

@[legal_model] def countyPlusFunctions : CnLaw.LegalModel (List Function) :=
  ⟨{ source := (constitutionFamily.source .amended2018 (.ordinary 99) "2" "县级以上的地方各级人民代表大会审查和批准本行政区域内的国民经济和社会发展计划、预算以及它们的执行情况的报告；有权改变或者撤销本级人民代表大会常务委员会不适当的决定。"), methods := [.literal]
     conclusion := "县级以上审查批准计划、预算及执行报告，改变或撤销本级常委会不适当决定。"
     scopeNote := "地域、层级、同级及不适当事实按各项分别核定。" }, [.reviewDevelopmentPlan,.approveDevelopmentPlan,.reviewBudget,.approveBudget,.reviewExecutionReport,.approveExecutionReport,.alterCommitteeDecision,.revokeCommitteeDecision]⟩

@[legal_model] def countyPlusFunctionMapping : CnLaw.LegalModel.EnumerationMapping countyPlusFunctions :=
  { entries := [("审查和批准本行政区域内的国民经济和社会发展计划、预算以及它们的执行情况的报告",[.reviewDevelopmentPlan,.approveDevelopmentPlan,.reviewBudget,.approveBudget,.reviewExecutionReport,.approveExecutionReport]), ("改变或者撤销本级人民代表大会常务委员会不适当的决定",[.alterCommitteeDecision,.revokeCommitteeDecision])] }

@[legal_model] def ethnicTownshipFunctions : CnLaw.LegalModel (List Function) :=
  ⟨{ source := (constitutionFamily.source .amended2018 (.ordinary 99) "3" "民族乡的人民代表大会可以依照法律规定的权限采取适合民族特点的具体措施。"), methods := [.literal]
     conclusion := "民族乡人大可依法采取适合民族特点的具体措施。"
     scopeNote := "依法权限与具体措施的适合性另查。" }, [.ethnicMeasure]⟩

@[legal_model] def ethnicTownshipFunctionMapping : CnLaw.LegalModel.EnumerationMapping ethnicTownshipFunctions :=
  { entries := [("民族乡的人民代表大会可以依照法律规定的权限采取适合民族特点的具体措施",[.ethnicMeasure])] }


def budgetReading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := (constitutionFamily.source .amended2018 (.ordinary 99) "2" "县级以上的地方各级人民代表大会审查和批准本行政区域内的国民经济和社会发展计划、预算以及它们的执行情况的报告；")
  methods := [.literal]
  conclusion := "县级以上含县级；审查批准预算、发展计划及执行情况报告限本行政区域。"
  scopeNote := "第99条第二款前段，仅所列审查批准事项。"
  externalFacts := ["地方人大实际层级及事项是否属于本行政区域。"]

/-- 第99条第二款的审查批准范围，地域条件由具体事实提供。 -/
@[legal_model] def budgetScope : CnLaw.LegalModel (List Level) :=
  ⟨budgetReading, [Level.belowCounty,.county,.aboveCounty].filter fun level =>
    competence .approveBudget (some level) none .established .undetermined .undetermined .undetermined .undetermined == .established⟩

@[legal_model] def budgetScopeMapping : CnLaw.LegalModel.EnumerationMapping budgetScope :=
  { entries := [("县级以上",[.county,.aboveCounty])] }


/-! ### 模型回归 -/

-- 县级、同级等部分事实已知时，仍缺乏不适当认定，本项不能默认为可撤销。
example : competence .revokeCommitteeDecision (some .county) none .undetermined .undetermined .established .undetermined .undetermined = .undetermined := by decide
-- 即便层级和地域适当，依法权限未经认定，不自动满足通过决议的条件。
example : competence .passResolution (some .county) none .established .undetermined .undetermined .undetermined .undetermined = .undetermined := by decide
-- 预算审查批准须对应本行政区域；未知地域不自动成立。
example : competence .approveBudget (some .county) none .undetermined .undetermined .undetermined .undetermined .undetermined = .undetermined := by decide

/-! ## 第99条：五项实际抽取记录的独立条件和对象 -/
open CnLaw.LegalModel

/-- 保证遵守执行仅限本行政区域；抽取同时给出条件和地域字段。 -/
@[legal_model] def localCompliance : CnLaw.LegalModel (List Function) :=
  ⟨{ source := constitutionFamily.source .amended2018 99 "1" "地方各级人民代表大会在本行政区域内，保证宪法、法律、行政法规的遵守和执行；"
     methods := [.literal],conclusion := "保证宪法法律行政法规的遵守执行。"
     scopeNote := "仅本行政区域。" },ordinaryLocalFunctions.expected.filter (· == .ensureCompliance)⟩

@[legal_model] def localComplianceMapping : EnumerationMapping localCompliance :=
  { entries := [("地方各级人民代表大会在本行政区域内，保证宪法、法律、行政法规的遵守和执行",[.ensureCompliance])] }

@[norm_projection] def localComplianceProjection : EnumerationProjection localCompliance :=
  { relation := .duty,actor := "地方各级人民代表大会",prerequisites := ["在本行政区域内"]
    territorialScope := some "本行政区域内",decode := fun text => localComplianceMapping.decode ("地方各级人民代表大会在本行政区域内，" ++ text) }

/-- 依法定权限通过和发布决议，审查和决定三类建设计划。 -/
@[legal_model] def localResolutionPlan : CnLaw.LegalModel (List Function) :=
  ⟨{ source := constitutionFamily.source .amended2018 99 "1" "依照法律规定的权限，通过和发布决议，审查和决定地方的经济建设、文化建设和公共事业建设的计划。"
     methods := [.literal],conclusion := "依法通过发布决议并审查决定建设计划。"
     scopeNote := "是否具有具体法律权限需要另查。" },ordinaryLocalFunctions.expected.filter (· != .ensureCompliance)⟩

@[legal_model] def localResolutionPlanMapping : EnumerationMapping localResolutionPlan :=
  { entries := [("依照法律规定的权限，通过和发布决议",[.passResolution,.publishResolution]),("审查和决定地方的经济建设、文化建设和公共事业建设的计划",[.reviewLocalPlan,.decideLocalPlan])] }

@[norm_projection] def localResolutionPlanProjection : EnumerationProjection localResolutionPlan :=
  { relation := .authority,actor := "地方各级人民代表大会",prerequisites := ["依照法律规定的权限"]
    decode := fun text => do
      let [first,second] := text.splitOn "，" | none
      let a ← localResolutionPlanMapping.decode ("依照法律规定的权限，" ++ first)
      return a ++ (← localResolutionPlanMapping.decode second)
    auditModelOmissions := true }

/-- 县级以上人大审查批准本行政区域计划、预算、执行报告。 -/
@[legal_model] def countyBudgetPlan : CnLaw.LegalModel (List Function) :=
  ⟨budgetReading,countyPlusFunctions.expected.filter fun f => f != .alterCommitteeDecision && f != .revokeCommitteeDecision⟩

@[legal_model] def countyBudgetPlanMapping : EnumerationMapping countyBudgetPlan :=
  { entries := [("县级以上的地方各级人民代表大会审查和批准本行政区域内的国民经济和社会发展计划、预算以及它们的执行情况的报告",
    [.reviewDevelopmentPlan,.approveDevelopmentPlan,.reviewBudget,.approveBudget,.reviewExecutionReport,.approveExecutionReport])]
    termsPresent := by simp }

@[norm_projection] def countyBudgetPlanProjection : EnumerationProjection countyBudgetPlan :=
  { relation := .authority,actor := "县级以上的地方各级人民代表大会",prerequisites := []
    territorialScope := some "本行政区域内"
    decode := fun text => countyBudgetPlanMapping.decode ("县级以上的地方各级人民代表大会" ++ text)
    auditModelOmissions := true }

/-- 改变与撤销只及本级常委会不适当决定。主体沿前分句；不将地域条件误加到本项。 -/
@[legal_model] def countyCommitteeReview : CnLaw.LegalModel (List Function) :=
  ⟨{ source := constitutionFamily.source .amended2018 99 "2" "有权改变或者撤销本级人民代表大会常务委员会不适当的决定。"
     methods := [.literal],conclusion := "县级以上人大有权改变或撤销本级常委会不适当决定。"
     scopeNote := "是否本级及不适当分别核查。"
     supporting := [⟨budgetReading.source,.relatedProvision,"前分句的共同主体。"⟩] },
    countyPlusFunctions.expected.filter fun f => f == .alterCommitteeDecision || f == .revokeCommitteeDecision⟩

@[legal_model] def countyCommitteeReviewMapping : EnumerationMapping countyCommitteeReview :=
  { entries := [("有权改变或者撤销本级人民代表大会常务委员会不适当的决定",[.alterCommitteeDecision,.revokeCommitteeDecision])] }

@[norm_projection] def countyCommitteeReviewProjection : EnumerationProjection countyCommitteeReview :=
  { relation := .authority,actor := "县级以上的地方各级人民代表大会",prerequisites := []
    decode := fun text => countyCommitteeReviewMapping.decode ("有权" ++ text),auditModelOmissions := true }

@[norm_projection] def ethnicTownshipFunctionProjection : EnumerationProjection ethnicTownshipFunctions :=
  { relation := .permission,actor := "民族乡的人民代表大会",prerequisites := ["依照法律规定的权限"]
    decode := fun text => ethnicTownshipFunctionMapping.decode ("民族乡的人民代表大会可以依照法律规定的权限" ++ text) }

/-! ## 共享动作概念的本条解释适配
只提供该法律语境下的动作词义成分，不改变主体、对象、程序及外部事实条件。 -/

@[legal_model] def localCongressActionConcepts : CnLaw.LegalModel (Function → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk { localPowersModelBinding.reading with supporting := localPowersModelBinding.reading.supporting ++
      [⟨localCompliance.reading.source,.relatedProvision,"遵守执行职责。"⟩,⟨localResolutionPlan.reading.source,.relatedProvision,"依法通过发布与审查决定。"⟩,
       ⟨countyBudgetPlan.reading.source,.relatedProvision,"县级审查批准。"⟩,⟨countyCommitteeReview.reading.source,.relatedProvision,"县级改变撤销。"⟩] }
    (fun
      | .ensureCompliance => [.guarantee,.comply,.implement]
      | .publishResolution => [.publish]
      | .passResolution => [.pass]
      | .reviewLocalPlan => [.examine]
      | .decideLocalPlan => [.decide]
      | .reviewDevelopmentPlan => [.examine]
      | .approveDevelopmentPlan => [.approve]
      | .reviewBudget => [.examine]
      | .approveBudget => [.approve]
      | .reviewExecutionReport => [.examine]
      | .approveExecutionReport => [.approve]
      | .alterCommitteeDecision => [.change]
      | .revokeCommitteeDecision => [.revoke]
      | .ethnicMeasure => [.takeMeasure])


end CnLaw.Semantics.Constitution.LocalOrgans.DeputiesAndPowers
