import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization

/-!
# 地方机关的版本变化：1954—2018年宪法

1954年人民委员会为地方政府；1975年革命委员会同时是地方人大的常设机关和政府；
1978年革命委员会明示为地方政府及执行机关；1979年修正分别改为地方人民政府、
人民公社管理委员会，并确立县和县以上地方人大常委会。1980年修正未改变上述条文。
1982年以后以第95、96、105、112条为对应制度的依据。

1979、1980、1988、1993、1999年的法条通过固定官方修正案回放取得，非独立整合本。
同名、换名或职权重配均不表示实际具体地方机关连续存在或自动承继全部权力；
个案的实际区划、机关身份和组织权限仍须查明。
-/
namespace CnLaw.Semantics.Constitution.LocalOrgans.History
open CnLaw CnLaw.Organization CnLaw.Semantics.Constitution.LocalOrgans
open CnLaw.Semantics.Constitution (constitutionFamily Edition)

/-! ## 1954、1975、1978、1979年的特有组织类别 -/

@[legal_model] def peopleCommitteeType : OrgType := ⟨"prc.historical.people_committee"⟩

@[legal_model] def peopleCommitteeIdentity : LegalModel OrgType :=
  ⟨{ source := constitutionFamily.source .enacted1954 62 "1" "地方各级人民委员会，即地方各级人民政府，是地方各级人民代表大会的执行机关，是地方各级国家行政机关。"
     methods := [.literal,.historical]
     conclusion := "1954年宪法文本中的地方各级人民委员会为明示组织类别。"
     scopeNote := "历史法定组织类别，不根据同名推定现行机关或实际组织连续性。" }, peopleCommitteeType⟩

@[legal_model, legal_organization] def peopleCommitteeNames : IdentityNames peopleCommitteeIdentity :=
  ⟨["地方各级人民委员会"], by decide, by decide, by decide, false, []⟩

@[legal_model] def revolutionaryCommitteeType : OrgType := ⟨"prc.historical.revolutionary_committee"⟩

@[legal_model] def revolutionaryCommitteeIdentity : LegalModel OrgType :=
  ⟨{ source := constitutionFamily.source .enacted1975 22 "1" "地方各级革命委员会是地方各级人民代表大会的常设机关，同时又是地方各级人民政府。"
     methods := [.literal,.historical]
     conclusion := "1975年宪法文本中的地方各级革命委员会为明示组织类别。"
     scopeNote := "历史法定组织类别，不根据同名推定现行机关或实际组织连续性。" }, revolutionaryCommitteeType⟩

@[legal_model, legal_organization] def revolutionaryCommitteeNames : IdentityNames revolutionaryCommitteeIdentity :=
  ⟨["地方各级革命委员会"], by decide, by decide, by decide, false, []⟩

@[legal_model] def communeCommitteeType : OrgType := ⟨"prc.historical.commune_management_committee"⟩

@[legal_model] def communeCommitteeIdentity : LegalModel OrgType :=
  ⟨{ source := constitutionFamily.source .amended1979 34 "1" "省、直辖市、县、市、市辖区、镇设立人民代表大会和人民政府；人民公社设立人民代表大会和管理委员会。"
     methods := [.literal,.historical]
     conclusion := "1979年宪法文本中的人民公社管理委员会为明示组织类别。"
     scopeNote := "历史法定组织类别，不根据同名推定现行机关或实际组织连续性。"
     supporting := [⟨constitutionFamily.source .amended1979 35 "5" "地方各级人民代表大会会议每年至少举行一次，县和县以上的地方各级人民代表大会会议由本级人民代表大会常务委员会召集，人民公社、镇人民代表大会会议由人民公社管理委员会、镇人民政府召集。",.relatedProvision,"人民公社管理委员会召集会议的明文。 "⟩] }, communeCommitteeType⟩

@[legal_model, legal_organization] def communeCommitteeNames : IdentityNames communeCommitteeIdentity :=
  ⟨["人民公社管理委员会","管理委员会"], by decide, by decide, by decide, false, []⟩

@[legal_model] def administrativeOfficeType : OrgType := ⟨"prc.historical.administrative_office"⟩

@[legal_model] def administrativeOfficeIdentity : LegalModel OrgType :=
  ⟨{ source := constitutionFamily.source .enacted1978 34 "3" "省革命委员会可以按地区设立行政公署，作为自己的派出机构。"
     methods := [.literal,.historical]
     conclusion := "1978年宪法文本中的行政公署为明示组织类别。"
     scopeNote := "历史法定组织类别，不根据同名推定现行机关或实际组织连续性。" }, administrativeOfficeType⟩

@[legal_model, legal_organization] def administrativeOfficeNames : IdentityNames administrativeOfficeIdentity :=
  ⟨["行政公署"], by decide, by decide, by decide, false, []⟩

/-! ## 行政公署：派出机关的设立主体发生变化 -/

/-- 同一种派出机构名称不表示设立机关的职权来源不变。1979年修正
将第三十四条第三款中的省革命委员会改为省人民政府；1980年未再修改。
这是法定类别及设立权限的有限投影，不是具体行政公署的存续证明。 -/
@[legal_model] def administrativeOfficeFounder (category : OrgType) : OrgRef := .organizationType category

@[legal_versioned_model] def administrativeOfficeFounders :=
  CnLaw.LegalModel.Versioned.fromEditions constitutionFamily administrativeOfficeFounder [
    .at .enacted1978 34 "3" "省革命委员会可以按地区设立行政公署，作为自己的派出机构。"
      (fun src => { source := src, methods := [.literal,.historical]
                    conclusion := "省革命委员会有此设立权限。"
                    scopeNote := "限于省级、按地区设立作为本机关派出机构。" })
      revolutionaryCommitteeType,
    .retained [.amended1979,.amended1980] 34 "3" "省人民政府可以按地区设立行政公署，作为自己的派出机构。"
      (fun src => { source := src, methods := [.literal,.historical]
                    conclusion := "1979年修正后改由省人民政府行使该设立权限，1980年修正未涉及本款。"
                    scopeNote := "两版均按各自修正案重建核引；不推断具体机构存续、承继或其他职权转移。" })
      localGovernmentType
  ]

/-- 1979年修正决定第二项替换第34条第三款。前后两个已核引的模型
直接提供同一具体设立事项的原授权主体与新授权主体。
这里的解释只确认宪法上的设立权归属变化；实际机关改组日期、既有公署的
存续以及其他具体权限是否承继均不能据此推断。 -/
@[legal_model] def administrativeOfficeFounderChange : LegalModel (OrgRef × OrgRef) :=
  let prior := LegalModel.Versioned.caseAt administrativeOfficeFounders 0
  let revised := LegalModel.Versioned.caseAt administrativeOfficeFounders 1
  ⟨{ source := revised.reading.source
     methods := [.literal,.historical,.systematic]
     conclusion := "1979年修正将按地区设行政公署的省级设立主体由革命委员会改为人民政府。"
     scopeNote := "仅解释本项法定设立权归属的变化；不登记无法确认施行日的机构事件，也不推断全部职权承继。"
     supporting := [⟨prior.reading.source,.historicalText,"修正前同一具体权限的明示主体。 "⟩] },
   (prior.expected,revised.expected)⟩

example : administrativeOfficeFounderChange.expected.1 ≠
    administrativeOfficeFounderChange.expected.2 := by decide

@[norm_projection] def historicalLocalIdentities : LegalModel.HistoricalQuotationProjection :=
  LegalModel.HistoricalQuotationProjection.ofModels [peopleCommitteeIdentity, revolutionaryCommitteeIdentity,
    communeCommitteeIdentity, administrativeOfficeIdentity]

@[legal_auxiliary "从已绑定版别派生权限主体；未绑定的版别不采用最近规则"]
def administrativeOfficeFounderAt? (edition : Edition) : Option OrgRef :=
  LegalModel.expectedAtEdition? constitutionFamily administrativeOfficeFounders.rules edition

example : administrativeOfficeFounderAt? .enacted1978 = some (.organizationType revolutionaryCommitteeType) ∧
    administrativeOfficeFounderAt? .amended1979 = some (.organizationType localGovernmentType) ∧
    administrativeOfficeFounderAt? .amended1980 = some (.organizationType localGovernmentType) ∧
    administrativeOfficeFounderAt? .enacted1982 = none := by decide

@[norm_projection] def administrativeOfficeHistoricalTexts : LegalModel.HistoricalQuotationProjection :=
  LegalModel.HistoricalQuotationProjection.ofModels administrativeOfficeFounders.rules

/-! ## 按实际宪法版别选择地方机关结构 -/

/-- 参数来自各版的具体法源。常设机关合并的明示与另设常委会的明示分别记录；
未核到明确规定不以否定替代。 -/
@[legal_model] structure Layout where
  executive : OrgType
  units : List Unit
  communeExecutive : Option OrgType
  combinedStanding : Option OrgType
  separateCountyStanding : FactStatus

/-- 两个判断均由该版规则参数决定，而非代码中的前后日期或默认现行分支。 -/
@[legal_model] def layoutRules (layout : Layout) :
    (Unit → Option OrgType) × (Unit → Option Level → Option OrgType) :=
  (fun unit => do
     guard (layout.units.contains unit)
     if unit == .peopleCommune then layout.communeExecutive else some layout.executive,
   fun unit level => do
     guard (layout.units.contains unit)
     if let some standing := layout.combinedStanding then some standing
     else if layout.separateCountyStanding == .established &&
       (level.map (· != .belowCounty)).getD false then some localStandingCommitteeType
     else none)

/-! ### 独立制宪文本分组
不同制宪文本的条号变化不能仅凭专题相似冒充经登记的条文继受。
1954和1975为独立规则；1978及其修正、1982及其修正各自使用同一条文位置的版本组。
统一查询从实际规则派生，而非重复填写版别名单。
-/

@[legal_model] def localLayout1954 : LegalModel ((Unit → Option OrgType) × (Unit → Option Level → Option OrgType)) :=
  ⟨{ source := constitutionFamily.source .enacted1954 62 "1" "地方各级人民委员会，即地方各级人民政府，是地方各级人民代表大会的执行机关，是地方各级国家行政机关。"
     methods := [.literal,.historical,.systematic]
     conclusion := "1954年宪法明确地方机关及已核对的常设机关结构。"
     scopeNote := "固定原文。不推定未明文的组织关系或个案机关身份。"
     supporting := [⟨constitutionFamily.source .enacted1954 54 "1" "省、直辖市、县、市、市辖区、乡、民族乡、镇设立人民代表大会和人民委员会。",.relatedProvision,"本版行政单位范围。 "⟩] },
   layoutRules ⟨peopleCommitteeType,[.province,.municipality,.county,.city,.municipalDistrict,.township,.ethnicTownship,.town],none,none,.undetermined⟩⟩

@[legal_model] def localLayout1975 : LegalModel ((Unit → Option OrgType) × (Unit → Option Level → Option OrgType)) :=
  ⟨{ source := constitutionFamily.source .enacted1975 22 "1" "地方各级革命委员会是地方各级人民代表大会的常设机关，同时又是地方各级人民政府。"
     methods := [.literal,.historical,.systematic]
     conclusion := "1975年宪法明确地方机关及已核对的常设机关结构。"
     scopeNote := "固定原文。不推定未明文的组织关系或个案机关身份。"
     supporting := [⟨constitutionFamily.source .enacted1975 21 "2" "省、直辖市的人民代表大会每届任期五年。地区、市、县的人民代表大会每届任期三年。农村人民公社、镇的人民代表大会每届任期两年。",.relatedProvision,"本版行政单位范围。 "⟩,⟨constitutionFamily.source .enacted1975 24 "1" "自治区、自治州、自治县都是民族自治地方，它的自治机关是人民代表大会和革命委员会。",.relatedProvision,"本版民族自治机关。 "⟩] },
   layoutRules ⟨revolutionaryCommitteeType,[.province,.municipality,.region,.city,.county,.peopleCommune,.town,.autonomousRegion,.autonomousPrefecture,.autonomousCounty],some revolutionaryCommitteeType,some revolutionaryCommitteeType,.undetermined⟩⟩

@[legal_versioned_model] def local1978Layouts :=
  CnLaw.LegalModel.Versioned.fromEditions constitutionFamily layoutRules [
    .at .enacted1978 37 "1" "地方各级革命委员会，即地方各级人民政府，是地方各级人民代表大会的执行机关，是地方各级国家行政机关。"
      (fun src => { source := src, methods := [.literal,.historical,.systematic]
                    conclusion := "1978年宪法明确地方机关及已核对的常设机关结构。"
                    scopeNote := "固定原文。不推定未明文的组织关系或个案机关身份。"
                    supporting := [⟨constitutionFamily.source .enacted1978 34 "1" "省、直辖市、县、市、市辖区、人民公社、镇设立人民代表大会和革命委员会。",.relatedProvision,"本版行政单位范围。 "⟩,⟨constitutionFamily.source .enacted1978 38 "1" "自治区、自治州、自治县的自治机关是人民代表大会和革命委员会。",.relatedProvision,"本版民族自治机关。 "⟩] })
      ⟨revolutionaryCommitteeType,[.province,.municipality,.county,.city,.municipalDistrict,.peopleCommune,.town,.autonomousRegion,.autonomousPrefecture,.autonomousCounty],some revolutionaryCommitteeType,none,.undetermined⟩,
    .at .amended1979 37 "1" "地方各级人民政府，是地方各级人民代表大会的执行机关，是地方各级国家行政机关。"
      (fun src => { source := src, methods := [.literal,.historical,.systematic]
                    conclusion := "1979年宪法明确地方机关及已核对的常设机关结构。"
                    scopeNote := "官方修正案重建工作文本，未取得独立整合本。不推定未明文的组织关系或个案机关身份。"
                    supporting := [⟨constitutionFamily.source .amended1979 34 "1" "省、直辖市、县、市、市辖区、镇设立人民代表大会和人民政府；人民公社设立人民代表大会和管理委员会。",.relatedProvision,"本版行政单位范围。 "⟩,⟨constitutionFamily.source .amended1979 35 "4" "县和县以上的地方各级人民代表大会设立常务委员会，它是本级人民代表大会的常设机关，对本级人民代表大会负责并报告工作，它的组织和职权由法律规定。",.relatedProvision,"本版明示常设机关设置。 "⟩,⟨constitutionFamily.source .amended1979 38 "1" "自治区、自治州、自治县的自治机关是人民代表大会和人民政府。",.relatedProvision,"本版民族自治机关。 "⟩] })
      ⟨localGovernmentType,[.province,.municipality,.county,.city,.municipalDistrict,.peopleCommune,.town,.autonomousRegion,.autonomousPrefecture,.autonomousCounty],some communeCommitteeType,none,.established⟩,
    .at .amended1980 37 "1" "地方各级人民政府，是地方各级人民代表大会的执行机关，是地方各级国家行政机关。"
      (fun src => { source := src, methods := [.literal,.historical,.systematic]
                    conclusion := "1980年宪法明确地方机关及已核对的常设机关结构。"
                    scopeNote := "官方修正案重建工作文本，未取得独立整合本。不推定未明文的组织关系或个案机关身份。"
                    supporting := [⟨constitutionFamily.source .amended1980 34 "1" "省、直辖市、县、市、市辖区、镇设立人民代表大会和人民政府；人民公社设立人民代表大会和管理委员会。",.relatedProvision,"本版行政单位范围。 "⟩,⟨constitutionFamily.source .amended1980 35 "4" "县和县以上的地方各级人民代表大会设立常务委员会，它是本级人民代表大会的常设机关，对本级人民代表大会负责并报告工作，它的组织和职权由法律规定。",.relatedProvision,"本版明示常设机关设置。 "⟩,⟨constitutionFamily.source .amended1980 38 "1" "自治区、自治州、自治县的自治机关是人民代表大会和人民政府。",.relatedProvision,"本版民族自治机关。 "⟩] })
      ⟨localGovernmentType,[.province,.municipality,.county,.city,.municipalDistrict,.peopleCommune,.town,.autonomousRegion,.autonomousPrefecture,.autonomousCounty],some communeCommitteeType,none,.established⟩
  ] (namedProjections := [(.enacted1978,"localLayout1978"),(.amended1979,"localLayout1979"),(.amended1980,"localLayout1980")])

@[legal_versioned_model] def local1982Layouts :=
  CnLaw.LegalModel.Versioned.fromEditions constitutionFamily layoutRules [
    .at .enacted1982 105 "1" "地方各级人民政府是地方各级国家权力机关的执行机关，是地方各级国家行政机关。"
      (fun src => { source := src, methods := [.literal,.historical,.systematic]
                    conclusion := "1982年宪法明确地方机关及已核对的常设机关结构。"
                    scopeNote := "固定原文。不推定未明文的组织关系或个案机关身份。"
                    supporting := [⟨constitutionFamily.source .enacted1982 95 "1" "省、直辖市、县、市、市辖区、乡、民族乡、镇设立人民代表大会和人民政府。",.relatedProvision,"本版行政单位范围。 "⟩,⟨constitutionFamily.source .enacted1982 96 "2" "县级以上的地方各级人民代表大会设立常务委员会。",.relatedProvision,"本版明示常设机关设置。 "⟩,⟨constitutionFamily.source .enacted1982 112 "1" "民族自治地方的自治机关是自治区、自治州、自治县的人民代表大会和人民政府。",.relatedProvision,"本版民族自治机关。 "⟩] })
      ⟨localGovernmentType,(unitsInFirstParagraph ++ ethnicAutonomousAreas),none,none,.established⟩,
    .at .amended1988 105 "1" "地方各级人民政府是地方各级国家权力机关的执行机关，是地方各级国家行政机关。"
      (fun src => { source := src, methods := [.literal,.historical,.systematic]
                    conclusion := "1988年宪法明确地方机关及已核对的常设机关结构。"
                    scopeNote := "官方修正案重建工作文本，未取得独立整合本。不推定未明文的组织关系或个案机关身份。"
                    supporting := [⟨constitutionFamily.source .amended1988 95 "1" "省、直辖市、县、市、市辖区、乡、民族乡、镇设立人民代表大会和人民政府。",.relatedProvision,"本版行政单位范围。 "⟩,⟨constitutionFamily.source .amended1988 96 "2" "县级以上的地方各级人民代表大会设立常务委员会。",.relatedProvision,"本版明示常设机关设置。 "⟩,⟨constitutionFamily.source .amended1988 112 "1" "民族自治地方的自治机关是自治区、自治州、自治县的人民代表大会和人民政府。",.relatedProvision,"本版民族自治机关。 "⟩] })
      ⟨localGovernmentType,(unitsInFirstParagraph ++ ethnicAutonomousAreas),none,none,.established⟩,
    .at .amended1993 105 "1" "地方各级人民政府是地方各级国家权力机关的执行机关，是地方各级国家行政机关。"
      (fun src => { source := src, methods := [.literal,.historical,.systematic]
                    conclusion := "1993年宪法明确地方机关及已核对的常设机关结构。"
                    scopeNote := "官方修正案重建工作文本，未取得独立整合本。不推定未明文的组织关系或个案机关身份。"
                    supporting := [⟨constitutionFamily.source .amended1993 95 "1" "省、直辖市、县、市、市辖区、乡、民族乡、镇设立人民代表大会和人民政府。",.relatedProvision,"本版行政单位范围。 "⟩,⟨constitutionFamily.source .amended1993 96 "2" "县级以上的地方各级人民代表大会设立常务委员会。",.relatedProvision,"本版明示常设机关设置。 "⟩,⟨constitutionFamily.source .amended1993 112 "1" "民族自治地方的自治机关是自治区、自治州、自治县的人民代表大会和人民政府。",.relatedProvision,"本版民族自治机关。 "⟩] })
      ⟨localGovernmentType,(unitsInFirstParagraph ++ ethnicAutonomousAreas),none,none,.established⟩,
    .at .amended1999 105 "1" "地方各级人民政府是地方各级国家权力机关的执行机关，是地方各级国家行政机关。"
      (fun src => { source := src, methods := [.literal,.historical,.systematic]
                    conclusion := "1999年宪法明确地方机关及已核对的常设机关结构。"
                    scopeNote := "官方修正案重建工作文本，未取得独立整合本。不推定未明文的组织关系或个案机关身份。"
                    supporting := [⟨constitutionFamily.source .amended1999 95 "1" "省、直辖市、县、市、市辖区、乡、民族乡、镇设立人民代表大会和人民政府。",.relatedProvision,"本版行政单位范围。 "⟩,⟨constitutionFamily.source .amended1999 96 "2" "县级以上的地方各级人民代表大会设立常务委员会。",.relatedProvision,"本版明示常设机关设置。 "⟩,⟨constitutionFamily.source .amended1999 112 "1" "民族自治地方的自治机关是自治区、自治州、自治县的人民代表大会和人民政府。",.relatedProvision,"本版民族自治机关。 "⟩] })
      ⟨localGovernmentType,(unitsInFirstParagraph ++ ethnicAutonomousAreas),none,none,.established⟩,
    .at .amended2004 105 "1" "地方各级人民政府是地方各级国家权力机关的执行机关，是地方各级国家行政机关。"
      (fun src => { source := src, methods := [.literal,.historical,.systematic]
                    conclusion := "2004年宪法明确地方机关及已核对的常设机关结构。"
                    scopeNote := "固定原文。不推定未明文的组织关系或个案机关身份。"
                    supporting := [⟨constitutionFamily.source .amended2004 95 "1" "省、直辖市、县、市、市辖区、乡、民族乡、镇设立人民代表大会和人民政府。",.relatedProvision,"本版行政单位范围。 "⟩,⟨constitutionFamily.source .amended2004 96 "2" "县级以上的地方各级人民代表大会设立常务委员会。",.relatedProvision,"本版明示常设机关设置。 "⟩,⟨constitutionFamily.source .amended2004 112 "1" "民族自治地方的自治机关是自治区、自治州、自治县的人民代表大会和人民政府。",.relatedProvision,"本版民族自治机关。 "⟩] })
      ⟨localGovernmentType,(unitsInFirstParagraph ++ ethnicAutonomousAreas),none,none,.established⟩,
    .at .amended2018 105 "1" "地方各级人民政府是地方各级国家权力机关的执行机关，是地方各级国家行政机关。"
      (fun src => { source := src, methods := [.literal,.historical,.systematic]
                    conclusion := "2018年宪法明确地方机关及已核对的常设机关结构。"
                    scopeNote := "固定原文。不推定未明文的组织关系或个案机关身份。"
                    supporting := [⟨constitutionFamily.source .amended2018 95 "1" "省、直辖市、县、市、市辖区、乡、民族乡、镇设立人民代表大会和人民政府。",.relatedProvision,"本版行政单位范围。 "⟩,⟨constitutionFamily.source .amended2018 96 "2" "县级以上的地方各级人民代表大会设立常务委员会。",.relatedProvision,"本版明示常设机关设置。 "⟩,⟨constitutionFamily.source .amended2018 112 "1" "民族自治地方的自治机关是自治区、自治州、自治县的人民代表大会和人民政府。",.relatedProvision,"本版民族自治机关。 "⟩] })
      ⟨localGovernmentType,(unitsInFirstParagraph ++ ethnicAutonomousAreas),none,none,.established⟩
  ] (namedProjections := [(.enacted1982,"localLayout1982"),(.amended1988,"localLayout1988"),(.amended1993,"localLayout1993"),(.amended1999,"localLayout1999"),(.amended2004,"localLayout2004"),(.amended2018,"localLayout2018")])

@[legal_auxiliary "聚合实际独立制宪规则与版本组；不将条号不同误作已登记沿革"]
def localLayouts : List (LegalModel ((Unit → Option OrgType) × (Unit → Option Level → Option OrgType))) :=
  [localLayout1954,localLayout1975] ++ local1978Layouts.rules ++ local1982Layouts.rules

/-- 固定或重建的旧正文按实际规则及辅助法源生成独立文本见证。 -/
@[norm_projection] def localHistoricalTexts : LegalModel.HistoricalQuotationProjection :=
  LegalModel.HistoricalQuotationProjection.ofModels localLayouts

/-- 无相应规则时不回退到现行机关。 -/
@[legal_auxiliary "仅调用实际版别已绑定的规则"]
def executiveAt? (edition : Edition) (unit : Unit) : Option OrgType := do
  let rules ← LegalModel.expectedAtEdition? constitutionFamily localLayouts edition
  rules.1 unit

@[legal_auxiliary "仅调用实际版别已绑定的规则"]
def standingAt? (edition : Edition) (unit : Unit) (level : Option Level) : Option OrgType := do
  let rules ← LegalModel.expectedAtEdition? constitutionFamily localLayouts edition
  rules.2 unit level

-- 1975的双重地位不可回填1978文字中的组织关系；1979明文改用分立机关。
example : standingAt? .enacted1975 .county (some .county) = some revolutionaryCommitteeType := by decide
example : standingAt? .enacted1978 .county (some .county) = none := by decide
example : standingAt? .amended1979 .county (some .county) = some localStandingCommitteeType := by decide
example : executiveAt? .enacted1954 .county = some peopleCommitteeType := by decide
example : executiveAt? .amended1980 .peopleCommune = some communeCommitteeType := by decide
example : executiveAt? .amended2018 .peopleCommune = none := by decide

end CnLaw.Semantics.Constitution.LocalOrgans.History
