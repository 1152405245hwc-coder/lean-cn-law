import CnLaw.Semantics.Constitution.Editions
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国宪法第30、31条及1975年第21条第二款：行政区划与特别行政区

行政区划的法定类别来自具体宪法正文，不在内核中列举。
第30条规定行政区划类型和若干直接划分关系，并不枚举实际的行政区划名称或证明现实隶属关系。
“较大的市”的身份另需适用法律和外部证据；同一个“市”字不能自动推出层级。
第31条另规定特别行政区制度的法律依据，不能推定适用第30条的每一普通地方规则。
-/
namespace CnLaw.Semantics.Constitution.LocalOrgans

open CnLaw CnLaw.Organization

/-- 宪法第30、31、95条所用行政区划类别的统一类型。
保留原地方机关专题的名称以便调用方复用同一类型；地区、人民公社是历史制度的分类，不能放进2018年各款的现行名单。 -/
@[legal_model, legal_non_action] inductive Unit where
  | province | municipality | county | city | municipalDistrict | township | ethnicTownship | town
  | autonomousRegion | autonomousPrefecture | autonomousCounty | specialAdministrativeRegion
  | region | peopleCommune
  deriving DecidableEq, Repr

/-! ## 历史行政区划类别（1975年宪法第21条第二款） -/

namespace History

/-- 1975年条文中明列地区及农村人民公社的地方人大任期类别。
旧区划类别仍用共同 Unit 表示，但从未进入2018年各款的当前单位名单。 -/
@[legal_model] def historicalTerritories : LegalModel (List Unit) :=
  ⟨{ source := constitutionFamily.source .enacted1975 21 "2" "省、直辖市的人民代表大会每届任期五年。地区、市、县的人民代表大会每届任期三年。农村人民公社、镇的人民代表大会每届任期两年。"
     methods := [.literal,.historical]
     conclusion := "地区和农村人民公社是该版明列的历史行政组织单位。"
     scopeNote := "不将地区、人民公社的历史政权体制与现行区划混同。" }, [.region,.peopleCommune]⟩

@[legal_model] def historicalTerritoriesMapping : LegalModel.EnumerationMapping historicalTerritories :=
  { entries := [("地区",[.region]),("农村人民公社",[.peopleCommune])] }

end History

/-! ## 第30条第一款：三个明列的分层关系 -/

/-- 全国直接划分的三类；不是所有地域名称的全集。 -/
@[legal_model] def firstLevelUnits : List Unit := [.province,.autonomousRegion,.municipality]

@[legal_model] def firstLevelBinding : LegalModel (List Unit) :=
  ⟨{ source := constitutionFamily.source .amended2018 30 "1.1" "（一）全国分为省、自治区、直辖市；"
     methods := [.literal]
     conclusion := "第30条第一项列明三种全国直接划分的普通行政区划。"
     scopeNote := "不将本项未列明的特别行政区误判为不存在；另见第31条。" }, firstLevelUnits⟩

@[legal_model] def firstLevelMapping : LegalModel.EnumerationMapping firstLevelBinding :=
  { entries := [("省",[.province]),("自治区",[.autonomousRegion]),("直辖市",[.municipality])] }

/-- 省、自治区下的四类单位。直接层级关系的具体地域身份另查。 -/
@[legal_model] def provincialChildren : List Unit := [.autonomousPrefecture,.county,.autonomousCounty,.city]

@[legal_model] def provincialChildrenBinding : LegalModel (List Unit) :=
  ⟨{ source := constitutionFamily.source .amended2018 30 "1.2" "（二）省、自治区分为自治州、县、自治县、市；"
     methods := [.literal]
     conclusion := "本项列明省、自治区划分的四类行政单位。"
     scopeNote := "不认定某个实际市与其他行政区域的隶属关系。" }, provincialChildren⟩

@[legal_model] def provincialChildrenMapping : LegalModel.EnumerationMapping provincialChildrenBinding :=
  { entries := [("自治州",[.autonomousPrefecture]),("县",[.county]),("自治县",[.autonomousCounty]),("市",[.city])] }

@[legal_model] def countyChildren : List Unit := [.township,.ethnicTownship,.town]

@[legal_model] def countyChildrenBinding : LegalModel (List Unit) :=
  ⟨{ source := constitutionFamily.source .amended2018 30 "1.3" "（三）县、自治县分为乡、民族乡、镇。"
     methods := [.literal]
     conclusion := "县、自治县下明列乡、民族乡、镇。"
     scopeNote := "本项仅明确行政区域的划分类型。" }, countyChildren⟩

@[legal_model] def countyChildrenMapping : LegalModel.EnumerationMapping countyChildrenBinding :=
  { entries := [("乡",[.township]),("民族乡",[.ethnicTownship]),("镇",[.town])] }

/-! ### 第30条第一款的完整结构对照

将已绑定的三个子项合成父子关系集合。实际全国 Norm 把三项存为一个父款记录，
本投影按父款原文对照，不以抽取列表位置推定缺少的项号。
-/

@[legal_model] def firstParagraphEdges : List (Option Unit × Unit) :=
  firstLevelUnits.map (fun child => (none,child)) ++
  ([Unit.province,.autonomousRegion].flatMap (fun parent =>
    provincialChildren.map (fun child => (some parent,child)))) ++
  ([Unit.county,.autonomousCounty].flatMap (fun parent =>
    countyChildren.map (fun child => (some parent,child))))

@[legal_model] def firstParagraphEdgesBinding : LegalModel (List (Option Unit × Unit)) :=
  ⟨{ source := constitutionFamily.source .amended2018 30 "1" "中华人民共和国的行政区域划分如下：\n（一）全国分为省、自治区、直辖市；\n（二）省、自治区分为自治州、县、自治县、市；\n（三）县、自治县分为乡、民族乡、镇。"
     methods := [.literal,.systematic]
     conclusion := "第30条首款的三个分层列举形成完整的父子类别配对。"
     scopeNote := "无编号全国父节点只表示本款的全国范围，不生成具体地域标识。"
     supporting := [⟨firstLevelBinding.reading.source,.relatedProvision,"第一项。 "⟩,
       ⟨provincialChildrenBinding.reading.source,.relatedProvision,"第二项。 "⟩,
       ⟨countyChildrenBinding.reading.source,.relatedProvision,"第三项。 "⟩] }, firstParagraphEdges⟩

@[legal_model] def firstParagraphEdgesMapping : LegalModel.EnumerationMapping firstParagraphEdgesBinding :=
  { entries := [("中华人民共和国的行政区域划分如下：\n（一）全国分为省、自治区、直辖市",firstLevelUnits.map (fun child => (none,child))),
    ("省、自治区分为自治州、县、自治县、市",[Unit.province,.autonomousRegion].flatMap (fun parent =>
      provincialChildren.map (fun child => (some parent,child)))),
    ("县、自治县分为乡、民族乡、镇",[Unit.county,.autonomousCounty].flatMap (fun parent =>
      countyChildren.map (fun child => (some parent,child))))] }

/-- 主语、下级类别均解码到已经绑定的区划对象；未知用语保持待定。 -/
@[legal_auxiliary "仅为首款已绑定区划名称的有限解码工具"]
def firstParagraphUnit? (word : String) : Option Unit := do
  let [unit] ← firstLevelMapping.decode word <|> provincialChildrenMapping.decode word <|> countyChildrenMapping.decode word | none
  return unit

/-- 仅处理本条三个带明确印刷编号的分层表达，不把一般中文解析当法律判断。 -/
@[legal_auxiliary "本款结构对照的有限分组工具"]
def decodeFirstParagraph (text : String) : Option (List (Option Unit × Unit)) := do
  let body ← text.dropPrefix? "行政区域划分如下："
  let groups := body.toString.splitOn "；"
  let marker := fun (group : String) =>
    ["（一）","（二）","（三）"].find? (fun mark => group.startsWith mark)
  let marks ← groups.mapM marker
  guard (decide (marks.Perm ["（一）","（二）","（三）"]))
  let decoded ← groups.mapM fun group => do
    let mark ← marker group
    let [rawParents,rawChildren] := (group.drop mark.length).toString.splitOn "分为" | none
    let parents ← if rawParents == "全国" then some [none]
      else (rawParents.splitOn "、").mapM (fun word => (firstParagraphUnit? word).map some)
    let children ← (rawChildren.splitOn "、").mapM firstParagraphUnit?
    return parents.flatMap (fun parent => children.map (fun child => (parent,child)))
  return decoded.flatten

@[norm_projection] def firstParagraphProjection : LegalModel.EnumerationProjection firstParagraphEdgesBinding :=
  { relation := .composition, actor := "中华人民共和国"
    prerequisites := [], decode := decodeFirstParagraph
    variants := [(fun text => text.replace "自治州、县、自治县、市" "县、自治州、自治县、市", some true),
                 (fun text => text.replace "省、自治区分为" "县、自治区分为", some false),
                 (fun text => text.replace "民族乡" "未知地区", none)]
    wrongActors := ["国务院"], joinPrintedLines := true }

/-! ## 第30条第二款：直辖市、较大的市及自治州 -/

/-- “区”在本款直辖市及较大的市的上下文表达市辖区；不是无条件将所有“区”或“市”归为同一层级。 -/
@[legal_model] def cityChildren : List Unit := [.municipalDistrict,.county]

@[legal_model] def cityChildrenBinding : LegalModel (List Unit) :=
  ⟨{ source := constitutionFamily.source .amended2018 30 "2" "直辖市和较大的市分为区、县。自治州分为县、自治县、市。"
     methods := [.literal,.systematic]
     conclusion := "直辖市与较大的市下明列区、县；本处的区按市辖区解释。"
     scopeNote := "较大的市需另有法律及事实依据。"
     supporting := [⟨constitutionFamily.source .amended2018 95 "1" "省、直辖市、县、市、市辖区、乡、民族乡、镇设立人民代表大会和人民政府。",.relatedProvision,"市辖区的宪法表述。 "⟩] }, cityChildren⟩

@[legal_model] def cityChildrenMapping : LegalModel.EnumerationMapping cityChildrenBinding :=
  { entries := [("区",[.municipalDistrict]),("县",[.county])] }

@[legal_model] def prefectureChildren : List Unit := [.county,.autonomousCounty,.city]

@[legal_model] def prefectureChildrenBinding : LegalModel (List Unit) :=
  ⟨{ source := constitutionFamily.source .amended2018 30 "2" "直辖市和较大的市分为区、县。自治州分为县、自治县、市。"
     methods := [.literal]
     conclusion := "自治州下明列县、自治县、市。"
     scopeNote := "不将自治州与省、自治区的直接下级清单混同。" }, prefectureChildren⟩

@[legal_model] def prefectureChildrenMapping : LegalModel.EnumerationMapping prefectureChildrenBinding :=
  { entries := [("县",[.county]),("自治县",[.autonomousCounty]),("市",[.city])] }

/-- 按实际条文明列的类型关系判断。对较大的市须先获得其法律分类证据；
明文未覆盖的其他情形保持待定，不推定真实隶属。 -/
@[legal_model] def directSubdivision (parent child : Unit) (largerCity : FactStatus) : FactStatus :=
  match parent with
  | .province | .autonomousRegion => .ofBool (provincialChildren.contains child)
  | .county | .autonomousCounty => .ofBool (countyChildren.contains child)
  | .municipality => .ofBool (cityChildren.contains child)
  | .city => if cityChildren.contains child then largerCity else .undetermined
  | .autonomousPrefecture => .ofBool (prefectureChildren.contains child)
  | _ => .undetermined

@[legal_model] def directSubdivisionBinding : LegalModel (Unit → Unit → FactStatus → FactStatus) :=
  ⟨{ source := cityChildrenBinding.reading.source
     methods := [.literal,.systematic]
     conclusion := "按第30条各项分别确定明列的上下级行政区域类别。"
     scopeNote := "类型关系不等于实际地域隶属。较大的市不能由同名或人口阈值自行确定。"
     supporting := [⟨provincialChildrenBinding.reading.source,.relatedProvision,"省、自治区。 "⟩,
      ⟨countyChildrenBinding.reading.source,.relatedProvision,"县、自治县。 "⟩] }, directSubdivision⟩

/-- 第2款逐一表达父类、子类及已核实的划分关系。
较大的市的资格是外部事实，不能由同为“市”而自动确定。 -/
@[legal_model] def secondParagraphEdges : LegalModel (List (Unit × Unit × FactStatus)) :=
  ⟨{ cityChildrenBinding.reading with conclusion := "直辖市及较大的市划分区县；自治州划分县、自治县和市。" },
    ([Unit.municipality,.city].flatMap fun parent => cityChildren.map fun child =>
      (parent,child,directSubdivision parent child .established)) ++
    (prefectureChildren.map fun child => (.autonomousPrefecture,child,directSubdivision .autonomousPrefecture child .established))⟩

@[legal_model] def secondParagraphEdgesMapping : LegalModel.EnumerationMapping secondParagraphEdges :=
  { entries := [("直辖市和较大的市分为区、县",[(.municipality,.municipalDistrict,.established),(.municipality,.county,.established),
       (.city,.municipalDistrict,.established),(.city,.county,.established)]),
      ("自治州分为县、自治县、市",[(.autonomousPrefecture,.county,.established),(.autonomousPrefecture,.autonomousCounty,.established),
       (.autonomousPrefecture,.city,.established)])] }

@[norm_projection] def secondParagraphEdgesProjection : LegalModel.EnumerationProjection secondParagraphEdges :=
  { relation := .composition,actor := "直辖市和较大的市、自治州",prerequisites := []
    decode := LegalModel.decodeCoveredClauses "。" secondParagraphEdgesMapping.decode,auditModelOmissions := true }

example (larger : FactStatus) : directSubdivision .city .county larger = larger := by
  cases larger <;> decide

/-! ## 第30条第三款：民族自治地方 -/

@[legal_model] def ethnicAutonomousAreas : List Unit := [.autonomousRegion,.autonomousPrefecture,.autonomousCounty]

@[legal_model] def ethnicAutonomousAreasBinding : LegalModel (List Unit) :=
  ⟨{ source := constitutionFamily.source .amended2018 30 "3" "自治区、自治州、自治县都是民族自治地方。"
     methods := [.literal]
     conclusion := "本款三类属于民族自治地方；民族乡不在本款清单。"
     scopeNote := "不否定民族乡依其他条文取得相应职权。" }, ethnicAutonomousAreas⟩

@[legal_model] def ethnicAutonomousAreasMapping : LegalModel.EnumerationMapping ethnicAutonomousAreasBinding :=
  { entries := [("自治区、自治州、自治县都是民族自治地方",[.autonomousRegion,.autonomousPrefecture,.autonomousCounty])] }

@[norm_projection] def ethnicAutonomousAreasProjection : LegalModel.EnumerationProjection ethnicAutonomousAreasBinding :=
  { relation := .composition,actor := "自治区、自治州、自治县",prerequisites := []
    decode := fun text => ethnicAutonomousAreasMapping.decode ("自治区、自治州、自治县" ++ text)
    auditModelOmissions := true }

/-! ## 第31条：特别行政区与普通行政区划的区别 -/

@[legal_model] def specialRegion : LegalModel (List Unit) :=
  ⟨{ source := constitutionFamily.source .amended2018 31 "1" "国家在必要时得设立特别行政区。在特别行政区内实行的制度按照具体情况由全国人民代表大会以法律规定。"
     methods := [.literal]
     conclusion := "可在必要时设立特别行政区，区内制度由全国人大以法律规定。"
     scopeNote := "不将普通行政区的层级和权限默认适用于特别行政区。" }, [.specialAdministrativeRegion]⟩

@[legal_model] def specialRegionMapping : LegalModel.EnumerationMapping specialRegion :=
  { entries := [("特别行政区",[.specialAdministrativeRegion])] }

/-- 同为市，若未证实为较大的市，则本条的区县划分判断待定。 -/
example : directSubdivision .city .municipalDistrict .undetermined = .undetermined := by decide
example : directSubdivision .city .municipalDistrict .established = .established := by decide
example : directSubdivision .autonomousPrefecture .autonomousPrefecture .established = .negated := by decide
example : ethnicAutonomousAreas.contains .ethnicTownship = false := by decide

end CnLaw.Semantics.Constitution.LocalOrgans
