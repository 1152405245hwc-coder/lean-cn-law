import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.HistoricalOrganization
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 地方各级人民代表大会和地方各级人民政府组织法第85条（2022年修正）

2022年3月11日通过修正，3月12日起施行，正文据固定全国语料及受权发布全文：
https://www.xinhuanet.com/politics/2022-03/12/c_1128462891.htm
本条分别规定省、自治区人民政府的派出机关，县、自治县人民政府的区公所，
以及市辖区、不设区的市人民政府的街道办事处。具体设立须核对批准主体及必要性；
没有明示必要性条件的第三款不擅自加条件。机构类别与实际机构身份不同。
历史行政公署的宪法依据变化不意味着该具体机关已经撤销、改名或承继。
-/
namespace CnLaw.Semantics.LocalOrganization

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.LocalOrgans
open CnLaw.Semantics.Constitution.LocalOrgans.History
open CnLaw.Semantics.OrganizationAuthority

inductive Edition where | amended2022 deriving DecidableEq, Repr

@[legal_edition_family] def localOrganizationFamily : CnLaw.Edition.Family Edition :=
  { instrument := "cn_02_001"
    registered := [(.amended2022, ⟨⟨"cn_02_001","2022-03-11"⟩,
      "中华人民共和国地方各级人民代表大会和地方各级人民政府组织法"⟩)]
    nonempty := by decide, sameInstrument := by decide, uniqueKeys := by decide, uniqueValues := by decide }

/-! ## 共同表示：设立机关、批准机关及个案事实 -/

/-- 区划与不设区限定分开；普通“市”的类型值不证明其是否设区。 -/
@[legal_model] structure DispatchRule where
  areas : List (CnLaw.Semantics.Constitution.LocalOrgans.Unit × Bool)
  target : OrgType
  approver : OrgRef
  approverAreas : List CnLaw.Semantics.Constitution.LocalOrgans.Unit
  immediateUpper : Bool
  needsNecessity : Bool
  deriving DecidableEq

/-- 具体批准机关档案和批准决定分别核验。类别符合不能代替具体机关身份；
上一级关系是实际组织关系，不能用固定区划名单替代。 -/
@[legal_model] structure DispatchFacts where
  founderKind : OrgType
  targetKind : OrgType
  area : CnLaw.Semantics.Constitution.LocalOrgans.Unit
  cityWithoutDistricts : FactStatus
  founderVerified : FactStatus
  necessity : FactStatus
  approvalIdentity : Option OrgId
  approvalCategory : Option OrgType
  approvalArea : Option CnLaw.Semantics.Constitution.LocalOrgans.Unit
  approvalActorVerified : FactStatus
  upperRelationship : FactStatus
  approvalDecision : FactStatus

/-- 返回本款设立条件的评价。规则范围之外的组织、缺少实际机关身份或地域
证据均不默认为合法或违法；明确不满足本款条件不推定其他法律没有授权。 -/
@[legal_model] def dispatchAllowed (rule : DispatchRule) (facts : DispatchFacts) : FactStatus :=
  if facts.founderKind != localGovernmentType || facts.targetKind != rule.target then .undetermined else
  match rule.areas.find? (fun area => area.1 == facts.area) with
  | none => .undetermined
  | some (_,requiresNoDistricts) =>
    let actorMatches := match rule.approver with
      | .organization id => facts.approvalIdentity.map (fun actual => FactStatus.ofBool (actual == id)) |>.getD .undetermined
      | .organizationType kind =>
        match facts.approvalIdentity, facts.approvalCategory with
        | some _, some actual => FactStatus.ofBool (actual == kind)
        | _, _ => .undetermined
      | .unidentified => .undetermined
    let areaMatches := if rule.approverAreas.isEmpty then .established
      else facts.approvalArea.map (fun area => FactStatus.ofBool (rule.approverAreas.contains area)) |>.getD .undetermined
    FactStatus.all [facts.founderVerified, if requiresNoDistricts then facts.cityWithoutDistricts else .established,
      if rule.needsNecessity then facts.necessity else .established, actorMatches, areaMatches,
      if rule.immediateUpper then facts.upperRelationship else .established,
      facts.approvalActorVerified, facts.approvalDecision]

/-- 精确区划词项的解析由本条提供；不把“市”的名称推断为确定层级。 -/
@[legal_auxiliary "第85条三款共用的主体语法，仅解析已有词项映射"]
def decodeFounderAreas {model : LegalModel (List (CnLaw.Semantics.Constitution.LocalOrgans.Unit × Bool))}
    (mapping : LegalModel.EnumerationMapping model) (text : String) : Option (List (CnLaw.Semantics.Constitution.LocalOrgans.Unit × Bool)) := do
  let areas ← text.dropSuffix? "的人民政府"
  LegalModel.decodeCoveredClauses "、" mapping.decode areas.toString

@[legal_auxiliary "从已核对设立语句提取目标类别，保留本款固定词尾"]
def decodeDispatchTarget {model : LegalModel (List OrgType)}
    (mapping : LegalModel.EnumerationMapping model) (tail text : String) : Option (List OrgType) := do
  let rest ← text.dropPrefix? "可以设立若干"
  let term ← if tail.isEmpty then some rest else rest.toString.dropSuffix? tail
  mapping.decode term.toString

/-! ## 第一款：省、自治区的派出机关 -/

@[legal_model] def dispatchedOrganType : OrgType := ⟨"prc.local_government.dispatched_organ"⟩
@[legal_model] def dispatchedOrganClass : LegalModel OrgType :=
  ⟨{ source := localOrganizationFamily.source .amended2022 85 "1" "省、自治区的人民政府在必要的时候，经国务院批准，可以设立若干派出机关。"
     methods := [.literal]
     conclusion := "派出机关是本款的法定组织类别。"
     scopeNote := "不从一般类别推定历史行政公署的存续或具体权限。" }, dispatchedOrganType⟩
@[legal_model, legal_organization] def dispatchedOrganNames : IdentityNames dispatchedOrganClass :=
  ⟨["派出机关"], by decide, by decide, by decide, false, []⟩

@[legal_model] def provincialDispatch : LegalModel DispatchRule :=
  ⟨dispatchedOrganClass.reading,
   ⟨[(.province,false),(.autonomousRegion,false)],dispatchedOrganType,.organization stateCouncilOrgId,[],false,true⟩⟩
@[legal_model] def provincialPermission : LegalModel (DispatchFacts → FactStatus) :=
  ⟨provincialDispatch.reading, dispatchAllowed provincialDispatch.expected⟩
@[legal_model] def provincialFounders : LegalModel (List (CnLaw.Semantics.Constitution.LocalOrgans.Unit × Bool)) :=
  ⟨provincialDispatch.reading, provincialDispatch.expected.areas⟩
@[legal_model] def provincialFoundersMapping : LegalModel.EnumerationMapping provincialFounders :=
  ⟨[("省",[(.province,false)]),("自治区",[(.autonomousRegion,false)])],
    by decide, by decide, by decide, by decide⟩
@[norm_projection] def provincialDispatchProjection : LegalModel.EnumerationProjection provincialFounders :=
  { relation := .permission, paragraphRelations := [.permission]
    focus := .subject "可以设立若干派出机关"
    prerequisites := ["在必要的时候，经国务院批准"]
    decode := decodeFounderAreas provincialFoundersMapping
    variants := [(fun t => t.replace "省、自治区" "自治区、省",some true),
                 (fun t => t.replace "省、自治区" "省",some false)]
    wrongStatements := ["可以设立若干街道办事处"], auditModelOmissions := true }

@[legal_model] def provincialTarget : LegalModel (List OrgType) :=
  ⟨provincialDispatch.reading,[provincialDispatch.expected.target]⟩
@[legal_model] def provincialTargetMapping : LegalModel.EnumerationMapping provincialTarget :=
  ⟨[("派出机关",[dispatchedOrganType])], by decide, by decide, by decide, by decide⟩
@[norm_projection] def provincialTargetProjection : LegalModel.EnumerationProjection provincialTarget :=
  { relation := .permission, paragraphRelations := [.permission], actor := "省、自治区的人民政府"
    prerequisites := ["在必要的时候，经国务院批准"], decode := decodeDispatchTarget provincialTargetMapping ""
    variants := [(fun t => t.replace "派出机关" "街道办事处",none)], auditModelOmissions := true }

/-! ## 第二款：区公所 -/

@[legal_model] def districtOfficeType : OrgType := ⟨"prc.local_government.district_office"⟩
@[legal_model] def districtOfficeClass : LegalModel OrgType :=
  ⟨{ source := localOrganizationFamily.source .amended2022 85 "2" "县、自治县的人民政府在必要的时候，经省、自治区、直辖市的人民政府批准，可以设立若干区公所，作为它的派出机关。"
     methods := [.literal]
     conclusion := "区公所为本款明示的县级人民政府派出机关类别。"
     scopeNote := "实际设立及职能须另有具体机关档案和授权依据。" }, districtOfficeType⟩
@[legal_model, legal_organization] def districtOfficeNames : IdentityNames districtOfficeClass :=
  ⟨["区公所"], by decide, by decide, by decide, false, []⟩

@[legal_model] def countyDispatch : LegalModel DispatchRule :=
  ⟨districtOfficeClass.reading,
    ⟨[(.county,false),(.autonomousCounty,false)],districtOfficeType,.organizationType localGovernmentType,
     [.province,.autonomousRegion,.municipality],false,true⟩⟩
@[legal_model] def countyPermission : LegalModel (DispatchFacts → FactStatus) :=
  ⟨countyDispatch.reading, dispatchAllowed countyDispatch.expected⟩
@[legal_model] def countyFounders : LegalModel (List (CnLaw.Semantics.Constitution.LocalOrgans.Unit × Bool)) :=
  ⟨countyDispatch.reading,countyDispatch.expected.areas⟩
@[legal_model] def countyFoundersMapping : LegalModel.EnumerationMapping countyFounders :=
  ⟨[("县",[(.county,false)]),("自治县",[(.autonomousCounty,false)])],
    by decide, by decide, by decide, by decide⟩
@[norm_projection] def countyDispatchProjection : LegalModel.EnumerationProjection countyFounders :=
  { relation := .permission, paragraphRelations := [.permission]
    focus := .subject "可以设立若干区公所，作为它的派出机关"
    prerequisites := ["在必要的时候，经省、自治区、直辖市的人民政府批准"]
    decode := decodeFounderAreas countyFoundersMapping
    variants := [(fun t => t.replace "县、自治县" "县、县",some false)]
    wrongStatements := ["可以设立若干派出机关"], auditModelOmissions := true }

@[legal_model] def countyTarget : LegalModel (List OrgType) :=
  ⟨countyDispatch.reading,[countyDispatch.expected.target]⟩
@[legal_model] def countyTargetMapping : LegalModel.EnumerationMapping countyTarget :=
  ⟨[("区公所",[districtOfficeType])], by decide, by decide, by decide, by decide⟩
@[norm_projection] def countyTargetProjection : LegalModel.EnumerationProjection countyTarget :=
  { relation := .permission, paragraphRelations := [.permission], actor := "县、自治县的人民政府"
    prerequisites := ["在必要的时候，经省、自治区、直辖市的人民政府批准"], decode := decodeDispatchTarget countyTargetMapping "，作为它的派出机关"
    variants := [(fun t => t.replace "区公所" "街道办事处",none)], auditModelOmissions := true }

/-! ## 第三款：街道办事处 -/

@[legal_model] def streetOfficeType : OrgType := ⟨"prc.local_government.street_office"⟩
@[legal_model] def streetOfficeClass : LegalModel OrgType :=
  ⟨{ source := localOrganizationFamily.source .amended2022 85 "3" "市辖区、不设区的市的人民政府，经上一级人民政府批准，可以设立若干街道办事处，作为它的派出机关。"
     methods := [.literal]
     conclusion := "街道办事处为本款列明的人民政府派出机关类别。"
     scopeNote := "不把普通市、街道名称或实际基层群众组织等同具体派出机关。" }, streetOfficeType⟩
@[legal_model, legal_organization] def streetOfficeNames : IdentityNames streetOfficeClass :=
  ⟨["街道办事处"], by decide, by decide, by decide, false, []⟩

@[legal_model] def streetDispatch : LegalModel DispatchRule :=
  ⟨streetOfficeClass.reading,
   ⟨[(.municipalDistrict,false),(.city,true)],streetOfficeType,.organizationType localGovernmentType,[],true,false⟩⟩
@[legal_model] def streetPermission : LegalModel (DispatchFacts → FactStatus) :=
  ⟨streetDispatch.reading, dispatchAllowed streetDispatch.expected⟩
@[legal_model] def streetFounders : LegalModel (List (CnLaw.Semantics.Constitution.LocalOrgans.Unit × Bool)) :=
  ⟨streetDispatch.reading,streetDispatch.expected.areas⟩
@[legal_model] def streetFoundersMapping : LegalModel.EnumerationMapping streetFounders :=
  ⟨[("市辖区",[(.municipalDistrict,false)]),("不设区的市",[(.city,true)])],
    by decide, by decide, by decide, by decide⟩
@[norm_projection] def streetDispatchProjection : LegalModel.EnumerationProjection streetFounders :=
  { relation := .permission, paragraphRelations := [.permission]
    focus := .subject "可以设立若干街道办事处，作为它的派出机关"
    prerequisites := ["经上一级人民政府批准"]
    decode := decodeFounderAreas streetFoundersMapping
    variants := [(fun t => t.replace "不设区的市" "市",none),
                 (fun t => t.replace "市辖区、不设区的市" "市辖区",some false)]
    wrongStatements := ["可以设立若干区公所，作为它的派出机关"], auditModelOmissions := true }

@[legal_model] def streetTarget : LegalModel (List OrgType) :=
  ⟨streetDispatch.reading,[streetDispatch.expected.target]⟩
@[legal_model] def streetTargetMapping : LegalModel.EnumerationMapping streetTarget :=
  ⟨[("街道办事处",[streetOfficeType])], by decide, by decide, by decide, by decide⟩
@[norm_projection] def streetTargetProjection : LegalModel.EnumerationProjection streetTarget :=
  { relation := .permission, paragraphRelations := [.permission], actor := "市辖区、不设区的市的人民政府"
    prerequisites := ["经上一级人民政府批准"], decode := decodeDispatchTarget streetTargetMapping "，作为它的派出机关"
    variants := [(fun t => t.replace "街道办事处" "区公所",none)], auditModelOmissions := true }

/-- “作为它的派出机关”明确区公所、街道办事处属于相应派出机关类别。
本条没有将历史行政公署或任何其他未知机关自动归入这两种具体类型。 -/
@[legal_model] def dispatchedMembership (kind parent : OrgType) : FactStatus :=
  if parent == dispatchedOrganType &&
      (kind == districtOfficeType || kind == streetOfficeType) then .established else .undetermined

@[legal_model] def dispatchedMembershipBinding : LegalModel (OrgType → OrgType → FactStatus) :=
  ⟨{ source := countyDispatch.reading.source
     methods := [.literal,.systematic]
     conclusion := "区公所、街道办事处是各条明列的派出机关类别。"
     scopeNote := "不从归类推断具体上级机关、其他职权或历史机构存续。"
     supporting := [⟨streetDispatch.reading.source,.relatedProvision,"第85条第三款明确街道办事处的派出属性。 "⟩] },
   dispatchedMembership⟩

-- 以下事实为合成的批准情形，不声称任何实际地方机关批准过具体设立。
example :
    let facts : DispatchFacts := ⟨localGovernmentType,dispatchedOrganType,.province,.undetermined,
      .established,.established,some stateCouncilOrgId,none,none,.established,.undetermined,.established⟩
    provincialPermission.expected facts = .established ∧
    provincialPermission.expected {facts with approvalIdentity := none} = .undetermined ∧
    provincialPermission.expected {facts with necessity := .negated} = .negated ∧
    provincialPermission.expected {facts with targetKind := districtOfficeType} = .undetermined := by decide

-- 同类别不足以证明具体地域及上一级批准机关；第三款没有必要性附加条件。
example (id : OrgId) :
    let facts : DispatchFacts := ⟨localGovernmentType,streetOfficeType,.city,.established,
      .established,.undetermined,some id,some localGovernmentType,none,.established,.established,.established⟩
    streetPermission.expected facts = .established ∧
    streetPermission.expected {facts with upperRelationship := .undetermined} = .undetermined ∧
    streetPermission.expected {facts with cityWithoutDistricts := .undetermined} = .undetermined := by
  exact ⟨rfl,rfl,rfl⟩

example (id : OrgId) :
    let facts : DispatchFacts := ⟨localGovernmentType,districtOfficeType,.county,.undetermined,
      .established,.established,some id,some localGovernmentType,some .province,.established,.undetermined,.established⟩
    countyPermission.expected facts = .established ∧
    countyPermission.expected {facts with approvalArea := none} = .undetermined ∧
    countyPermission.expected {facts with approvalArea := some .county} = .negated := by
  exact ⟨rfl,rfl,rfl⟩

/-! ## 历史条文沉默与现行配套法：解释候选

1978、1979/1980版宪法明示行政公署的设立主体，后来的宪法不再逐字规定该名称。
这里不以沉默证明行政公署存续或撤销。2022年组织法第85条第一款所明示的是
省、自治区政府经国务院批准设立一般派出机关的权限；足以排除“宪法没有旧名就禁止一切派出机关”的过宽假设，
但不自行解决具体行政公署的身份、沿革、设立和职能问题。
-/

@[legal_model] def dispatchedOrganInterpretations (applicable : FactStatus) :
    List (CnLaw.Interpretation.Candidate DispatchFacts) :=
  let supported := applicable == .established
  let applies := fun facts => supported = true ∧
    dispatchAllowed provincialDispatch.expected facts ≠ .undetermined
  [ { id := "constitutional-silence-blanket-ban"
      provisionId := "cn_02_001:2022-03-11:85.1"
      methods := [.historical]
      basis := { kind := .counterfactualOrDraft
                 sourceTitle := "待核证的全面禁止假设"
                 scopeNote := "非实存有权解释；不将旧机构的结局从正文沉默推定。" }
      status := if supported then .supersededByAuthority else .unverified
      applies := applies
      holds := fun _ => False },
    { id := "specific-statutory-permission"
      provisionId := "cn_02_001:2022-03-11:85.1"
      methods := [.literal,.systematic,.historical]
      basis := { kind := .statutoryText
                 sourceTitle := (localOrganizationFamily.namedReferences.head?.map (·.title)).getD ""
                 scopeNote := "限实际2022年法适用和本款一般派出机关权限；不推定行政公署承继。" }
      status := if supported then .admissibleOpen else .unverified
      applies := applies
      holds := fun facts => dispatchAllowed provincialDispatch.expected facts = .established } ]

@[legal_model] def dispatchedOrganInterpretationBinding :
    LegalModel (FactStatus → List (CnLaw.Interpretation.Candidate DispatchFacts)) :=
  ⟨{ source := provincialDispatch.reading.source
     methods := [.literal,.systematic,.historical]
     conclusion := "2022年组织法明示一般派出机关的附条件设立权，排除仅由宪法旧称消失推出的全面禁止假设。"
     scopeNote := "不认定具体行政公署存续、撤销、改名或职权继受；历史文本与普通法权限为独立层次。"
     supporting := [⟨administrativeOfficeFounders.case0.reading.source,.historicalText,"1978年宪法中的行政公署设立依据。 "⟩,
       ⟨administrativeOfficeFounders.case1.reading.source,.historicalText,"1979年修正后的设立主体；不自动继受。 "⟩]
     externalFacts := ["2022年修正文本是否适用", "具体机关身份、必要性、批准及地域证据"] },
   dispatchedOrganInterpretations⟩

open CnLaw.Interpretation in
example : (dispatchedOrganInterpretations .undetermined).all (fun c => !c.isCurrent) = true := by decide

open CnLaw.Interpretation in
example (day : Nat) :
    let facts : DispatchFacts := ⟨localGovernmentType,dispatchedOrganType,.province,.undetermined,
      .established,.established,some stateCouncilOrgId,none,none,.established,.undetermined,.established⟩
    ConclusionAt (dispatchedOrganInterpretations .established) day facts True := by
  simp [ConclusionAt,dispatchedOrganInterpretations,Candidate.eligibleAt,Candidate.isCurrent,
    CandidateStatus.inCurrentRuleSet,AuthorityBasis.activeOn]
  decide

-- 即使现行法已适用，也不把旧行政公署自动当作本款的一般派出机关。
example : provincialPermission.expected
    ⟨localGovernmentType,administrativeOfficeType,.province,.undetermined,
      .established,.established,some stateCouncilOrgId,none,none,.established,.undetermined,.established⟩
    = .undetermined := by decide

end CnLaw.Semantics.LocalOrganization
