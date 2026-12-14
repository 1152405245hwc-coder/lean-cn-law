import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization

/-!
# 居民委员会组织法、村民委员会组织法的下属委员会（2025年修订、修正）

两部法律均于2025年10月28日公布，2026年1月1日起施行，分别核定版别。
政府法院转载全文：
https://www.sdcourt.gov.cn/hzycfy/381728/381729/44518161/index.html
https://www.sdcourt.gov.cn/hzycfy/381728/381729/44531262/index.html
第9条逐字核对仓库固定镜像。宪法第111条的三个明列类型在两部法律中
继续使用；新增加的环境和物业管理、人居环境、老年人和妇女儿童工作等委员会
不能从宪法中的“等”单独推定。按需要设置和人口少的例外是各具体组织法的条件，
也不能反向认定2018年宪法施行当日已有2025年法的全部具体规定。
-/
namespace CnLaw.Semantics.GrassrootsAutonomy
open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.LocalOrgans

inductive ResidentsEdition where | revised2025 deriving DecidableEq, Repr
inductive VillagersEdition where | amended2025 deriving DecidableEq, Repr

@[legal_edition_family] def residentsFamily : CnLaw.Edition.Family ResidentsEdition :=
  { instrument := "cn_02_016"
    registered := [(.revised2025, ⟨⟨"cn_02_016","2025-10-28"⟩,"中华人民共和国城市居民委员会组织法"⟩)]
    nonempty := by decide, sameInstrument := by decide, uniqueKeys := by decide, uniqueValues := by decide }

@[legal_edition_family] def villagersFamily : CnLaw.Edition.Family VillagersEdition :=
  { instrument := "cn_02_033"
    registered := [(.amended2025, ⟨⟨"cn_02_033","2025-10-28"⟩,"中华人民共和国村民委员会组织法"⟩)]
    nonempty := by decide, sameInstrument := by decide, uniqueKeys := by decide, uniqueValues := by decide }

/-! ## 第9条：补充明列的组织类别 -/

@[legal_model] def environmentPropertyType : OrgType := ⟨"prc.grassroots.environment_property"⟩
@[legal_model] def environmentPropertyClass : LegalModel OrgType :=
  ⟨{ source := residentsFamily.source .revised2025 9 "1" "居民委员会根据需要设人民调解、治安保卫、公共卫生、环境和物业管理、老年人和妇女儿童工作等委员会。"
     methods := [.literal]
     conclusion := "居民委员会可以根据需要设环境和物业管理委员会。"
     scopeNote := "只登记明列组织类别，不推断具体物业权责或实际成立。" }, environmentPropertyType⟩
@[legal_model, legal_organization] def environmentPropertyNames : IdentityNames environmentPropertyClass :=
  ⟨["环境和物业管理委员会"], by decide, by decide, by decide, false,
    [("环境和物业管理委员会",["环境和物业管理","委员会"])]⟩

@[legal_model] def elderlyWomenChildrenType : OrgType := ⟨"prc.grassroots.elderly_women_children"⟩
@[legal_model] def elderlyWomenChildrenClass : LegalModel OrgType :=
  ⟨{ source := residentsFamily.source .revised2025 9 "1" "居民委员会根据需要设人民调解、治安保卫、公共卫生、环境和物业管理、老年人和妇女儿童工作等委员会。"
     methods := [.literal]
     conclusion := "老年人和妇女儿童工作委员会是本条明列的组织类别。"
     scopeNote := "类别登记不证明某地域机构已经设立或取得全部专项权限。" }, elderlyWomenChildrenType⟩
@[legal_model, legal_organization] def elderlyWomenChildrenNames : IdentityNames elderlyWomenChildrenClass :=
  ⟨["老年人和妇女儿童工作委员会"], by decide, by decide, by decide, false,
    [("老年人和妇女儿童工作委员会",["老年人和妇女儿童工作","委员会"])]⟩

@[legal_model] def ruralEnvironmentType : OrgType := ⟨"prc.grassroots.rural_environment"⟩
@[legal_model] def ruralEnvironmentClass : LegalModel OrgType :=
  ⟨{ source := villagersFamily.source .amended2025 9 "1" "村民委员会根据需要设人民调解、治安保卫、公共卫生、人居环境、老年人和妇女儿童工作等委员会。村民委员会成员可以兼任下属委员会的成员。人口少的村的村民委员会可以不设下属委员会，由村民委员会成员分工负责有关工作。"
     methods := [.literal]
     conclusion := "村民委员会可以根据需要设人居环境委员会。"
     scopeNote := "与城市环境和物业管理委员会分别登记，不依名称相似推定同类权限。" }, ruralEnvironmentType⟩
@[legal_model, legal_organization] def ruralEnvironmentNames : IdentityNames ruralEnvironmentClass :=
  ⟨["人居环境委员会"], by decide, by decide, by decide, false,
    [("人居环境委员会",["人居环境","委员会"])]⟩

/-! ## 居民委员会组织法第9条第一款：完整设立清单 -/

@[legal_model] def residentsList : LegalModel (List GrassrootsDuty) :=
  ⟨environmentPropertyClass.reading,
   [.establish mediationCommitteeType,.establish securityCommitteeType,.establish healthCommitteeType,
    .establish environmentPropertyType,.establish elderlyWomenChildrenType,.otherCommittees]⟩

@[legal_model] def residentsMapping : LegalModel.EnumerationMapping residentsList :=
  ⟨[("人民调解",[.establish mediationCommitteeType]),("治安保卫",[.establish securityCommitteeType]),
    ("公共卫生",[.establish healthCommitteeType]),("环境和物业管理",[.establish environmentPropertyType]),
    ("老年人和妇女儿童工作",[.establish elderlyWomenChildrenType]),("等委员会",[.otherCommittees])],
    by decide, by decide, by decide, by decide⟩

@[norm_projection] def residentsProjection : LegalModel.EnumerationProjection residentsList :=
  { relation := .permission, paragraphRelations := [.permission], actor := "居民委员会"
    prerequisites := ["根据需要"]
    decode := (LegalModel.EnumerationSyntax.mk "根据需要设" "委员会" "、" "等" GrassrootsDuty.otherCommittees).decode residentsMapping.decode
    variants := [(fun t => t.replace "等委员会" "委员会",some false),
                 (fun t => t.replace "、环境和物业管理" "",some false),
                 (fun t => t.replace "环境和物业管理" "人居环境",none)]
    wrongActors := ["村民委员会"], auditModelOmissions := true }

/-! ## 村民委员会组织法第9条：区分设立、成员兼任与少人口例外 -/

@[legal_model, legal_non_action] inductive VillageProvision where
  | committee (kind : OrgType) | otherCommittees | concurrentMembers | omitAndAllocate
  deriving DecidableEq, Repr

@[legal_model] def villagersList : LegalModel (List VillageProvision) :=
  ⟨ruralEnvironmentClass.reading,
   [.committee mediationCommitteeType,.committee securityCommitteeType,.committee healthCommitteeType,
    .committee ruralEnvironmentType,.committee elderlyWomenChildrenType,.otherCommittees,.concurrentMembers,.omitAndAllocate]⟩

@[legal_model] def villagersMapping : LegalModel.EnumerationMapping villagersList :=
  ⟨[("人民调解",[.committee mediationCommitteeType]),("治安保卫",[.committee securityCommitteeType]),
    ("公共卫生",[.committee healthCommitteeType]),("人居环境",[.committee ruralEnvironmentType]),
    ("老年人和妇女儿童工作",[.committee elderlyWomenChildrenType]),("等委员会",[.otherCommittees]),
    ("村民委员会成员可以兼任下属委员会的成员",[.concurrentMembers]),
    ("人口少的村的村民委员会可以不设下属委员会，由村民委员会成员分工负责有关工作",[.omitAndAllocate])],
    by decide, by decide, by decide, by decide⟩

/-- 提取将三个句子整合为一个 what 字段，并缩略两处已审定的主体指称。
完整条件“根据需要”保留在 what，未结构化进 cond；该条件的结构覆盖仍是部分。
例外则须独立核对 exc，不从前句设立范围推断适用。 -/
@[legal_auxiliary "映射已审定的提取表达，未知分句不可忽略"]
def decodeVillageProvision (text : String) : Option (List VillageProvision) :=
  let form : LegalModel.EnumerationSyntax VillageProvision :=
    ⟨"根据需要设","委员会","、","等",.otherCommittees⟩
  LegalModel.decodeCoveredClauses "；" (fun clause =>
    if clause.startsWith form.leading then form.decode villagersMapping.decode clause
    else if clause == "成员可以兼任下属委员会的成员" then
      villagersMapping.decode "村民委员会成员可以兼任下属委员会的成员"
    else if clause == "人口少的村可以不设下属委员会，由成员分工负责有关工作" then
      villagersMapping.decode "人口少的村的村民委员会可以不设下属委员会，由村民委员会成员分工负责有关工作"
    else none) text

@[norm_projection] def villagersProjection : LegalModel.EnumerationProjection villagersList :=
  { relation := .permission, paragraphRelations := [.permission], actor := "村民委员会"
    prerequisites := []
    exceptions := ["人口少的村的村民委员会可以不设下属委员会，由村民委员会成员分工负责有关工作"]
    decode := decodeVillageProvision
    variants := [(fun t => t.replace "等委员会" "委员会",some false),
                 (fun t => t.replace "；成员可以兼任下属委员会的成员" "",some false)]
    wrongActors := ["居民委员会"], auditModelOmissions := true }

/-- 人口少及成员分工分别为外部事实；本条是可以不设下属委员会的特殊规定，
不是小村不得设委员会，也不是在缺乏分工时自动豁免职责。 -/
@[legal_model] def villageOmitPermission (small assignedWork : FactStatus) : FactStatus :=
  small.and assignedWork

@[legal_model] def villageOmitBinding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨villagersList.reading, villageOmitPermission⟩

example : villageOmitPermission .established .undetermined = .undetermined := by decide

/-! ## 第111条开放范围的跨法解释候选

不是在这里虚构真实有权解释冲突。封闭三项的读法保留为待核证假设；
2025年两部组织法实际新增明列类别，给出具体反证/补充依据。
在适用的2025版及实际需要已核定的范围内，不能继续采用“仅三种”的理解。
这不证明1982—2025年之间的其他配套法、任一未列委员会或具体机构自动获授权。
-/

/-- 两种委员会各自的补充法明列范围，从已经绑定的真实列表取得，
不因两个组织名称近似而相互扩张。 -/
@[legal_model] def companionCommitteeListed (parent child : OrgType) : Bool :=
  if parent == residentCommitteeType then residentsList.expected.contains (.establish child)
  else if parent == villageCommitteeType then villagersList.expected.contains (.committee child)
  else false

/-- 明示外部适用证据纳入候选状态和作用域。未知证据不选择任何解释。
封闭假设不是实存学理意见或正式解释；补充法只在其具体范围内排除此假设。 -/
@[legal_model] def committeeInterpretationCandidates (parent : OrgType) (versionApplicable : FactStatus) :
    List (CnLaw.Interpretation.Candidate (OrgType × FactStatus)) :=
  let supported := (parent == residentCommitteeType || parent == villageCommitteeType) &&
    versionApplicable == .established
  let sourceTitle := if parent == residentCommitteeType then (residentsFamily.namedReferences.head?.map (·.title)).getD ""
    else if parent == villageCommitteeType then (villagersFamily.namedReferences.head?.map (·.title)).getD ""
    else "未核定适用法源"
  [ { id := "art111-closed-list-hypothesis"
      provisionId := "cn_01_001:2018-03-11:111.2"
      methods := [.literal]
      basis := { kind := .counterfactualOrDraft
                 sourceTitle := "待核证的封闭列举假设"
                 scopeNote := "非真实有权解释，未证实其他年代或个案适用。"}
      status := if supported then .supersededByAuthority else .unverified
      applies := fun (child,needed) => supported = true ∧ needed = .established ∧
        companionCommitteeListed parent child = true
      holds := fun (child,_) => grassrootsDutiesBinding.expected.contains (.establish child) = true },
    { id := "art111-source-backed-open-list"
      provisionId := "cn_01_001:2018-03-11:111.2"
      methods := [.literal,.systematic]
      basis := { kind := .statutoryText
                 sourceTitle := sourceTitle
                 scopeNote := "只在已核定适用的2025年版组织法明列类别内解释；非明列类别不否定，非正式宪法解释。"}
      status := if supported then .admissibleOpen else .unverified
      applies := fun (child,needed) => supported = true ∧ needed = .established ∧
        companionCommitteeListed parent child = true
      holds := fun (child,_) => companionCommitteeListed parent child = true } ]

@[legal_model] def committeeInterpretationBinding :
    LegalModel (OrgType → FactStatus → List (CnLaw.Interpretation.Candidate (OrgType × FactStatus))) :=
  ⟨{ source := grassrootsDutiesBinding.reading.source
     methods := [.literal,.systematic,.historical]
     conclusion := "2025年组织法补充明列类别证实本款不能解释为永久封闭三项；具体额外对象须分别具备依据。"
     scopeNote := "候选状态只评价所给版别及相应组织的解释范围；不虚构权威解释或个案机构事实上已设立。"
     supporting := [⟨residentsList.reading.source,.companionNorm,"居民委员会组织法第9条第一款新增明列类别。 "⟩,
       ⟨villagersList.reading.source,.companionNorm,"村民委员会组织法第9条新增明列类别及例外。 "⟩]
     externalFacts := ["对应2025年版在所问时间和组织上是否适用", "设立某一委员会是否确有需要"] },
   committeeInterpretationCandidates⟩

open CnLaw.Interpretation in
example : (committeeInterpretationCandidates residentCommitteeType .undetermined).all
    (fun c => !c.isCurrent) = true := by decide

open CnLaw.Interpretation in
example : (committeeInterpretationCandidates residentCommitteeType .established).map (·.status) =
    [.supersededByAuthority,.admissibleOpen] := by decide

/-- 同一实际额外类别在封闭假设中不明列，而适用配套法明确支持；
这不是两个同时有权的法律解释冲突，应排除封闭假设而保留其审阅记录。 -/
example : grassrootsDutiesBinding.expected.contains (.establish environmentPropertyType) = false ∧
    companionCommitteeListed residentCommitteeType environmentPropertyType = true ∧
    companionCommitteeListed residentCommitteeType ruralEnvironmentType = false := by decide

example :
    let cases := committeeInterpretationCandidates residentCommitteeType .established
    ∀ c ∈ cases, ¬ c.applies (environmentPropertyType,.undetermined) := by
  simp [committeeInterpretationCandidates]


open CnLaw.Interpretation in
example (day : Nat) :
    ¬ ConclusionAt (committeeInterpretationCandidates residentCommitteeType .undetermined)
      day (environmentPropertyType,.established) True := by
  simp [ConclusionAt,committeeInterpretationCandidates,Candidate.eligibleAt,Candidate.isCurrent,
        CandidateStatus.inCurrentRuleSet]

open CnLaw.Interpretation in
example (day : Nat) :
    ConclusionAt (committeeInterpretationCandidates residentCommitteeType .established)
      day (environmentPropertyType,.established) True := by
  simp [ConclusionAt,committeeInterpretationCandidates,Candidate.eligibleAt,Candidate.isCurrent,
        CandidateStatus.inCurrentRuleSet,AuthorityBasis.activeOn,companionCommitteeListed,
        residentsList,residentCommitteeType,environmentPropertyType,mediationCommitteeType,
        securityCommitteeType,healthCommitteeType,elderlyWomenChildrenType]

-- 非明列类型不进入本次解释的肯定或否定范围。
example :
    let cases := committeeInterpretationCandidates residentCommitteeType .established
    ∀ c ∈ cases, ¬ c.applies (ruralEnvironmentType,.established) := by
  simp [committeeInterpretationCandidates,companionCommitteeListed,residentsList,
        residentCommitteeType, ruralEnvironmentType, mediationCommitteeType,securityCommitteeType,
        healthCommitteeType,environmentPropertyType,elderlyWomenChildrenType]

end CnLaw.Semantics.GrassrootsAutonomy
