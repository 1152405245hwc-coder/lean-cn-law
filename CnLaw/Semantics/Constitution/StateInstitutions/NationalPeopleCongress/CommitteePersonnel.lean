import CnLaw.Semantics.Constitution.Editions
import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Personnel
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeLists

/-!
# 形式化范围：宪法第67条第9至13项（2018年），2004年对应第9、10、11、12项。人事路线与外部提名、提请及待批准事实。

## 人事路线和证据口径
第67条第9、10项为闭会期间决定人选，分别依据国务院总理、中央军委主席提名。
第11—13项为监察、法院、检察机关相关任免或批准任免；法定提请者、待批准事项和具体职务必须匹配。
“决定人选”不同于“任免”，省级检察长为批准任免的独立路线；不把第9、10项的闭会限制扩张到后续各项。
2004版没有国家监察委员会路线，法院及检察条文项号较2018少一。以相同计算和各版不同路线表达沿革，不复制整套模型。
回归验证缺提名保持待定、旧版监察职位无路线和省级检察长项号变化；未证明个案资格和所有其他任免手续。
-/
namespace CnLaw.Semantics.Constitution.CommitteePersonnel

open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 第9至13项共用人事路线
2004/2018共用表示与程序模型；项号、适用人员、依据及闭会条件各版分别核对。 -/

/-- 第67条第9—13项所涉人员类别，包括国务院有关职务、军委其他成员、监察、司法和检察职务。将省级检察长单列以表达批准任免。 -/
@[legal_model, legal_non_action] inductive Office where
  | cabinet (office : Personnel.Office) | militaryOtherMember
  | supervisionDeputy | supervisionMember | courtDeputy | judge | judicialCommittee | militaryCourtHead
  | procuratorDeputy | procurator | procuratorialCommittee | militaryProcuratorHead | provincialProcuratorHead
  deriving DecidableEq, Repr

/-- 区分提名、提请与待批准人事事项；具体凭据须与本次职务匹配。 -/
@[legal_model, legal_non_action] inductive Basis where
  | nomination (byWhom : Personnel.Nominator)
  | submission (byWhom : Personnel.Office)
  | provincialAppointmentOrRemoval
  deriving DecidableEq, Repr

/-- 决定人选、任免及批准任免是不同动作，不以同一人事事项混同三者。 -/
@[legal_model, legal_action] inductive Action where | decideCandidate | appointOrRemove | approveAppointmentOrRemoval
  deriving DecidableEq, Repr

/-- 记录版别对应项号、行为、依据及是否附闭会条件；不是个案事实。 -/
@[legal_model] structure Route where
  item : Nat
  action : Action
  basis : Basis
  recessRequired : Bool
  deriving DecidableEq, Repr

/-- 按各版明列职务确定人事依据和闭会要求，2004年不会产生国家监察委员会路线。 -/
@[legal_model] private def routeFor (modern : Bool) : Office → Option Route
  | .cabinet o =>
    if [Personnel.Office.minister,.commissionDirector,.auditorGeneral,.secretaryGeneral].contains o
    then some ⟨9,.decideCandidate,.nomination .premier,true⟩ else none
  | .militaryOtherMember => some ⟨10,.decideCandidate,.nomination .militaryChair,true⟩
  | .supervisionDeputy | .supervisionMember =>
    if modern then some ⟨11,.appointOrRemove,.submission .supervisionDirector,false⟩ else none
  | .courtDeputy | .judge | .judicialCommittee | .militaryCourtHead =>
    some ⟨if modern then 12 else 11,.appointOrRemove,.submission .courtPresident,false⟩
  | .procuratorDeputy | .procurator | .procuratorialCommittee | .militaryProcuratorHead =>
    some ⟨if modern then 13 else 12,.appointOrRemove,.submission .procuratorGeneral,false⟩
  | .provincialProcuratorHead =>
    some ⟨if modern then 13 else 12,.approveAppointmentOrRemoval,.provincialAppointmentOrRemoval,false⟩

/-! ## 第9项：闭会期间决定国务院有关人选 -/


/-! ## 第10至13项：其他具体人事路线及历史版 -/


/-- 同一组人事规则在两版中的完整法源；第9、10项保留，法院和检察院项号后移，监察路线新增。
程序模型按实际版别绑定调用，不从另一机关权限推导本条权限。 -/
@[legal_versioned_model] def appointmentRoutesModel :=
  CnLaw.LegalModel.Versioned.ofCases constitutionFamily routeFor [
    ({ source := (constitutionFamily.source .amended2004 (.ordinary 67) "1.10" "（十）在全国人民代表大会闭会期间，根据中央军事委员会主席的提名，决定中央军事委员会其他组成人员的人选；"), methods := [.literal,.historical]
       conclusion := "2004年第9、10项的提名路线及原第11、12项法院、检察院人事，未明列监察委员会路线。"
       scopeNote := "仅2004版明列范围；无历史结构化Norm时核对正文。"
       supporting := [⟨(constitutionFamily.source .amended2004 (.ordinary 67) "1.9" "（九）在全国人民代表大会闭会期间，根据国务院总理的提名，决定部长、委员会主任、审计长、秘书长的人选；"),.relatedProvision,"国务院有关人选。"⟩,
         ⟨(constitutionFamily.source .amended2004 (.ordinary 67) "1.11" "（十一）根据最高人民法院院长的提请，任免最高人民法院副院长、审判员、审判委员会委员和军事法院院长；"),.relatedProvision,"法院人事。"⟩,
         ⟨(constitutionFamily.source .amended2004 (.ordinary 67) "1.12" "（十二）根据最高人民检察院检察长的提请，任免最高人民检察院副检察长、检察员、检察委员会委员和军事检察院检察长，并且批准省、自治区、直辖市的人民检察院检察长的任免；"),.relatedProvision,"检察机关人事。"⟩] }, false),
    ({ source := (constitutionFamily.source .amended2018 (.ordinary 67) "1.10" "（十）在全国人民代表大会闭会期间，根据中央军事委员会主席的提名，决定中央军事委员会其他组成人员的人选；"), methods := [.literal,.historical]
       conclusion := "2018年第9、10项闭会提名，第11、12、13项依提请任免；第13项另有省级检察长任免批准权。"
       scopeNote := "批准与直接任免不能混同。"
       supporting := [⟨(constitutionFamily.source .amended2018 (.ordinary 67) "1.9" "（九）在全国人民代表大会闭会期间，根据国务院总理的提名，决定部长、委员会主任、审计长、秘书长的人选；"),.relatedProvision,"国务院有关人选。"⟩,
         ⟨(constitutionFamily.source .amended2018 (.ordinary 67) "1.11" "（十一）根据国家监察委员会主任的提请，任免国家监察委员会副主任、委员；"),.relatedProvision,"监察委员会人事。"⟩,
         ⟨(constitutionFamily.source .amended2018 (.ordinary 67) "1.12" "（十二）根据最高人民法院院长的提请，任免最高人民法院副院长、审判员、审判委员会委员和军事法院院长；"),.relatedProvision,"法院人事。"⟩,
         ⟨(constitutionFamily.source .amended2018 (.ordinary 67) "1.13" "（十三）根据最高人民检察院检察长的提请，任免最高人民检察院副检察长、检察员、检察委员会委员和军事检察院检察长，并且批准省、自治区、直辖市的人民检察院检察长的任免；"),.relatedProvision,"检察机关及批准省级检察长。"⟩]
       externalFacts := ["提名、提请、待批准事项及需要闭会的具体路线。"] }, true)
  ] (namedProjections := [(.amended2004,"historicAppointmentsBinding"),(.amended2018,"remainingAppointmentRoutesModelBinding")])

@[edition_selection]
abbrev Edition := CnLaw.Edition.Selection appointmentRoutesModel.supported

/-- 以本组实际登记的版别选择相应路线。 -/
@[legal_model] def route (edition : Edition) : Office → Option Route :=
  appointmentRoutesModel.expectedAt edition

/-- 依据须对应本次人事事项和职务。省级检察长的批准任免须有待批准的任免事项；其他报请程序与个人资格另查法源。
route 给出版本化的法定行为、是否闭会及依据类型。若无路线返回 none；有路线但依据缺证则得到待定，不把无路线与事实未知混为一谈。 -/
@[legal_model] def supported (edition : Edition) (actor : OrgId) (office : Office)
    (requested : Action) (recess : FactStatus) (evidence : Basis → FactStatus) : Option FactStatus := do
  let r ← route edition office
  return FactStatus.all [.ofBool (actor == npcscOrgId && requested == r.action),
    if r.recessRequired then recess else .established, evidence r.basis]

/-- 同一路线的程序判断在两版分别绑定，事实缺证不因版别选择而消失。 -/
@[legal_model] def appointmentProcedure2018 :=
  LegalModel.mk remainingAppointmentRoutesModelBinding.reading (supported (CnLaw.Edition.select .amended2018))

@[legal_model] def appointmentProcedure2004 :=
  LegalModel.mk historicAppointmentsBinding.reading (supported (CnLaw.Edition.select .amended2004))

@[legal_model] def cabinetRouteBinding : LegalModel (Office → Option Route) :=
  ⟨{ source := (constitutionFamily.source .amended2018 (.ordinary 67) "1.9" "（九）在全国人民代表大会闭会期间，根据国务院总理的提名，决定部长、委员会主任、审计长、秘书长的人选；"), methods := [.literal]
     conclusion := "闭会期间按国务院总理提名决定部长、委员会主任、审计长、秘书长人选。"
     scopeNote := "仅2018第9项列举的人选；共用route不把其他职务纳入本项。"
     externalFacts := ["闭会及本次人选的总理提名证据。"] },
    (fun office => do
      let found ← route (CnLaw.Edition.select .amended2018) office
      if found.item == 9 then some found else none)⟩

/-- 第9项绑定不冒充第10项军委或第12项法院的人事依据；
四项明列内阁职务仍保留同一提名和闭会路线。 -/
example :
    cabinetRouteBinding.expected .militaryOtherMember = none ∧
    cabinetRouteBinding.expected .judge = none ∧
    (cabinetRouteBinding.expected (.cabinet .minister)).map Route.item = some 9 := by decide

-- 部长人选路线虽存在且闭会已核定，但总理提名缺证，结果待定。
example : supported (CnLaw.Edition.select .amended2018) npcscOrgId (.cabinet .minister) .decideCandidate .established (fun _ => .undetermined) = some .undetermined := by decide

-- 旧版没有新增的监察委员会副主任任免路线。
example : route (CnLaw.Edition.select .amended2004) .supervisionDeputy = none := by decide
-- 2004版省级检察长批准任免位于第12项。
example : (route (CnLaw.Edition.select .amended2004) .provincialProcuratorHead).map Route.item = some 12 := by decide
-- 2018新增监察机关项后同一权限移至第13项，不由相同项号确定同一规则。
example : (route (CnLaw.Edition.select .amended2018) .provincialProcuratorHead).map Route.item = some 13 := by decide

/-! ## 完整人事路线逐版映射
同一职务的决定、提名/提请、闭会限制和项号一起核验，不分别比较边缘集合。 -/

@[legal_auxiliary "有限表示类型的穷尽输入，包含非本项授权职务，不是法律判断"] def candidateOfficeUniverse : List Office :=
  (Personnel.officeUniverse.map Office.cabinet) ++
   [.militaryOtherMember,.supervisionDeputy,.supervisionMember,.courtDeputy,.judge,.judicialCommittee,
   .militaryCourtHead,.procuratorDeputy,.procurator,.procuratorialCommittee,.militaryProcuratorHead,.provincialProcuratorHead]

/-- 证明候选全集覆盖所有有限职务载荷；若 route 扩张人选，过滤结果即会改变。 -/
@[legal_auxiliary "有限输入全集完备性证明，不是法定人事路线"] theorem candidateOfficeUniverse_complete (office : Office) : office ∈ candidateOfficeUniverse := by
  cases office <;> try decide
  case cabinet o => cases o <;> decide

@[legal_model] def routesAtItem (edition : Edition) (i : Nat) : List (Office × Route) :=
  candidateOfficeUniverse.filterMap (fun office => do
    let r ← route edition office
    if r.item == i then some (office,r) else none)

@[legal_model] def item2018_9Routes : CnLaw.LegalModel (List (Office × Route)) :=
  ⟨{ source := cabinetRouteBinding.reading.source, methods := [.literal,.historical]
     conclusion := "2018版第9项职务与相应人事路线。"
     scopeNote := "明确动作、提名或提请依据及闭会条件，不推定个案事实。" }, routesAtItem (CnLaw.Edition.select .amended2018) 9⟩

@[legal_model] def item2018_9RoutesMapping : CnLaw.LegalModel.EnumerationMapping item2018_9Routes :=
  { entries := [("在全国人民代表大会闭会期间，根据国务院总理的提名，决定部长、委员会主任、审计长、秘书长的人选",[(.cabinet .minister,⟨9,.decideCandidate,.nomination .premier,true⟩),(.cabinet .commissionDirector,⟨9,.decideCandidate,.nomination .premier,true⟩),(.cabinet .auditorGeneral,⟨9,.decideCandidate,.nomination .premier,true⟩),(.cabinet .secretaryGeneral,⟨9,.decideCandidate,.nomination .premier,true⟩)])]
    termsPresent := by simp }

@[legal_model] def item2018_10Routes : CnLaw.LegalModel (List (Office × Route)) :=
  ⟨{ source := remainingAppointmentRoutesModelBinding.reading.source, methods := [.literal,.historical]
     conclusion := "2018版第10项职务与相应人事路线。"
     scopeNote := "明确动作、提名或提请依据及闭会条件，不推定个案事实。" }, routesAtItem (CnLaw.Edition.select .amended2018) 10⟩

@[legal_model] def item2018_10RoutesMapping : CnLaw.LegalModel.EnumerationMapping item2018_10Routes :=
  { entries := [("在全国人民代表大会闭会期间，根据中央军事委员会主席的提名，决定中央军事委员会其他组成人员的人选",[(.militaryOtherMember,⟨10,.decideCandidate,.nomination .militaryChair,true⟩)])]
    termsPresent := by simp }

@[legal_model] def item2018_11Routes : CnLaw.LegalModel (List (Office × Route)) :=
  ⟨{ source := (constitutionFamily.source .amended2018 (.ordinary 67) "1.11" "（十一）根据国家监察委员会主任的提请，任免国家监察委员会副主任、委员；"), methods := [.literal,.historical]
     conclusion := "2018版第11项职务与相应人事路线。"
     scopeNote := "明确动作、提名或提请依据及闭会条件，不推定个案事实。" }, routesAtItem (CnLaw.Edition.select .amended2018) 11⟩

@[legal_model] def item2018_11RoutesMapping : CnLaw.LegalModel.EnumerationMapping item2018_11Routes :=
  { entries := [("根据国家监察委员会主任的提请，任免国家监察委员会副主任、委员",[(.supervisionDeputy,⟨11,.appointOrRemove,.submission .supervisionDirector,false⟩),(.supervisionMember,⟨11,.appointOrRemove,.submission .supervisionDirector,false⟩)])]
    termsPresent := by simp }

@[legal_model] def item2018_12Routes : CnLaw.LegalModel (List (Office × Route)) :=
  ⟨{ source := (constitutionFamily.source .amended2018 (.ordinary 67) "1.12" "（十二）根据最高人民法院院长的提请，任免最高人民法院副院长、审判员、审判委员会委员和军事法院院长；"), methods := [.literal,.historical]
     conclusion := "2018版第12项职务与相应人事路线。"
     scopeNote := "明确动作、提名或提请依据及闭会条件，不推定个案事实。" }, routesAtItem (CnLaw.Edition.select .amended2018) 12⟩

@[legal_model] def item2018_12RoutesMapping : CnLaw.LegalModel.EnumerationMapping item2018_12Routes :=
  { entries := [("根据最高人民法院院长的提请，任免最高人民法院副院长、审判员、审判委员会委员和军事法院院长",[(.courtDeputy,⟨12,.appointOrRemove,.submission .courtPresident,false⟩),(.judge,⟨12,.appointOrRemove,.submission .courtPresident,false⟩),(.judicialCommittee,⟨12,.appointOrRemove,.submission .courtPresident,false⟩),(.militaryCourtHead,⟨12,.appointOrRemove,.submission .courtPresident,false⟩)])]
    termsPresent := by simp }

@[legal_model] def item2018_13Routes : CnLaw.LegalModel (List (Office × Route)) :=
  ⟨{ source := (constitutionFamily.source .amended2018 (.ordinary 67) "1.13" "（十三）根据最高人民检察院检察长的提请，任免最高人民检察院副检察长、检察员、检察委员会委员和军事检察院检察长，并且批准省、自治区、直辖市的人民检察院检察长的任免；"), methods := [.literal,.historical]
     conclusion := "2018版第13项职务与相应人事路线。"
     scopeNote := "明确动作、提名或提请依据及闭会条件，不推定个案事实。" }, routesAtItem (CnLaw.Edition.select .amended2018) 13⟩

@[legal_model] def item2018_13RoutesMapping : CnLaw.LegalModel.EnumerationMapping item2018_13Routes :=
  { entries := [("根据最高人民检察院检察长的提请，任免最高人民检察院副检察长、检察员、检察委员会委员和军事检察院检察长，并且批准省、自治区、直辖市的人民检察院检察长的任免",[(.procuratorDeputy,⟨13,.appointOrRemove,.submission .procuratorGeneral,false⟩),(.procurator,⟨13,.appointOrRemove,.submission .procuratorGeneral,false⟩),(.procuratorialCommittee,⟨13,.appointOrRemove,.submission .procuratorGeneral,false⟩),(.militaryProcuratorHead,⟨13,.appointOrRemove,.submission .procuratorGeneral,false⟩),(.provincialProcuratorHead,⟨13,.approveAppointmentOrRemoval,.provincialAppointmentOrRemoval,false⟩)])]
    termsPresent := by simp }

@[legal_model] def item2004_9Routes : CnLaw.LegalModel (List (Office × Route)) :=
  ⟨{ source := (constitutionFamily.source .amended2004 (.ordinary 67) "1.9" "（九）在全国人民代表大会闭会期间，根据国务院总理的提名，决定部长、委员会主任、审计长、秘书长的人选；"), methods := [.literal,.historical]
     conclusion := "2004版第9项职务与相应人事路线。"
     scopeNote := "明确动作、提名或提请依据及闭会条件，不推定个案事实。" }, routesAtItem (CnLaw.Edition.select .amended2004) 9⟩

@[legal_model] def item2004_9RoutesMapping : CnLaw.LegalModel.EnumerationMapping item2004_9Routes :=
  { entries := [("部长",[(.cabinet .minister,⟨9,.decideCandidate,.nomination .premier,true⟩)]),
      ("委员会主任",[(.cabinet .commissionDirector,⟨9,.decideCandidate,.nomination .premier,true⟩)]),
      ("审计长",[(.cabinet .auditorGeneral,⟨9,.decideCandidate,.nomination .premier,true⟩)]),
      ("秘书长",[(.cabinet .secretaryGeneral,⟨9,.decideCandidate,.nomination .premier,true⟩)])] }

@[legal_model] def item2004_10Routes : CnLaw.LegalModel (List (Office × Route)) :=
  ⟨{ source := historicAppointmentsBinding.reading.source, methods := [.literal,.historical]
     conclusion := "2004版第10项职务与相应人事路线。"
     scopeNote := "明确动作、提名或提请依据及闭会条件，不推定个案事实。" }, routesAtItem (CnLaw.Edition.select .amended2004) 10⟩

@[legal_model] def item2004_10RoutesMapping : CnLaw.LegalModel.EnumerationMapping item2004_10Routes :=
  { entries := [("中央军事委员会其他组成人员",[(.militaryOtherMember,⟨10,.decideCandidate,.nomination .militaryChair,true⟩)])] }

@[legal_model] def item2004_11Routes : CnLaw.LegalModel (List (Office × Route)) :=
  ⟨{ source := (constitutionFamily.source .amended2004 (.ordinary 67) "1.11" "（十一）根据最高人民法院院长的提请，任免最高人民法院副院长、审判员、审判委员会委员和军事法院院长；"), methods := [.literal,.historical]
     conclusion := "2004版第11项职务与相应人事路线。"
     scopeNote := "明确动作、提名或提请依据及闭会条件，不推定个案事实。" }, routesAtItem (CnLaw.Edition.select .amended2004) 11⟩

@[legal_model] def item2004_11RoutesMapping : CnLaw.LegalModel.EnumerationMapping item2004_11Routes :=
  { entries := [("最高人民法院副院长",[(.courtDeputy,⟨11,.appointOrRemove,.submission .courtPresident,false⟩)]),
      ("审判员",[(.judge,⟨11,.appointOrRemove,.submission .courtPresident,false⟩)]),
      ("审判委员会委员",[(.judicialCommittee,⟨11,.appointOrRemove,.submission .courtPresident,false⟩)]),
      ("军事法院院长",[(.militaryCourtHead,⟨11,.appointOrRemove,.submission .courtPresident,false⟩)])] }

@[legal_model] def item2004_12Routes : CnLaw.LegalModel (List (Office × Route)) :=
  ⟨{ source := (constitutionFamily.source .amended2004 (.ordinary 67) "1.12" "（十二）根据最高人民检察院检察长的提请，任免最高人民检察院副检察长、检察员、检察委员会委员和军事检察院检察长，并且批准省、自治区、直辖市的人民检察院检察长的任免；"), methods := [.literal,.historical]
     conclusion := "2004版第12项职务与相应人事路线。"
     scopeNote := "明确动作、提名或提请依据及闭会条件，不推定个案事实。" }, routesAtItem (CnLaw.Edition.select .amended2004) 12⟩

@[legal_model] def item2004_12RoutesMapping : CnLaw.LegalModel.EnumerationMapping item2004_12Routes :=
  { entries := [("最高人民检察院副检察长",[(.procuratorDeputy,⟨12,.appointOrRemove,.submission .procuratorGeneral,false⟩)]),
      ("检察员",[(.procurator,⟨12,.appointOrRemove,.submission .procuratorGeneral,false⟩)]),
      ("检察委员会委员",[(.procuratorialCommittee,⟨12,.appointOrRemove,.submission .procuratorGeneral,false⟩)]),
      ("军事检察院检察长",[(.militaryProcuratorHead,⟨12,.appointOrRemove,.submission .procuratorGeneral,false⟩)]),
      ("省、自治区、直辖市的人民检察院检察长",[(.provincialProcuratorHead,⟨12,.approveAppointmentOrRemoval,.provincialAppointmentOrRemoval,false⟩)])] }

/-! ## 共享动作概念的本条解释适配
只提供该法律语境下的动作词义成分，不改变主体、对象、程序及外部事实条件。 -/

@[legal_model] def committeePersonnelActionConcepts : CnLaw.LegalModel (Action → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  CnLaw.LegalModel.mk { remainingAppointmentRoutesModelBinding.reading with supporting := remainingAppointmentRoutesModelBinding.reading.supporting ++ [
      ⟨item2004_9Routes.reading.source,.historicalText,"2004版决定国务院有关人选的动作。"⟩,
      ⟨item2004_10Routes.reading.source,.historicalText,"2004版决定军委其他人选的动作。"⟩,
      ⟨item2004_11Routes.reading.source,.historicalText,"2004版法院任免的动作。"⟩,
      ⟨item2004_12Routes.reading.source,.historicalText,"2004版检察机关任免、批准的动作。"⟩] }
    (fun
      | .decideCandidate => [.decide]
      | .appointOrRemove => [.appoint,.remove]
      | .approveAppointmentOrRemoval => [.approve,.appoint,.remove])


/-- 第9项的主体、完整职位路线、提名及第9、10项共同的闭会条件。
实际人事事实仍由 supported 的三态证据入口判断。 -/
@[norm_projection] def item2018_9RoutesProjection : CnLaw.LegalModel.EnumerationProjection item2018_9Routes :=
  { relation := .authority,actor := "全国人民代表大会常务委员会",prerequisites := ["在全国人民代表大会闭会期间"]
    decode := item2018_9RoutesMapping.decode,auditModelOmissions := true }

/-- 第10项的主体、完整职位路线、提名及第9、10项共同的闭会条件。
实际人事事实仍由 supported 的三态证据入口判断。 -/
@[norm_projection] def item2018_10RoutesProjection : CnLaw.LegalModel.EnumerationProjection item2018_10Routes :=
  { relation := .authority,actor := "全国人民代表大会常务委员会",prerequisites := ["在全国人民代表大会闭会期间"]
    decode := item2018_10RoutesMapping.decode,auditModelOmissions := true }

/-- 第11项的主体、完整职位路线及提请依据；本项不附加第9、10项的闭会条件。
实际人事事实仍由 supported 的三态证据入口判断。 -/
@[norm_projection] def item2018_11RoutesProjection : CnLaw.LegalModel.EnumerationProjection item2018_11Routes :=
  { relation := .authority,actor := "全国人民代表大会常务委员会",prerequisites := []
    decode := item2018_11RoutesMapping.decode,auditModelOmissions := true }

/-- 第12项的主体、完整职位路线及提请依据；本项不附加第9、10项的闭会条件。
实际人事事实仍由 supported 的三态证据入口判断。 -/
@[norm_projection] def item2018_12RoutesProjection : CnLaw.LegalModel.EnumerationProjection item2018_12Routes :=
  { relation := .authority,actor := "全国人民代表大会常务委员会",prerequisites := []
    decode := item2018_12RoutesMapping.decode,auditModelOmissions := true }

/-- 第13项的主体、完整职位路线及提请依据；本项不附加第9、10项的闭会条件。
实际人事事实仍由 supported 的三态证据入口判断。 -/
@[norm_projection] def item2018_13RoutesProjection : CnLaw.LegalModel.EnumerationProjection item2018_13Routes :=
  { relation := .authority,actor := "全国人民代表大会常务委员会",prerequisites := []
    decode := item2018_13RoutesMapping.decode,auditModelOmissions := true }
end CnLaw.Semantics.Constitution.CommitteePersonnel
