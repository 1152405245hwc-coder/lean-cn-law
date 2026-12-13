import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers

/-!
# 全国人大其他明列及开放职权（第62条第10—16项）

2018年文本：计划预算、改变或撤销不适当决定、区划及特别行政区、战争和平与其他职权。
开放职权的实际依据须外部核对，不由条文兜底自动产生权限。

## 明列职权和剩余事项
第62条第10、11项审查及批准计划、预算和执行报告；第12项改变或者撤销常委会不适当决定；
第13、14项批准省级单位建置及决定特别行政区设立制度，第15项决定战争和平问题。
行为与事项的对应关系为封闭明列，不把“其他职权”混入上述集合。
第16项的额外权力属于应由最高国家权力机关行使的其他职权，具体事项仍须有相应依据；空证据返回待定而非授权。
实际计划预算内容、决定不适当的认定、特别行政区制度及决议是否生效不由本模型作出。
-/

namespace CnLaw.Semantics.Constitution.ListedPowers

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 第62条第10—15项：明列职权及行为对象 -/

/-- 第62条第10—15项中的审查、批准、改变、撤销和决定为不同法定动作，不能仅凭同一事项认定所有动作都属于职权。 -/
@[legal_model] inductive Action where
  | examine | approve | change | revoke | decide
  deriving DecidableEq, Repr

/-- 第62条第10—15项按计划、预算、常委会决定、区划、特别行政区及战争和平区分对象。 -/
@[legal_model] inductive Subject where
  | developmentPlan | planExecutionReport | stateBudget | budgetExecutionReport
  | standingCommitteeDecision | provinceEstablishment | autonomousRegionEstablishment
  | municipalityEstablishment | sarEstablishment | sarSystem | warAndPeace
  deriving DecidableEq, Repr

/-- 第10至15项明列职权。第12项要求对象确为常委会的决定，其是否不适当另行认定。
对 actor、action、subject 联合匹配；仅对常委会决定这个对象行使改变或撤销权时才使用不适当事实，其它明列事项按各自行为判断。 -/
@[legal_model] def listed (actor : OrgId) (action : Action) (subject : Subject)
    (impropriety : FactStatus) : FactStatus :=
  if some actor != orgIdOfBody .npc then .negated else
  match subject with
  | .developmentPlan | .planExecutionReport | .stateBudget | .budgetExecutionReport =>
    FactStatus.ofBool (action == .examine || action == .approve)
  | .standingCommitteeDecision =>
    (FactStatus.ofBool (action == .change || action == .revoke)).and impropriety
  | .provinceEstablishment | .autonomousRegionEstablishment | .municipalityEstablishment =>
    FactStatus.ofBool (action == .approve)
  | .sarEstablishment | .sarSystem | .warAndPeace => FactStatus.ofBool (action == .decide)

@[legal_source] def source2018Art62p1Item10 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨62,0⟩,"1"⟩
  quotation := "（十）审查和批准国民经济和社会发展计划和计划执行情况的报告；"

@[legal_source] def source2018Art62p1Item11 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨62,0⟩,"1"⟩
  quotation := "（十一）审查和批准国家的预算和预算执行情况的报告；"

@[legal_source] def source2018Art62p1Item12 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨62,0⟩,"1"⟩
  quotation := "（十二）改变或者撤销全国人民代表大会常务委员会不适当的决定；"

@[legal_source] def source2018Art62p1Item13 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨62,0⟩,"1"⟩
  quotation := "（十三）批准省、自治区和直辖市的建置；"

@[legal_source] def source2018Art62p1Item14 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨62,0⟩,"1"⟩
  quotation := "（十四）决定特别行政区的设立及其制度；"

@[legal_source] def source2018Art62p1Item15 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨62,0⟩,"1"⟩
  quotation := "（十五）决定战争和和平的问题；"

@[legal_model] def listedFunctionsModelBinding :=
  CnLaw.LegalModel.mk
    { source := source2018Art62p1Item10, methods := [.literal]
      conclusion := "计划预算审查批准、常委会不适当决定的改变撤销、行政区建置及特别行政区制度、战争和平决定分列。"
      scopeNote := "各项行为与对象分别核对；不适当为外部认定。"
      supporting := [⟨source2018Art62p1Item11,.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨source2018Art62p1Item12,.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨source2018Art62p1Item13,.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨source2018Art62p1Item14,.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨source2018Art62p1Item15,.relatedProvision,"同一判断所涉独立条文。"⟩] }
    ((listed))

/-! ## 第62条第16项：其他职权的依据 -/

/-- 第16项要求有权主体就该具体事项是否应由最高国家权力机关行使作出认定；缺少认定时职权依据待定。
basis 是针对具体 matter 的外部依据评估；即使机关为人大，缺少依据仍不会从第16项自动产生具体权力。 -/
@[legal_model] def otherPower {Matter : Type} (actor : OrgId) (matter : Matter)
    (basis : Option (Matter → FactStatus)) : FactStatus :=
  let other : ComparisonConditions.Residual Matter :=
    .explicit (fun m => (basis.map (fun assess => assess m)).getD .undetermined)
  (FactStatus.ofBool (some actor == orgIdOfBody .npc)).and (other.assess .negated matter)

@[legal_source] def source2018Art62p1Item16 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨62,0⟩,"1"⟩
  quotation := "（十六）应当由最高国家权力机关行使的其他职权。"

@[legal_model] def residualPowerModelBinding :=
  CnLaw.LegalModel.mk
    { source := source2018Art62p1Item16, methods := [.literal]
      conclusion := "全国人大行使应当由最高国家权力机关行使的其他职权。"
      scopeNote := "其他事项是否应属最高国家权力机关须有依据，缺证待定。" }
    (((fun actor matter basis => otherPower (Matter := _root_.Unit) actor matter basis)))

end CnLaw.Semantics.Constitution.ListedPowers
