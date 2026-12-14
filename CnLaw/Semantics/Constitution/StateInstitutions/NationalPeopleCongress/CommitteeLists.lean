import CnLaw.Semantics.Constitution.Editions
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitutional.Organization.Authority

/-!
# 形式化范围：中华人民共和国宪法第65条末款、第67条第6项（2004、2018年文本）
- 第65条末款：常委会成员兼职限制。
- 第67条第6项：监督工作的具体机关；2018年两处均增列监察机关，但类别与具体组织不同。
只核验各版明列范围，不认定外部任职事实或具体监督行为。

## 版本化名单与不同法律效果
第65条末款是常委会组成人员兼任机关职务的禁止；第67条第6项是常委会监督工作的明列对象。
两个名单均在2018年增加监察机关，但一个是职务类别，一个是具体监督机关；不能共用为同一法律后果。
枚举类型可以覆盖两版全集，按版筛选才是具体条文的范围。兼职前提包含成员及实际任职事实，未知不等于没有兼任。
回归用2004版与2018版监察类别差异、错误监督机关及缺失任职事实区分范围；名单等价比较允许换序但保留完整成员数。
-/
namespace CnLaw.Semantics.Constitution.CommitteeLists

open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.LawSource (SourceText)

/-! ## 共用类型 -/

@[legal_source] def source2004Art65p8 : CnLaw.LawSource.SourceText :=
  CnLaw.LawSource.SourceText.fromFamily CnLaw.Semantics.Constitution.constitutionFamily .amended2004 ⟨65,0⟩ "8"
    "全国人民代表大会常务委员会的组成人员不得担任国家行政机关、审判机关和检察机关的职务。"

@[legal_source] def incompatibilitySource : CnLaw.LawSource.SourceText :=
  CnLaw.LawSource.SourceText.fromFamily CnLaw.Semantics.Constitution.constitutionFamily .amended2018 ⟨65,0⟩ "8"
    "全国人民代表大会常务委员会的组成人员不得担任国家行政机关、监察机关、审判机关和检察机关的职务。"

@[legal_source] def source2004Art67p1Item6 : CnLaw.LawSource.SourceText :=
  CnLaw.LawSource.SourceText.fromFamily CnLaw.Semantics.Constitution.constitutionFamily .amended2004 ⟨67,0⟩ "1"
    "（六）监督国务院、中央军事委员会、最高人民法院和最高人民检察院的工作；"

@[legal_source] def oversightSource : CnLaw.LawSource.SourceText :=
  CnLaw.LawSource.SourceText.fromFamily CnLaw.Semantics.Constitution.constitutionFamily .amended2018 ⟨67,0⟩ "1"
    "（六）监督国务院、中央军事委员会、国家监察委员会、最高人民法院和最高人民检察院的工作；"

/-- 第65条末款的机关职务类别；跨版全集包含后版新增监察机关，具体版别另行筛选。 -/
@[legal_model, legal_non_action] inductive OfficeClass where
  | administration | supervision | adjudication | prosecution
  deriving DecidableEq, Repr

/-- 第67条第6项逐版列举的监督机关，不将机关职务类别当作具体监督对象。 -/
@[legal_model, legal_non_action] inductive OversightTarget where
  | stateCouncil | militaryCommission | supervisionCommission | supremeCourt | supremeProcuratorate
  deriving DecidableEq, Repr

/-! ## 第65条末款：常委会成员兼职限制（各版共用模型） -/




def incompatibilityReadingFor (source : SourceText) (conclusion : String) :
    CnLaw.Interpretation.Reading SourceText :=
  { source := source, methods := [.literal,.historical]
    conclusion := conclusion
    scopeNote := "仅各版第65条明列的兼职限制，不把没有明列解释为其他法律允许兼职。"
    assumptions := ["OfficeClass 表示2004和2018所列机关类别的并集；构造子存在不代表某版已明列。"]
    externalFacts := ["同一人在同一期间的常委会成员身份、实际任职及机关类别。"] }

@[legal_model] def historicIncompatibilityBinding : CnLaw.LegalModel (List OfficeClass) :=
  ⟨incompatibilityReadingFor source2004Art65p8 "常委会组成人员不得担任行政、审判、检察机关职务。",
   [.administration, .adjudication, .prosecution]⟩

@[legal_model] def incompatibilityBinding : CnLaw.LegalModel (List OfficeClass) :=
  ⟨incompatibilityReadingFor incompatibilitySource "常委会组成人员不得担任行政、监察、审判、检察机关职务。",
   [.administration, .supervision, .adjudication, .prosecution]⟩

@[legal_auxiliary "聚合第65条末款各版实际绑定的兼职限制"]
def incompatibilityRules := [historicIncompatibilityBinding, incompatibilityBinding]

@[legal_auxiliary "兼职限制的输入由该项实际绑定派生，不引用其他权力的版别名单"]
abbrev Edition := CnLaw.Semantics.Constitution.ScopedEdition
  (CnLaw.LegalModel.supportedEditions CnLaw.Semantics.Constitution.constitutionFamily incompatibilityRules)

def incompatibilityReading (edition : Edition) : CnLaw.Interpretation.Reading SourceText :=
  (CnLaw.LegalModel.ruleAtSupportedEdition
    CnLaw.Semantics.Constitution.constitutionFamily incompatibilityRules edition).reading

/-- 按实际绑定版本给出兼职禁止的完整明列范围。 -/
@[legal_model] def incompatibleOffices (edition : Edition) : List OfficeClass :=
  CnLaw.LegalModel.expectedAtSupportedEdition
    CnLaw.Semantics.Constitution.constitutionFamily incompatibilityRules edition

/-- 常委会成员身份和在相应机关任职须属于同一人在同一时间的事实；此处仅核验第65条明文规定的兼职限制。
检查常委会成员实际兼任某机关职务的前提，并按版本确认类别是否明列禁止。未知职务或事实不能自动形成违法判断。 -/
@[legal_model] def expressIncompatibility (edition : Edition) (office : Option OfficeClass)
    (member holdsOffice : FactStatus) : FactStatus :=
  let listed := match office with
    | none => FactStatus.undetermined
    | some k => FactStatus.ofBool ((incompatibleOffices edition).contains k)
  member.and (holdsOffice.and listed)


@[legal_model] def incompatibilityBindingMapping : CnLaw.LegalModel.EnumerationMapping incompatibilityBinding :=
  { entries := [("国家行政机关",[.administration]), ("监察机关",[.supervision]), ("审判机关",[.adjudication]), ("检察机关",[.prosecution])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }



@[legal_model] def incompatibilityConditionsModelBinding : CnLaw.LegalModel
    (Option OfficeClass → FactStatus → FactStatus → FactStatus) :=
  ⟨incompatibilityReading .amended2018, expressIncompatibility .amended2018⟩


@[legal_model] def historicIncompatibilityBindingMapping : CnLaw.LegalModel.EnumerationMapping historicIncompatibilityBinding :=
  { entries := [("国家行政机关",[.administration]), ("审判机关",[.adjudication]), ("检察机关",[.prosecution])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }



@[legal_model] def historicIncompatibilityConditionsModelBinding : CnLaw.LegalModel
    (Option OfficeClass → FactStatus → FactStatus → FactStatus) :=
  ⟨incompatibilityReading .amended2004, expressIncompatibility .amended2004⟩

/-! ### 模型回归 -/
-- 2018版监察类别列入禁止范围，但实际兼任事实缺失，不能认定违反禁止。
example : expressIncompatibility .amended2018 (some .supervision) .established .undetermined = .undetermined := by decide
-- 2004版不含2018年新增监察机关类别，不能以新名单回溯。
example : expressIncompatibility .amended2004 (some .supervision) .established .established = .negated := by decide

/-! ## 第67条第6项：明列受监督机关（各版共用模型） -/




def oversightReadingFor (source : SourceText) (conclusion : String) :
    CnLaw.Interpretation.Reading SourceText :=
  { source := source, methods := [.literal,.historical]
    conclusion := conclusion
    scopeNote := "本项明列机关与监督工作的职权，不推定其他授权或已经监督。"
    assumptions := ["OversightTarget 表示两版具体受监督机关的并集，不等同于第65条的机关类别。"]
    externalFacts := ["实际行为机关及受监督机关身份。"] }

@[legal_model] def historicOversightBinding : CnLaw.LegalModel (List OversightTarget) :=
  ⟨oversightReadingFor source2004Art67p1Item6 "常委会监督国务院、中央军委、最高法、最高检的工作。",
   [.stateCouncil, .militaryCommission, .supremeCourt, .supremeProcuratorate]⟩

@[legal_model] def oversightBinding : CnLaw.LegalModel (List OversightTarget) :=
  ⟨oversightReadingFor oversightSource "常委会监督国务院、中央军委、国家监察委、最高法、最高检的工作。",
   [.stateCouncil, .militaryCommission, .supervisionCommission, .supremeCourt, .supremeProcuratorate]⟩

@[legal_auxiliary "聚合第67条第6项各版实际绑定的监督范围"]
def oversightRules := [historicOversightBinding, oversightBinding]

/-- 此项独立派生版本输入；同机关的第65条兼职限制不能扩大本项范围。 -/
@[legal_auxiliary "监督对象的版本输入仅由该项的实际模型绑定派生"]
abbrev OversightEdition := CnLaw.Semantics.Constitution.ScopedEdition
  (CnLaw.LegalModel.supportedEditions CnLaw.Semantics.Constitution.constitutionFamily oversightRules)

def oversightReading (edition : OversightEdition) : CnLaw.Interpretation.Reading SourceText :=
  (CnLaw.LegalModel.ruleAtSupportedEdition
    CnLaw.Semantics.Constitution.constitutionFamily oversightRules edition).reading

/-- 按实际绑定版本给出监督机关明列名单，不是所有依法可受监督组织的全集。 -/
@[legal_model] def oversightTargets (edition : OversightEdition) : List OversightTarget :=
  CnLaw.LegalModel.expectedAtSupportedEdition
    CnLaw.Semantics.Constitution.constitutionFamily oversightRules edition

-- 第65条仍有2004版绑定，并不证明这一项缺失的2004版监督规则存在。
example : CnLaw.LegalModel.supportedEditions CnLaw.Semantics.Constitution.constitutionFamily
    [oversightBinding] = [.amended2018] := by decide

/-- 核验该机关是否属于本项明列的监督对象，并非个案监督行为授权。 -/
@[legal_model] def hasListedOversight (edition : OversightEdition) (actor : OrgId) (target : OversightTarget) : Bool :=
  actor == npcscOrgId && (oversightTargets edition).contains target


@[legal_model] def oversightBindingMapping : CnLaw.LegalModel.EnumerationMapping oversightBinding :=
  { entries := [("国务院",[.stateCouncil]), ("中央军事委员会",[.militaryCommission]), ("国家监察委员会",[.supervisionCommission]), ("最高人民法院",[.supremeCourt]), ("最高人民检察院",[.supremeProcuratorate])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }



@[legal_model] def oversightActorModelBinding : CnLaw.LegalModel (OrgId → OversightTarget → Bool) :=
  ⟨oversightReading .amended2018, hasListedOversight .amended2018⟩


@[legal_model] def historicOversightBindingMapping : CnLaw.LegalModel.EnumerationMapping historicOversightBinding :=
  { entries := [("国务院",[.stateCouncil]), ("中央军事委员会",[.militaryCommission]), ("最高人民法院",[.supremeCourt]), ("最高人民检察院",[.supremeProcuratorate])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }



@[legal_model] def historicOversightActorModelBinding : CnLaw.LegalModel (OrgId → OversightTarget → Bool) :=
  ⟨oversightReading .amended2004, hasListedOversight .amended2004⟩

/-! ### 模型回归 -/
-- 2018版对应常委会监督国家监察委员会。
example : hasListedOversight .amended2018 npcscOrgId .supervisionCommission = true := by decide
-- 2004版在本项没有国家监察委员会，保持历史明列范围。
example : hasListedOversight .amended2004 npcscOrgId .supervisionCommission = false := by decide
-- 机关换成全国人大即不属于第67条第6项常委会的模型判断。
example : hasListedOversight .amended2018 npcOrgId .supervisionCommission = false := by decide

end CnLaw.Semantics.Constitution.CommitteeLists
