import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.Editions
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Establishment

/-!
# 形式化范围：中华人民共和国宪法第101条（2004、2018年修正文本）

第一款：地方各级人大选举、罢免本级政府的明列正副职。第二款：县级以上人大选举、罢免本级法院院长、
检察院检察长，以及2018年增列的监察委员会主任；检察长另须由上级检察长提请该级人大常委会批准。
不把提出、选举、罢免和批准合并为同一机关的职权。具体机关身份、职务和程序事实由调用者核实。
-/
namespace CnLaw.Semantics.Constitution.LocalOrgans.Personnel
open CnLaw CnLaw.Organization

/-! ## 第101条第一款：政府职务 -/

/-- 仅表示本款列举的职务；具体人员是否处于本级政府及相应层级是外部事实。 -/
@[legal_model] inductive GovernmentOffice where
  | governor | deputyGovernor | mayor | deputyMayor | countyHead | deputyCountyHead
  | districtHead | deputyDistrictHead | townshipHead | deputyTownshipHead | townHead | deputyTownHead
  deriving DecidableEq, Repr

/-- 两种行为虽属同一机关的职权，但仍分别表示；不判断具体表决是否已完成。 -/
@[legal_model] inductive Action where | elect | remove deriving DecidableEq, Repr

@[legal_model] def governmentOffices : List GovernmentOffice :=
  [.governor,.deputyGovernor,.mayor,.deputyMayor,.countyHead,.deputyCountyHead,
   .districtHead,.deputyDistrictHead,.townshipHead,.deputyTownshipHead,.townHead,.deputyTownHead]

@[legal_model] def governmentActions : List Action := [.elect,.remove]

/-- 本级关系与法定机关身份缺证时不推定具有该项职权。 -/
@[legal_model] def governmentAuthority (office : GovernmentOffice) (action : Action)
    (localCongress sameLevel : FactStatus) : FactStatus :=
  FactStatus.all [.ofBool (governmentOffices.contains office), .ofBool (governmentActions.contains action),
    localCongress, sameLevel]

@[legal_source] def source2018Art101p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨101,0⟩,"1"⟩
  quotation := "地方各级人民代表大会分别选举并且有权罢免本级人民政府的省长和副省长、市长和副市长、县长和副县长、区长和副区长、乡长和副乡长、镇长和副镇长。"

@[legal_source] def source2004Art101p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2004-03-14",⟨101,0⟩,"1"⟩
  quotation := "地方各级人民代表大会分别选举并且有权罢免本级人民政府的省长和副省长、市长和副市长、县长和副县长、区长和副区长、乡长和副乡长、镇长和副镇长。"

@[legal_model] def governmentOfficeBinding : LegalModel (List GovernmentOffice) :=
  ⟨{ source := source2018Art101p1, methods := [.literal]
     conclusion := "地方各级人大对本级政府明列的十二类正副职拥有选举及罢免职权。"
     scopeNote := "仅明列政府职位，不推定某一人大有权选择其他层级职位。"
     supporting := [⟨source2004Art101p1,.relatedProvision,"2004版同款保留同一明列范围。"⟩]
     externalFacts := ["相应政府、职务所属层级及地方人大机关身份。"] }, governmentOffices⟩

@[legal_model] def historicGovernmentOfficeBinding : LegalModel (List GovernmentOffice) :=
  ⟨{ source := source2004Art101p1, methods := [.literal]
     conclusion := "2004年修正文本保留同一明列政府职务。"
     scopeNote := "仅历史原文见证，无独立历史 Norm 对照。" }, governmentOffices⟩

@[legal_model] def governmentAuthorityBinding :=
  LegalModel.mk governmentOfficeBinding.reading (governmentAuthority, governmentActions)

theorem governmentAuthority_iff (o : GovernmentOffice) (a : Action) (c l : FactStatus) :
    governmentAuthority o a c l = .established ↔ c = .established ∧ l = .established := by
  cases o <;> cases a <;> cases c <;> cases l <;> decide

/-! ## 第101条第二款：县级以上人大的人事职权及检察长批准程序 -/

/-- 统一版别，仅接收本专题已核对的两个修正文本。 -/
@[legal_auxiliary "使用统一宪法版本身份，限制在已核对的2004、2018版"]
abbrev Edition := CnLaw.Semantics.Constitution.ScopedEdition [.amended2004,.amended2018]

@[legal_model] inductive JudicialOffice where
  | supervisionDirector | courtPresident | procuratorGeneral
  deriving DecidableEq, Repr

/-- 2004版没有本款明列的监察委员会主任；不由此判断其他法源或某一案件。 -/
@[legal_model] def judicialOffices (e : Edition) : List JudicialOffice :=
  if e == .amended2018 then [.supervisionDirector,.courtPresident,.procuratorGeneral]
  else [.courtPresident,.procuratorGeneral]

/-- 第101条第二款要求县级及以上且本级；层级未知须保留待定。 -/
@[legal_model] def judicialAuthority (e : Edition) (office : JudicialOffice)
    (action : Action) (level : Option LocalOrgans.Level)
    (localCongress sameLevel : FactStatus) : FactStatus :=
  FactStatus.all [.ofBool ((judicialOffices e).contains office), .ofBool (governmentActions.contains action),
    (match level with | none => .undetermined | some .belowCounty => .negated | some _ => .established),
    localCongress, sameLevel]

/-- 上级检察院检察长提请，与该级人大常委会批准，是两个独立程序角色。 -/
@[legal_model] inductive ApprovalStage where | upperProcuratorSubmission | correspondingCommitteeApproval
  deriving DecidableEq, Repr

/-- 只对本条明列的检察长选举和罢免返回追加程序；空列表不排除其他法源程序。 -/
@[legal_model] def approvalStages (office : JudicialOffice) (_action : Action) : List ApprovalStage :=
  if office == .procuratorGeneral then [.upperProcuratorSubmission,.correspondingCommitteeApproval] else []

/-- 这里只核查本条追加程序，不能代替对原选举、罢免权限和事实的核查。 -/
@[legal_model] def approvalEvidence (office : JudicialOffice) (action : Action)
    (evidence : ApprovalStage → FactStatus) : FactStatus :=
  FactStatus.all ((approvalStages office action).map evidence)

@[legal_source] def source2018Art101p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨101,0⟩,"2"⟩
  quotation := "县级以上的地方各级人民代表大会选举并且有权罢免本级监察委员会主任、本级人民法院院长和本级人民检察院检察长。选出或者罢免人民检察院检察长，须报上级人民检察院检察长提请该级人民代表大会常务委员会批准。"

@[legal_source] def source2004Art101p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2004-03-14",⟨101,0⟩,"2"⟩
  quotation := "县级以上的地方各级人民代表大会选举并且有权罢免本级人民法院院长和本级人民检察院检察长。选出或者罢免人民检察院检察长，须报上级人民检察院检察长提请该级人民代表大会常务委员会批准。"

@[legal_model] def judicialOfficeBinding : LegalModel (List JudicialOffice) :=
  ⟨{ source := source2018Art101p2, methods := [.literal,.historical]
     conclusion := "县级以上的本级人大选举及罢免三类明列职务；2004版仅两类。"
     scopeNote := "明列权限，具体层级及身份须核定；不从未列出推导一般禁止。"
     supporting := [⟨source2004Art101p2,.relatedProvision,"旧版对照，2018年新增监察委员会主任。"⟩] },
   judicialOffices .amended2018⟩

@[legal_model] def historicJudicialOfficeBinding : LegalModel (List JudicialOffice) :=
  ⟨{ source := source2004Art101p2, methods := [.literal]
     conclusion := "本版明列法院院长及检察院检察长两类。"
     scopeNote := "限2004修正文本，历史结构化抽取未核验。" }, judicialOffices .amended2004⟩

@[legal_model] def judicialAuthorityBinding := LegalModel.mk judicialOfficeBinding.reading judicialAuthority

@[legal_model] def procuratorApprovalBinding : LegalModel (JudicialOffice → Action → List ApprovalStage) :=
  ⟨{ source := source2018Art101p2, methods := [.literal]
     conclusion := "选出或罢免检察长，须报上级检察长提请该级人大常委会批准。"
     scopeNote := "两动作均须追加程序，提请者和批准者不同；其他职务不由本款推定相同程序。"
     supporting := [⟨source2004Art101p2,.relatedProvision,"旧版同一程序。"⟩]
     externalFacts := ["上级检察长是否实际提请、该级人大常委会是否批准。"] }, approvalStages⟩

@[legal_model] def approvalEvidenceBinding := LegalModel.mk procuratorApprovalBinding.reading approvalEvidence

theorem procuratorApproval_iff (a : Action) (e : ApprovalStage → FactStatus) :
    approvalEvidence .procuratorGeneral a e = .established ↔
      e .upperProcuratorSubmission = .established ∧ e .correspondingCommitteeApproval = .established := by
  simp [approvalEvidence, approvalStages, FactStatus.all, FactStatus.and_eq_established_iff]

example : judicialAuthority .amended2018 .supervisionDirector .elect (some .county) .established .established = .established := by decide
example : judicialAuthority .amended2004 .supervisionDirector .elect (some .county) .established .established = .negated := by decide
example : judicialAuthority .amended2018 .courtPresident .remove (some .belowCounty) .established .established = .negated := by decide
example : judicialAuthority .amended2018 .courtPresident .remove none .established .established = .undetermined := by decide
example : approvalEvidence .procuratorGeneral .remove (fun s => if s == .upperProcuratorSubmission then .established else .undetermined) = .undetermined := by decide

end CnLaw.Semantics.Constitution.LocalOrgans.Personnel
