import CnLaw.Kernel.Edition
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国国防法（2020-12-26 修订，依第73条自 2021-01-01 施行）
工信部西藏自治区通信管理局 https://xzca.miit.gov.cn/zwgk/zcwj/flfg/art/2022/art_b0172c706da44ac1a2b19ab25fb13a90.html

第51条第2款核对政府层级、受损者和同一征收或征用事件，第58条第2款核对
受损主体和致损原因。逐人逐项判断直接经济损失，不计算金额或推定两款可以重复受偿。
-/

namespace CnLaw.Semantics.NationalDefense
open CnLaw CnLaw.Organization
inductive DefenseEdition where | revised2020 deriving DecidableEq
@[legal_auxiliary "固定镜像的版本元数据，供按日查找正文，不判定个案适用"]
def edition2020 : Edition.Version := ⟨"cn_02_031", "法律/国防法",
  "81ba8aa06fcfee0c4ac8cc2b8962c3a9f5de551e74d40f642209b883081533be", 20210101, none⟩
@[legal_edition_family] def defenseFamily : Edition.Family DefenseEdition :=
  let ref : Edition.Reference := ⟨edition2020.instrument, "2020-12-26"⟩
  ⟨edition2020.instrument, [(.revised2020, ⟨ref, "中华人民共和国国防法"⟩)], by decide,
    by decide, by decide, by decide, [(.revised2020, ⟨ref, edition2020⟩)]⟩
example : Edition.lookup [edition2020] "cn_02_031" 20201231 = .outsideRecordedPeriods := by decide
example : Edition.lookup [edition2020] "cn_02_031" 20210101 = .unique edition2020 := by decide

@[legal_auxiliary "按输入名单折叠三值析取，不自行选定名单或事实"]
private def anyFact {α : Type} (xs : List α) (f : α → FactStatus) : FactStatus :=
  (xs.map f).foldr FactStatus.or .negated

@[legal_auxiliary "三值析取右单位元，用于展开名单"]
private theorem or_negated (a : FactStatus) : a.or .negated = a := by
  cases a <;> rfl

@[legal_auxiliary "三值析取的代数性质，供两款的成立条件证明复用"]
private theorem or_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_source] def art51p2 : LawSource.SourceText where
  provision := .fromFamily defenseFamily .revised2020 51 "2"
  quotation := "县级以上人民政府对被征收、征用者因征收、征用所造成的直接经济损失，按照国家有关规定给予公平、合理的补偿。"

/-- 人民政府的层级下限包含县级。 -/
@[legal_model, legal_non_action] inductive Level where
  | belowCounty | county | aboveCounty
  deriving DecidableEq

attribute [legal_auxiliary "低于县级是明列范围外的比较状态"] Level.belowCounty

@[legal_model] def levels : LegalModel (List Level) :=
  ⟨{ source := art51p2
     methods := [.literal]
     conclusion := "人民政府的层级下限包含县级。"
     scopeNote := "只核层级，不分配具体管辖。" }, [.county, .aboveCounty]⟩

@[legal_model] def levelsMapping : LegalModel.EnumerationMapping levels where
  entries := [("县级以上", [.county, .aboveCounty])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 被征收者和被征用者均属受补偿主体。 -/
@[legal_model, legal_non_action] inductive Affected where
  | expropriated | requisitioned
  deriving DecidableEq

@[legal_model] def affectedParties : LegalModel (List Affected) :=
  ⟨{ source := art51p2
     methods := [.literal]
     conclusion := "被征收者和被征用者均属受补偿主体。"
     scopeNote := "按受损者身份分类，不判断征收或征用权限。" }, [.expropriated, .requisitioned]⟩

@[legal_model] def affectedPartiesMapping : LegalModel.EnumerationMapping affectedParties where
  entries := [("被征收、征用者", [.expropriated, .requisitioned])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 每一身份分别输入当事人资格及该次事件对本项损失的因果关系。层级不明用 none。 -/
@[legal_model] def duty : LegalModel
    (Option Level → (Affected → FactStatus) → (Affected → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := art51p2
     methods := [.literal]
     conclusion := "县级以上人民政府对相应被征收或被征用者因该次事件所受直接经济损失，按国家有关规定给予公平、合理的补偿。"
     scopeNote := "只核该款义务的主体层级和损失要件，不推定具体政府有管辖权，也不判断履行是否公平合理。"
     assumptions := ["按同一受损者、同一损失逐事件核对，不能跨事件拼接。"]
     externalFacts := ["候选人民政府层级、当事人身份、各事件因果关系及损失是否为直接经济损失。"] },
   fun level party cause direct =>
     let inScope := match level with
       | none => FactStatus.undetermined
       | some l => FactStatus.ofBool (levels.expected.contains l)
     let linked := fun a => (party a).and (cause a)
     inScope.and (direct.and (anyFact affectedParties.expected linked))⟩

theorem duty_iff (l : Option Level) (p c : Affected → FactStatus) (d : FactStatus) :
    duty.expected l p c d = .established ↔
      (l = some .county ∨ l = some .aboveCounty) ∧ d = .established ∧
      ((p .expropriated = .established ∧ c .expropriated = .established) ∨
       (p .requisitioned = .established ∧ c .requisitioned = .established)) := by
  simp only [duty, affectedParties, anyFact, List.map, List.foldr, or_negated,
    FactStatus.and_eq_established_iff, or_iff]
  cases l with
  | none => simp
  | some l => cases l <;> simp [levels, FactStatus.ofBool]

/-- 层级未明不会证成义务；已否定直接经济损失时仍可排除此款。 -/
theorem unknown_level (p c : Affected → FactStatus) (d : FactStatus) :
    duty.expected none p c d ≠ .established ∧
    duty.expected none p c .negated = .negated := by
  simp [duty_iff]
  rfl

-- 身份和原因分属不同事件，即使达到县级也不能拼接。
example : duty.expected (some .county)
    (fun a => .ofBool (a == .expropriated)) (fun a => .ofBool (a == .requisitioned))
    .established = .negated := by decide
example : duty.expected (some .county) (fun _ => .established)
    (fun a => .ofBool (a == .requisitioned)) .established = .established := by decide
example : duty.expected (some .belowCounty) (fun _ => .established)
    (fun _ => .established) .established = .negated := by decide

@[legal_source] def art58p2 : LawSource.SourceText where
  provision := .fromFamily defenseFamily .revised2020 58 "2"
  quotation := "公民和组织因国防建设和军事活动在经济上受到直接损失的，可以依照国家有关规定获得补偿。"

/-- 公民和组织分别可以成为受损主体。 -/
@[legal_model, legal_non_action] inductive Claimant where
  | citizen | organization
  deriving DecidableEq

@[legal_model] def claimants : LegalModel (List Claimant) :=
  ⟨{ source := art58p2
     methods := [.literal]
     conclusion := "公民和组织分别可以成为受损主体。"
     scopeNote := "不移入第一款的训练或任务条件。" }, [.citizen, .organization]⟩

@[legal_model] def claimantsMapping : LegalModel.EnumerationMapping claimants where
  entries := [("公民", [.citizen]), ("组织", [.organization])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 国防建设和军事活动按并列的致损事由理解。 -/
@[legal_model, legal_non_action] inductive Origin where
  | construction | militaryActivity
  deriving DecidableEq

@[legal_model] def origins : LegalModel (List Origin) :=
  ⟨{ source := art58p2
     methods := [.literal]
     conclusion := "国防建设和军事活动按并列的致损事由理解。"
     scopeNote := "标识损失来源，不描述实施行为或授予权限。" }, [.construction, .militaryActivity]⟩

@[legal_model] def originsMapping : LegalModel.EnumerationMapping origins where
  entries := [("国防建设", [.construction]), ("军事活动", [.militaryActivity])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 能否进入依国家有关规定获得补偿的范围。身份与原因分别核查，未核定不记为否定。 -/
@[legal_model] def eligibility : LegalModel
    ((Claimant → FactStatus) → (Origin → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := art58p2
     methods := [.literal]
     conclusion := "公民或组织因任一列明事由受到直接经济损失，可以依照国家有关规定获得补偿。"
     scopeNote := "不要求先有征收征用，不据此指定给付机关或认定实际获偿。"
     assumptions := ["并列事由按各自足以致损理解，不要求同时发生。"]
     externalFacts := ["主体资格、各事由与该项损失的因果关系、损失的直接性和经济性质。"] },
   fun who cause direct =>
     (anyFact claimants.expected who).and
       (direct.and (anyFact origins.expected cause))⟩

theorem eligibility_iff (w : Claimant → FactStatus) (c : Origin → FactStatus) (d : FactStatus) :
    eligibility.expected w c d = .established ↔
      (w .citizen = .established ∨ w .organization = .established) ∧ d = .established ∧
      (c .construction = .established ∨ c .militaryActivity = .established) := by
  simp only [eligibility, claimants, origins, anyFact, List.map, List.foldr, or_negated,
    FactStatus.and_eq_established_iff, or_iff]

/-- 主体已核定且损失直接，一项原因否定、另一项待核时不能径行拒绝。 -/
theorem cause_pending (w : Claimant → FactStatus) (h : w .organization = .established) :
    eligibility.expected w (fun o => if o = .construction then .negated else .undetermined)
      .established = .undetermined := by
  simp only [eligibility, claimants, origins, anyFact, List.map, List.foldr, or_negated, h]
  cases w .citizen <;> rfl

/-- 同一损失仅属间接损失时，两款均不能据此成立，其他救济另查。 -/
theorem indirect_loss (l : Option Level) (p c : Affected → FactStatus)
    (w : Claimant → FactStatus) (o : Origin → FactStatus) :
    duty.expected l p c .negated = .negated ∧
    eligibility.expected w o .negated = .negated := by
  constructor
  · cases l with
    | none => rfl
    | some l => cases l <;> rfl
  · change (anyFact claimants.expected w).and .negated = .negated
    cases anyFact claimants.expected w <;> rfl

-- 仅有国防建设致损且未被征收征用的组织，两款结论可以不同。
example :
    eligibility.expected (fun a => .ofBool (a == .organization))
      (fun o => .ofBool (o == .construction)) .established = .established ∧
    duty.expected (some .county) (fun _ => .negated) (fun _ => .negated)
      .established = .negated := by decide

end CnLaw.Semantics.NationalDefense
