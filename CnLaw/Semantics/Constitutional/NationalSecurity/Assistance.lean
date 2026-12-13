import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国国家安全法（2015-07-01 通过、公布并施行，主席令第二十九号）
国家保密局 https://www.gjbmj.gov.cn/n1/2018/0601/c409088-30029401.html

第六章第80条行为保护、请求保护 → 第81条补偿与抚恤优待。
按同一支持、协助国家安全工作事件核定。未核定的事实保留为待定；
否定仅排除本条对应路径。单版建模，不判断历史适用或实际给付。
-/

namespace CnLaw.Semantics.NationalSecurity
open CnLaw.Organization

@[legal_source] def art80p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_040", "2015-07-01", ⟨80, 0⟩, "1"⟩
  quotation := "公民和组织支持、协助国家安全工作的行为受法律保护。"

/-- 公民和组织分别属于行为保护的主体范围。 -/
@[legal_model, legal_non_action] inductive Actor where
  | citizen  -- 公民
  | organization  -- 组织
  deriving DecidableEq, Repr

@[legal_model] def actors : LegalModel (List Actor) :=
  ⟨{ source := art80p1
     methods := [.literal]
     conclusion := "公民和组织分别属于行为保护的主体范围。"
     scopeNote := "不据称谓认定具体主体资格。" },
   [.citizen, .organization]⟩

@[legal_model] def actorsMapping : LegalModel.EnumerationMapping actors where
  entries := [("公民", [.citizen]), ("组织", [.organization])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 身份按类别分别核定，行为是否属于支持、协助国家安全工作另行核定。 -/
@[legal_model] def protectedConduct :
    LegalModel ((Actor → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := art80p1
     methods := [.literal]
     conclusion := "属于任一明列主体且行为属于支持、协助国家安全工作，即受行为保护，无须已遇险。"
     scopeNote := "只判断行为保护，不确定具体措施。"
     externalFacts := ["同一行为人的主体资格和行为性质。"] },
   fun identity conduct =>
     (actors.expected.foldr (fun a rest => (identity a).or rest) .negated).and conduct⟩

theorem protected_iff (id : Actor → FactStatus) (c : FactStatus) :
    protectedConduct.expected id c = .established ↔
      (id .citizen = .established ∨ id .organization = .established) ∧ c = .established := by
  change ((id .citizen).or ((id .organization).or .negated)).and c = _ ↔ _
  rw [FactStatus.and_eq_established_iff]
  cases id .citizen <;> cases id .organization <;> simp [FactStatus.or]

@[legal_source] def art80p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_040", "2015-07-01", ⟨80, 0⟩, "2"⟩
  quotation := "因支持、协助国家安全工作，本人或者其近亲属的人身安全面临危险的，可以向公安机关、国家安全机关请求予以保护。公安机关、国家安全机关应当会同有关部门依法采取保护措施。"

/-- 危险可及本人或其近亲属，二者不要求同时遇险。 -/
@[legal_model, legal_non_action] inductive Person where
  | participant  -- 本人
  | relative  -- 近亲属
  deriving DecidableEq, Repr

@[legal_model] def persons : LegalModel (List Person) :=
  ⟨{ source := art80p2
     methods := [.literal]
     conclusion := "危险可及本人或其近亲属，二者不要求同时遇险。"
     scopeNote := "不移植其他法律的近亲属定义。" },
   [.participant, .relative]⟩

@[legal_model] def personsMapping : LegalModel.EnumerationMapping persons where
  entries := [("本人", [.participant]), ("近亲属", [.relative])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 两类机关均为明列请求对象，会同采取措施的有关部门不因此列为请求对象。 -/
@[legal_model, legal_non_action] inductive Authority where
  | police  -- 公安机关
  | security  -- 国家安全机关
  deriving DecidableEq, Repr

@[legal_model] def recipients : LegalModel (List Authority) :=
  ⟨{ source := art80p2
     methods := [.literal]
     conclusion := "两类机关均为明列请求对象，会同采取措施的有关部门不因此列为请求对象。"
     scopeNote := "不判断具体地域管辖或机关履职情况。" },
   [.police, .security]⟩

@[legal_model] def recipientsMapping : LegalModel.EnumerationMapping recipients where
  entries := [("公安机关", [.police]), ("国家安全机关", [.security])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 按受险人分别输入由该行为引起的人身危险，避免把一人的危险与另一人的因果关系拼接。 -/
@[legal_model] def request :
    LegalModel (FactStatus → (Person → FactStatus) → FactStatus) :=
  ⟨{ source := art80p2
     methods := [.literal, .systematic]
     supporting := [⟨art80p1, .relatedProvision, "同版第一款的支持、协助行为背景。"⟩]
     conclusion := "支持、协助行为与至少一类人的人身危险有因果联系即可请求保护。"
     scopeNote := "仅判断向明列机关请求的条件，不以已提出请求为机关履职的必要条件。"
     externalFacts := ["行为性质、自然人身份、亲属关系以及每类人因该行为面临的人身危险。"] },
   fun conduct danger =>
     conduct.and (persons.expected.foldr (fun p rest => (danger p).or rest) .negated)⟩

theorem request_iff (c : FactStatus) (d : Person → FactStatus) :
    request.expected c d = .established ↔ c = .established ∧
      (d .participant = .established ∨ d .relative = .established) := by
  change c.and ((d .participant).or ((d .relative).or .negated)) = _ ↔ _
  rw [FactStatus.and_eq_established_iff]
  cases d .participant <;> cases d .relative <;> simp [FactStatus.or]

/-- 本人确定无险时，近亲属危险待核与确定无险不能混同。 -/
theorem relative_controls (r : FactStatus) :
    request.expected .established (fun | .participant => .negated | .relative => r) = r := by
  cases r <;> decide

/-- 条件成立时的明列请求对象；待定时不能把名单解释成空集。 -/
@[legal_model] def requestTargets : LegalModel (FactStatus → Option (List Authority)) :=
  ⟨{ source := art80p2
     methods := [.literal]
     conclusion := "可以请求保护时列出两类机关，不要求同时向二者申请。"
     scopeNote := "参数是本款请求条件的核定结果，不判断机关采取何种措施。"
     assumptions := ["none 表示条件待定，空表表示本款未触发。"] },
   fun status => match status with
     | .established => some recipients.expected
     | .negated => some []
     | .undetermined => none⟩

theorem targets_iff (s : FactStatus) :
    (requestTargets.expected s = some [.police, .security] ↔ s = .established) ∧
    (requestTargets.expected s = some [] ↔ s = .negated) ∧
    (requestTargets.expected s = none ↔ s = .undetermined) := by
  cases s <;> decide

@[legal_source] def art81 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_040", "2015-07-01", ⟨81, 0⟩, "1"⟩
  quotation := "公民和组织因支持、协助国家安全工作导致财产损失的，按照国家有关规定给予补偿；造成人身伤害或者死亡的，按照国家有关规定给予抚恤优待。"

/-- 财产损失与人身伤害、死亡分属两个给付分支。 -/
@[legal_model, legal_non_action] inductive Harm where
  | property  -- 财产损失
  | injury  -- 人身伤害
  | death  -- 死亡
  deriving DecidableEq, Repr

@[legal_model] def harms : LegalModel (List Harm) :=
  ⟨{ source := art81
     methods := [.literal]
     conclusion := "财产损失与人身伤害、死亡分属两个给付分支。"
     scopeNote := "分别核定，未假设损害互斥。" },
   [.property, .injury, .death]⟩

@[legal_model] def harmsMapping : LegalModel.EnumerationMapping harms where
  entries := [("财产损失", [.property]), ("人身伤害", [.injury]), ("死亡", [.death])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 第一分量为补偿，第二分量为抚恤优待。每项损害事实均含与该行为的因果联系。 -/
@[legal_model] def benefits :
    LegalModel ((Actor → FactStatus) → FactStatus → (Harm → FactStatus) → FactStatus × FactStatus) :=
  ⟨{ source := art81
     methods := [.literal, .systematic]
     supporting := [⟨art80p1, .relatedProvision, "同版同一主体与行为范围，复用该判断，不要求另获保护决定。"⟩]
     conclusion := "分号两侧共用主体和行为要件，财损触发补偿，伤或亡触发抚恤优待，分别判断。"
     scopeNote := "只核定条文入口；具体受领人、标准及能否合并给付依国家有关规定另核。"
     externalFacts := ["主体身份、行为性质和各损害与该行为的因果关系。"] },
   fun id conduct loss =>
     let eligible := protectedConduct.expected id conduct
     (eligible.and (loss .property), eligible.and ((loss .injury).or (loss .death)))⟩

theorem compensation_iff (id : Actor → FactStatus) (c : FactStatus) (h : Harm → FactStatus) :
    (benefits.expected id c h).1 = .established ↔
      ((id .citizen = .established ∨ id .organization = .established) ∧ c = .established) ∧
        h .property = .established := by
  change (protectedConduct.expected id c).and (h .property) = _ ↔ _
  rw [FactStatus.and_eq_established_iff, protected_iff]

theorem relief_iff (id : Actor → FactStatus) (c : FactStatus) (h : Harm → FactStatus) :
    (benefits.expected id c h).2 = .established ↔
      ((id .citizen = .established ∨ id .organization = .established) ∧ c = .established) ∧
        (h .injury = .established ∨ h .death = .established) := by
  change (protectedConduct.expected id c).and ((h .injury).or (h .death)) = _ ↔ _
  rw [FactStatus.and_eq_established_iff, protected_iff]
  cases h .injury <;> cases h .death <;> simp [FactStatus.or]

/-- 主体和行为已核定时，财损的三种状态原样保留；
即使财损未明，人身分支仍取决于伤亡证据。 -/
theorem separate_branches (id : Actor → FactStatus) (c : FactStatus) (h : Harm → FactStatus)
    (qualified : protectedConduct.expected id c = .established) :
    benefits.expected id c h =
      (h .property, (h .injury).or (h .death)) := by
  change ((protectedConduct.expected id c).and _, (protectedConduct.expected id c).and _) = _
  rw [qualified]
  cases h .property <;> cases (h .injury).or (h .death) <;> rfl

/-- 行为性质确定不符时，任意损害均不足以单独触发本条。 -/
theorem unrelated_excluded (id : Actor → FactStatus) (h : Harm → FactStatus) :
    benefits.expected id .negated h = (.negated, .negated) := by
  have excluded : protectedConduct.expected id .negated = .negated := by
    change (actors.expected.foldr (fun a rest => (id a).or rest) FactStatus.negated).and
      .negated = .negated
    cases actors.expected.foldr (fun a rest => (id a).or rest) FactStatus.negated <;> rfl
  change ((protectedConduct.expected id .negated).and _,
    (protectedConduct.expected id .negated).and _) = _
  rw [excluded]
  rfl

/-- 一项待核不阻断另一项，死亡无需另证伤害。 -/
example : benefits.expected (fun | .citizen => .established | .organization => .negated)
    .established (fun | .property => .undetermined | .injury => .negated | .death => .established)
    = (.undetermined, .established) := by decide

example : benefits.expected (fun | .citizen => .established | .organization => .negated)
    .established (fun | .death => .negated | _ => .established)
    = (.established, .established) := by decide

example : requestTargets.expected (request.expected .negated (fun _ => .established)) =
    some [] := by decide

end CnLaw.Semantics.NationalSecurity
