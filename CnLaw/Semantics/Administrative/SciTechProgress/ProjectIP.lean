import CnLaw.Kernel.Edition
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国科学技术进步法 · 财政性资金设立的科学技术计划项目知识产权

2021-12-24 第二次修订并公布，依第117条自 2022-01-01 施行。
科技部公布文本 https://www.most.gov.cn/xxgk/xinxifenlei/fdzdgknr/fgzc/flfg/202201/t20220118_179043.html

第32条第2、3款：国家无偿实施的两个依据。第34条：境外交易的审批与机构分流。
按一项知识产权、一次交易判断。未核实保留未定，否定仅排除相应条款路径。
-/

namespace CnLaw.Semantics.SciTechProgress
open CnLaw CnLaw.Organization
inductive Revision where | v2021 deriving DecidableEq
@[legal_auxiliary "镜像正文标识与施行窗口元数据，供 Edition.lookup 选版"] def edition2021 : Edition.Version :=
  ⟨"cn_04_019", "lexifina/china-law@8cfb75cf/法律/科学技术进步法",
   "717351ab69114515625fd442fa41e585c9b13fc7603d4c2939feab3781841aa6", 20220101, none⟩
@[legal_edition_family] def family : Edition.Family Revision :=
  let ref : Edition.Reference := ⟨edition2021.instrument, "2021-12-24"⟩
  ⟨ref.instrument, [(.v2021, ⟨ref, "中华人民共和国科学技术进步法"⟩)], by decide, by decide,
   by decide, by decide, [(.v2021, ⟨ref, edition2021⟩)]⟩
example : Edition.lookup [edition2021] "cn_04_019" 20211231 = .outsideRecordedPeriods ∧
    Edition.lookup [edition2021] "cn_04_019" 20220101 = .unique edition2021 := by decide

/-! ## 第32条：国家无偿实施 -/

@[legal_source] def art32p1 : LawSource.SourceText where
  provision := .fromFamily family .v2021 32 "1"
  quotation := "利用财政性资金设立的科学技术计划项目所形成的科技成果，在不损害国家安全、国家利益和重大社会公共利益的前提下，授权项目承担者依法取得相关知识产权，项目承担者可以依法自行投资实施转化、向他人转让、联合他人共同实施转化、许可他人使用或者作价投资等。"

@[legal_source] def art32p2 : LawSource.SourceText where
  provision := .fromFamily family .v2021 32 "2"
  quotation := "项目承担者应当依法实施前款规定的知识产权，同时采取保护措施，并就实施和保护情况向项目管理机构提交年度报告；在合理期限内没有实施且无正当理由的，国家可以无偿实施，也可以许可他人有偿实施或者无偿实施。"

/-- 未实施须就合理期限整体核定。期限尚未查明时不能仅凭目前未实施认定。 -/
@[legal_model] def inactivity (covered unusedWithinReasonableTime justified : FactStatus) :=
  covered.and (unusedWithinReasonableTime.and justified.not)

@[legal_model] def inactivityModel : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art32p2
     methods := [.literal, .systematic]
     conclusion := "且要求未实施和无正当理由同时具备。单独未报告或未保护不能替代这两个条件。"
     scopeNote := "只判断第二款后段国家可以无偿实施的依据，不决定是否实际行使。"
     supporting := [⟨art32p1, .relatedProvision, "前款规定的项目成果知识产权范围。"⟩]
     externalFacts := ["第一款客体归属、合理期限内未实施事实、有无正当理由分别核定。"] },
   inactivity⟩

theorem inactivity_iff (c u j : FactStatus) :
    inactivityModel.expected c u j = .established ↔
      c = .established ∧ u = .established ∧ j = .negated := by
  cases j <;> simp [inactivityModel, inactivity, FactStatus.and_eq_established_iff, FactStatus.not]

@[legal_source] def art32p3 : LawSource.SourceText where
  provision := .fromFamily family .v2021 32 "3"
  quotation := "项目承担者依法取得的本条第一款规定的知识产权，为了国家安全、国家利益和重大社会公共利益的需要，国家可以无偿实施，也可以许可他人有偿实施或者无偿实施。"

/-- 两款共同指向第一款客体。第三款另查项目承担者依法取得及法定需要。 -/
@[legal_model] def stateUse (covered unused justified acquired need : FactStatus) :=
  (inactivity covered unused justified).or (covered.and (acquired.and need))

@[legal_model] def stateUseModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art32p3
     methods := [.literal, .systematic]
     conclusion := "第三款单独回指第一款，不以第二款的闲置为条件。任一路径成立即可支持国家无偿实施。"
     scopeNote := "仅国家自身无偿实施，不推及许可他人的具体安排。"
     supporting := [⟨art32p1, .relatedProvision, "两款共同的客体范围。"⟩,
                    ⟨art32p2, .relatedProvision, "未实施且无正当理由的独立依据。"⟩]
     externalFacts := ["第一款客体、期限内未实施、正当理由、承担者依法取得及第三款需要整体由外部核定。"] },
   stateUse⟩

theorem state_use_iff (c u j a n : FactStatus) :
    stateUseModel.expected c u j a n = .established ↔
      c = .established ∧ ((u = .established ∧ j = .negated) ∨
        (a = .established ∧ n = .established)) := by
  have hor (x y : FactStatus) : x.or y = .established ↔
      x = .established ∨ y = .established := by cases x <;> cases y <;> decide
  change (inactivityModel.expected c u j).or (c.and (a.and n)) = _ ↔ _
  rw [hor, inactivity_iff, FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff,
      and_or_left]

/-- 即使正当理由成立，也只能排除第二款路径。 -/
theorem justified_use (c u a n : FactStatus) :
    stateUseModel.expected c u .established a n = c.and (a.and n) := by
  cases c <;> cases u <;> cases a <;> cases n <;> decide

open FactStatus in
example :
    inactivityModel.expected established established negated = established ∧
    inactivityModel.expected established established undetermined = undetermined ∧
    stateUseModel.expected established negated negated established established = established ∧
    stateUseModel.expected established negated negated established negated = negated := by decide

/-! ## 第34条：审批范围和批准机构 -/

@[legal_source] def art34p1 : LawSource.SourceText where
  provision := .fromFamily family .v2021 34 "1"
  quotation := "国家鼓励利用财政性资金设立的科学技术计划项目所形成的知识产权首先在境内使用。"

@[legal_source] def art34p2 : LawSource.SourceText where
  provision := .fromFamily family .v2021 34 "2"
  quotation := "前款规定的知识产权向境外的组织或者个人转让，或者许可境外的组织或者个人独占实施的，应当经项目管理机构批准；法律、行政法规对批准机构另有规定的，依照其规定。"

/-- 境外相对方主体类型。 -/
@[legal_model, legal_non_action] inductive Recipient where
  | organization | individual
  deriving DecidableEq

/-- 按相对方拟取得的权利区分审批条件：受让权利本身，或仅取得独占实施权。 -/
@[legal_model, legal_non_action] inductive Interest where
  | title | exclusiveRight
  deriving DecidableEq

@[legal_model] def coveredRelations : LegalModel (List (Recipient × Interest)) :=
  ⟨{ source := art34p2
     methods := [.literal]
     conclusion := "转让与独占实施许可均包括境外组织和境外个人，独占限定许可分支。"
     scopeNote := "仅列本款境外相对方与拟取得权益的配对，不认定权利已经移转。" },
   [(.organization, .title), (.individual, .title),
    (.organization, .exclusiveRight), (.individual, .exclusiveRight)]⟩

@[legal_model] def relationsMapping : LegalModel.EnumerationMapping coveredRelations :=
  { entries := [("向境外的组织或者个人转让", [(.organization, .title), (.individual, .title)]),
                ("许可境外的组织或者个人独占实施", [(.organization, .exclusiveRight), (.individual, .exclusiveRight)])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 对一名组织或个人逐笔判断。许可与独占性分开核定，转让不检查独占性。 -/
@[legal_model] def approval (r : Recipient) (projectIP overseas transfer licence exclusive : FactStatus) :=
  let listed (i : Interest) := FactStatus.ofBool (decide ((r, i) ∈ coveredRelations.expected))
  let title := (listed .title).and transfer
  let right := (listed .exclusiveRight).and (licence.and exclusive)
  projectIP.and (overseas.and (title.or right))

@[legal_model] def approvalModel :
    LegalModel (Recipient → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art34p2
     methods := [.literal, .systematic]
     conclusion := "第一款的境内首用是鼓励。第二款回指知识产权范围，未把是否已经境内使用列为审批条件。"
     scopeNote := "仅判断本款须经批准的情形，不判断交易效力、批准结果或其他出境管制。"
     supporting := [⟨art34p1, .relatedProvision, "财政性资金设立的科学技术计划项目所形成的知识产权。"⟩]
     assumptions := ["一笔交易中的相对方按组织或个人核验，境外属性另行判断。"]
     externalFacts := ["项目及权利来源、相对方及其境外属性、转让、许可及独占性。"] },
   approval⟩

theorem approval_iff (r : Recipient) (p o t l e : FactStatus) :
    approvalModel.expected r p o t l e = .established ↔
      p = .established ∧ o = .established ∧
        (t = .established ∨ (l = .established ∧ e = .established)) := by
  simp only [approvalModel, approval, FactStatus.and_eq_established_iff]
  apply and_congr_right'
  apply and_congr_right'
  cases r <;> cases t <;> cases l <;> cases e <;> decide

/-- 排除审批须有范围外事实，或转让与独占实施许可两项均被排除。 -/
theorem approval_excluded_iff (r : Recipient) (p o t l e : FactStatus) :
    approvalModel.expected r p o t l e = .negated ↔
      p = .negated ∨ o = .negated ∨
        (t = .negated ∧ (l = .negated ∨ e = .negated)) := by
  have hand (x y : FactStatus) : x.and y = .negated ↔
      x = .negated ∨ y = .negated := by cases x <;> cases y <;> decide
  simp only [approvalModel, approval, hand, FactStatus.or_eq_negated_iff]
  cases r <;> simp [coveredRelations, FactStatus.ofBool]

/-- 无转让且确属许可时，独占性未定不能径行免批。 -/
theorem licence_boundary (r : Recipient) (e : FactStatus) :
    approvalModel.expected r .established .established .negated .established e = e := by
  cases r <;> cases e <;> decide

/-- 第一分量为适用项目管理机构默认规则，第二分量为依特别规定确定机构。
即使两条规则指向同一现实机构，依据也须区分。 -/
@[legal_model] def authority (trigger special : FactStatus) :=
  (trigger.and special.not, trigger.and special)

@[legal_model] def authorityModel : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := art34p2
     methods := [.literal]
     conclusion := "另有规定改变确定批准机构的依据，不免除审批。未查明有无特别规定时不能径用默认规则。"
     scopeNote := "只分流审批依据，不指定特别规定中的实际机构。"
     externalFacts := ["本款审批条件的核定结果、法律或行政法规是否对批准机构另有适用规定。"] },
   authority⟩

/-- 两条依据互斥。审批义务成立时，仅在特别规定状态已明时能选定一条依据。 -/
theorem authority_paths (t s : FactStatus) :
    (authorityModel.expected t s = (.established, .negated) ↔
      t = .established ∧ s = .negated) ∧
    (authorityModel.expected t s = (.negated, .established) ↔
      t = .established ∧ s = .established) ∧
    authorityModel.expected t s ≠ (.established, .established) := by
  cases t <;> cases s <;> decide

/-- 已知境外转让即须审批。特别规定未明时，两条机构依据均未定，与许可事实无关。 -/
theorem authority_pending (r : Recipient) (l e : FactStatus) :
    let required := approvalModel.expected r .established .established .established l e
    required = .established ∧
      authorityModel.expected required .undetermined = (.undetermined, .undetermined) := by
  cases r <;> cases l <;> cases e <;> decide

open FactStatus in
example :
    let transfer := approvalModel.expected .individual established established established negated negated
    authorityModel.expected transfer negated = (established, negated) ∧
    authorityModel.expected transfer established = (negated, established) ∧
    approvalModel.expected .organization established negated established negated negated = negated ∧
    approvalModel.expected .organization established established negated established negated = negated ∧
    approvalModel.expected .organization established established negated established established = established := by
  decide

end CnLaw.Semantics.SciTechProgress
