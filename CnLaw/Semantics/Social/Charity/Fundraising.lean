import CnLaw.Kernel.Edition
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.NumericBounds

/-!
# 慈善法 · 定向募捐、合作公开募捐与互联网平台

cn_06_024，2023-12-29 修正，2024-09-05 施行。
https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=99528
分开核验申请的时间门槛、定向募捐的范围和方式、合作双方分工与线上渠道。
各项结论限于给定条款。不能由单项通过推定取得资格或整个活动合法。
-/
namespace CnLaw.Semantics.CharityFundraising
open CnLaw CnLaw.Organization CnLaw.Semantics.ComparisonConditions

inductive Revision where | v2023 deriving DecidableEq
@[legal_auxiliary "全国目录固定正文及本次修正版的施行起点，个案适用另查"]
def edition : Edition.Version :=
  ⟨"cn_06_024", "lexifina/china-law@8cfb75cf/法律/慈善法",
   "567dcc395e59dcbc4db0b4ee76f979d691b7f807b50e3d22fe398f7c1855d61a", 20240905, none⟩

@[legal_edition_family] def family : Edition.Family Revision :=
  let r : Edition.Reference := ⟨edition.instrument, "2023-12-29"⟩
  ⟨r.instrument, [(.v2023, ⟨r, "中华人民共和国慈善法"⟩)], by decide, by decide,
   by decide, by decide, [(.v2023, ⟨r, edition⟩)]⟩

@[legal_auxiliary "三值否定的逻辑等价式"]
private theorem negative (s : FactStatus) :
    s.not = .established ↔ s = .negated := by cases s <;> decide

/-! ## 登记当日与登记满一年 -/

@[legal_source] def art22p1 : LawSource.SourceText where
  provision := .fromFamily family .v2023 22 "1"
  quotation := "慈善组织开展公开募捐，应当取得公开募捐资格。依法登记满一年的慈善组织，可以向办理其登记的民政部门申请公开募捐资格。民政部门应当自受理申请之日起二十日内作出决定。慈善组织符合内部治理结构健全、运作规范的条件的，发给公开募捐资格证书；不符合条件的，不发给公开募捐资格证书并书面说明理由。"

@[legal_source] def art29p1 : LawSource.SourceText where
  provision := .fromFamily family .v2023 29 "1"
  quotation := "慈善组织自登记之日起可以开展定向募捐。"

@[legal_model] structure Timing where
  targeted : FactStatus
  applyForPublic : FactStatus
  deriving DecidableEq

/-- 截至同一核验日。登记已核实但完整周年数缺证时，仍可判断定向起点。 -/
@[legal_model] def timing : LegalModel (FactStatus → Option Nat → Timing) :=
  ⟨{ source := art22p1
     supporting := [⟨art29p1, .relatedProvision, "定向募捐自登记之日起即可开展。"⟩]
     methods := [.literal, .systematic]
     conclusion := "定向募捐的时间条件是已登记，向登记民政部门申请公募资格还须依法登记满一年。"
     scopeNote := "仅对慈善组织核验本法第22条第1款申请和第29条第1款定向募捐的时间条件，不判断发证。"
     assumptions := ["完整周年数按日历核定，不以固定日数近似。未确认已登记时不填周年数。"]
     externalFacts := ["截至核验日是否已依法登记、自登记以来已经届满的周年数。"] },
   fun registered years =>
     let duration := match years with
       | none => FactStatus.undetermined
       | some y => FactStatus.ofBool
           (Bound.holds ⟨.ge, 1, .count, ⟨"慈善组织", "依法登记已满周年数"⟩⟩ y)
     ⟨registered, registered.and duration⟩⟩

theorem application_iff (r : FactStatus) (years : Option Nat) :
    (timing.expected r years).applyForPublic = .established ↔
      r = .established ∧ ∃ y, years = some y ∧ 1 ≤ y := by
  cases years with
  | none => simp [timing, FactStatus.and_eq_established_iff]
  | some y => cases y <;> simp [timing, FactStatus.and_eq_established_iff,
      FactStatus.ofBool, Bound.holds]

theorem before_anniversary (y : Option Nat) (h : y = none ∨ y = some 0) :
    (timing.expected .established y).targeted = .established ∧
    (timing.expected .established y).applyForPublic =
      if y = none then .undetermined else .negated := by
  rcases h with rfl | rfl <;> decide

example : timing.expected .established (some 1) = ⟨.established, .established⟩ ∧
    timing.expected .negated none = ⟨.negated, .negated⟩ := by decide

/-! ## 特定对象与公开募捐方式是两道独立检查 -/

@[legal_source] def art29p2 : LawSource.SourceText where
  provision := .fromFamily family .v2023 29 "2"
  quotation := "慈善组织开展定向募捐，应当在发起人、理事会成员和会员等特定对象的范围内进行，并向募捐对象说明募捐目的、募得款物用途等事项。"

@[legal_source] def art23p1 : LawSource.SourceText where
  provision := .fromFamily family .v2023 23 "1"
  quotation := "开展公开募捐，可以采取下列方式：\n（一）在公共场所设置募捐箱；\n（二）举办面向社会公众的义演、义赛、义卖、义展、义拍、慈善晚会等；\n（三）通过广播、电视、报刊、互联网等媒体发布募捐信息；\n（四）其他公开募捐方式。"

@[legal_source] def art30p1 : LawSource.SourceText where
  provision := .fromFamily family .v2023 30 "1"
  quotation := "开展定向募捐，不得采取或者变相采取本法第二十三条规定的方式。"

/-- 面向特定对象的拟议活动。范围和说明中的“等”均不作封闭列举。
直接或变相采用第23条方式须按行为实质认定，包括第1款第4项的开放范围。 -/
@[legal_model] structure Targeted where
  registered : FactStatus
  withinGroup : FactStatus
  purposeExplained : FactStatus
  useExplained : FactStatus
  otherRequiredDisclosuresMet : FactStatus
  publicMethod : FactStatus
  disguisedPublicMethod : FactStatus

@[legal_model] def targetedCheck : LegalModel (Targeted → FactStatus) :=
  ⟨{ source := art30p1
     supporting := [⟨art29p1, .relatedProvision, "定向的起点。"⟩,
       ⟨art29p2, .relatedProvision, "限定对象，向其说明相关事项。"⟩,
       ⟨art23p1, .relatedProvision, "第30条转引的公开募捐方式。"⟩]
     methods := [.literal, .systematic]
     conclusion := "定向募捐须已登记、限于特定对象、作出规定说明，且未直接或变相采取公开募捐方式。"
     scopeNote := "仅核验第29、30条，不从活动名称推断其性质，不适用第22条的申请年限。"
     externalFacts := ["登记、对象范围、向募捐对象说明目的与用途、其余必要说明是否完成、方式及其变相性。"] },
   fun t => FactStatus.all [t.registered, t.withinGroup, t.purposeExplained, t.useExplained,
     t.otherRequiredDisclosuresMet, (t.publicMethod.or t.disguisedPublicMethod).not]⟩

theorem targeted_iff (t : Targeted) :
    targetedCheck.expected t = .established ↔
      t.registered = .established ∧ t.withinGroup = .established ∧
      t.purposeExplained = .established ∧ t.useExplained = .established ∧
      t.otherRequiredDisclosuresMet = .established ∧
      t.publicMethod = .negated ∧ t.disguisedPublicMethod = .negated := by
  simp [targetedCheck, FactStatus.all, FactStatus.and_eq_established_iff,
    negative, FactStatus.or_eq_negated_iff]

/-- 对象和说明均无问题时，仅凭未直接使用公开方式，尚不能排除变相采用。 -/
theorem disguised_method (d : FactStatus) :
    targetedCheck.expected ⟨.established, .established, .established, .established,
      .established, .negated, d⟩ = d.not := by cases d <;> decide

/-! ## 无公募资格一方与具备资格的慈善组织合作 -/

@[legal_source] def art26p1 : LawSource.SourceText where
  provision := .fromFamily family .v2023 26 "1"
  quotation := "不具有公开募捐资格的组织或者个人基于慈善目的，可以与具有公开募捐资格的慈善组织合作，由该慈善组织开展公开募捐，合作方不得以任何形式自行开展公开募捐。具有公开募捐资格的慈善组织应当对合作方进行评估，依法签订书面协议，在募捐方案中载明合作方的相关信息，并对合作方的相关行为进行指导和监督。"

@[legal_source] def art26p2 : LawSource.SourceText where
  provision := .fromFamily family .v2023 26 "2"
  quotation := "具有公开募捐资格的慈善组织负责对合作募得的款物进行管理和会计核算，将全部收支纳入其账户。"

/-- 同一次公开募捐，host 为慈善组织，partner 为拟与其合作的组织或个人。 -/
@[legal_model] structure Cooperation where
  charitablePurpose : FactStatus
  partnerQualified : FactStatus
  hostQualified : FactStatus
  hostConducts : FactStatus
  partnerConductsOnOwn : FactStatus
  assessed : FactStatus
  lawfulWrittenAgreement : FactStatus
  partnerInPlan : FactStatus
  guided : FactStatus
  supervised : FactStatus
  managed : FactStatus
  accounted : FactStatus
  allFlowsInHostAccount : FactStatus

@[legal_model] structure Checks where
  parties : FactStatus
  conduct : FactStatus
  oversight : FactStatus
  assets : FactStatus
  deriving DecidableEq

@[legal_model] def cooperation : LegalModel (Cooperation → Checks) :=
  ⟨{ source := art26p1
     supporting := [⟨art22p1, .relatedProvision, "检查慈善组织实际取得公募资格。"⟩,
       ⟨art26p2, .relatedProvision, "就合作募得款物核对管理、会计核算和账户。"⟩]
     methods := [.literal, .systematic]
     conclusion := "主体和目的、由谁开展、合作方评估及监督、款物管理分别核对，合作不授予合作方独立公募权。"
     scopeNote := "各项为第26条路径下的独立事实组合，主体不符时不从其他项目推导任何一方违法。"
     externalFacts := ["目的和双方资格、实际开展者、评估、协议、方案载明信息、指导与监督、款物管理、核算、全部收支入账。"] },
   fun c => ⟨FactStatus.all [c.charitablePurpose, c.partnerQualified.not, c.hostQualified],
     c.hostConducts.and c.partnerConductsOnOwn.not,
     FactStatus.all [c.assessed, c.lawfulWrittenAgreement, c.partnerInPlan, c.guided, c.supervised],
     FactStatus.all [c.managed, c.accounted, c.allFlowsInHostAccount]⟩⟩

theorem parties_iff (c : Cooperation) :
    (cooperation.expected c).parties = .established ↔
      c.charitablePurpose = .established ∧ c.partnerQualified = .negated ∧
      c.hostQualified = .established := by
  simp [cooperation, FactStatus.all, FactStatus.and_eq_established_iff, negative]

theorem conduct_iff (c : Cooperation) :
    (cooperation.expected c).conduct = .established ↔
      c.hostConducts = .established ∧ c.partnerConductsOnOwn = .negated := by
  simp [cooperation, FactStatus.and_eq_established_iff, negative]

theorem oversight_iff (c : Cooperation) :
    (cooperation.expected c).oversight = .established ↔
      c.assessed = .established ∧ c.lawfulWrittenAgreement = .established ∧
      c.partnerInPlan = .established ∧ c.guided = .established ∧ c.supervised = .established := by
  simp [cooperation, FactStatus.all, FactStatus.and_eq_established_iff]

theorem assets_iff (c : Cooperation) :
    (cooperation.expected c).assets = .established ↔
      c.managed = .established ∧ c.accounted = .established ∧
      c.allFlowsInHostAccount = .established := by
  simp [cooperation, FactStatus.all, FactStatus.and_eq_established_iff]

/-! ## 合作活动通过互联网公募 -/

@[legal_source] def art27p1 : LawSource.SourceText where
  provision := .fromFamily family .v2023 27 "1"
  quotation := "慈善组织通过互联网开展公开募捐的，应当在国务院民政部门指定的互联网公开募捐服务平台进行，并可以同时在其网站进行。"

/-- 渠道门槛和同时在自有网站开展的事实分列。 -/
@[legal_model] structure OnlineCheck where
  cooperationAndPlatform : FactStatus
  concurrentWebsite : FactStatus
  deriving DecidableEq

@[legal_model] def online : LegalModel (Cooperation → FactStatus → FactStatus → OnlineCheck) :=
  ⟨{ source := art27p1
     supporting := [⟨art26p1, .relatedProvision, "合作各方和行为要求。"⟩,
       ⟨art26p2, .relatedProvision, "合作所得款物要求。"⟩]
     methods := [.literal, .systematic]
     conclusion := "合作互联网公募须分别通过第26条各项及指定平台要求。另查是否在指定平台和该慈善组织网站同时开展。"
     scopeNote := "第二项只描述渠道并用，缺少同步自有网站不妨碍第一项。未判断其他渠道、平台自身义务或处罚。"
     externalFacts := ["同一核验时段，本次互联网公募是否分别在国务院民政部门指定的服务平台、该慈善组织网站开展。"] },
   fun c platform site =>
     let v := cooperation.expected c
     ⟨FactStatus.all [platform, v.parties, v.conduct, v.oversight, v.assets], platform.and site⟩⟩

theorem online_iff (c : Cooperation) (p w : FactStatus) :
    (online.expected c p w).cooperationAndPlatform = .established ↔
      p = .established ∧ cooperation.expected c =
        ⟨.established, .established, .established, .established⟩ := by
  simp only [online]
  cases cooperation.expected c
  simp [FactStatus.all, FactStatus.and_eq_established_iff]

theorem platform_absent (c : Cooperation) (w : FactStatus) :
    online.expected c .negated w = ⟨.negated, .negated⟩ := by rfl

theorem website_optional (c : Cooperation) (w : FactStatus)
    (h : cooperation.expected c = ⟨.established, .established, .established, .established⟩) :
    online.expected c .established w = ⟨.established, w⟩ := by
  cases w <;> simp [online, h, FactStatus.all, FactStatus.and]

/-- 有指定平台也不能取代分工要求。合作方自行开展公募足以排除此路径。 -/
theorem independent_partner (c : Cooperation) (p w : FactStatus)
    (h : c.partnerConductsOnOwn = .established) :
    (online.expected c p w).cooperationAndPlatform = .negated := by
  have block (a b x : FactStatus) :
      a.and (b.and (FactStatus.negated.and x)) = .negated := by
    cases a <;> cases b <;> rfl
  have hc : (cooperation.expected c).conduct = .negated := by
    cases ha : c.hostConducts <;> simp [cooperation, h, ha, FactStatus.not, FactStatus.and]
  simp only [online, FactStatus.all, hc, block]

example :
    let c : Cooperation := ⟨.established, .negated, .established, .established, .negated,
      .established, .established, .established, .established, .established,
      .established, .established, .established⟩
    let check := fun x => (online.expected x .established .negated).cooperationAndPlatform
    check c = .established ∧
    check { c with allFlowsInHostAccount := .undetermined } = .undetermined ∧
    check { c with partnerInPlan := .negated } = .negated ∧
    check { c with partnerConductsOnOwn := .established } = .negated ∧
    (online.expected c .negated .established).cooperationAndPlatform = .negated := by decide

end CnLaw.Semantics.CharityFundraising
