import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国城市房地产管理法》商品房预售条件与违法预售责任

2019-08-26 第三次修正，修改决定自 2020-01-01 施行。先查第45条第1款四项，
再分开核对第2、3款的履行与第68条的行政处理。金额均为人民币分。
正文 https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/zfjcs/art/2023/art_4f2801aad61c4e44b2d65ac46811b29f.html
修改决定 https://fgs.moa.gov.cn/flfg/201908/t20190828_6323306.htm
-/

namespace CnLaw.Semantics.Administrative.UrbanRealEstate.Presale
open CnLaw CnLaw.Organization

@[legal_source] def conditionsText : LawSource.SourceText where
  provision := ⟨.registered "cn_04_021", "2020-01-01", ⟨45, 0⟩, "1"⟩
  quotation := "商品房预售，应当符合下列条件：\n（一）已交付全部土地使用权出让金，取得土地使用权证书；\n（二）持有建设工程规划许可证；\n（三）按提供预售的商品房计算，投入开发建设的资金达到工程建设总投资的百分之二十五以上，并已经确定施工进度和竣工交付日期；\n（四）向县级以上人民政府房产管理部门办理预售登记，取得商品房预售许可证明。"

/-- 第三项。两数须按同一预售范围核定。分母为零时比例无定义。 -/
@[legal_model] def investment : Option (Nat × Nat) → FactStatus
  | none | some (_, 0) => .undetermined
  | some (paid, n + 1) => if n + 1 ≤ 4 * paid then .established else .negated

@[legal_model] structure Facts where
  premiumPaidInFull : FactStatus
  landUseCertificate : FactStatus
  planningPermit : FactStatus
  investedAndTotalFen : Option (Nat × Nat)
  progressFixed : FactStatus
  completionDeliveryDateFixed : FactStatus
  registeredWithHousingAuthority : FactStatus
  presalePermit : FactStatus

@[legal_model] def eligible (f : Facts) : FactStatus :=
  FactStatus.all [f.premiumPaidInFull, f.landUseCertificate, f.planningPermit,
    investment f.investedAndTotalFen, f.progressFixed, f.completionDeliveryDateFixed,
    f.registeredWithHousingAuthority, f.presalePermit]

@[legal_model] def conditionsBinding := LegalModel.mk
  { source := conditionsText
    methods := [.literal]
    conclusion := "四项累积。第三项含恰好四分之一，施工进度和竣工交付日期均须确定。第四项分别查向县级以上人民政府房产管理部门登记和取得许可证明。"
    scopeNote := "限本款商品房预售条件，不推定已实施预售、许可申请必获批准或合同效力。"
    assumptions := ["同口径非负整数分交叉相乘。金额缺证或总额为零时比例未定，其他已否定条件仍排除符合。"]
    externalFacts := ["出让金交付、各证照、登记机关及手续、施工进度与竣工交付日期的确定情况、按提供预售的商品房核定的投入和工程建设总投资。"] }
  (investment, eligible)

theorem investment_iff (p t : Nat) :
    investment (some (p, t)) = .established ↔ 0 < t ∧ t ≤ 4 * p := by
  cases t with
  | zero => simp [investment]
  | succ n => simp [investment]

theorem investment_shortfall_iff (p t : Nat) :
    investment (some (p, t)) = .negated ↔ 4 * p < t := by
  cases t with
  | zero => simp [investment]
  | succ n => by_cases h : n + 1 ≤ 4 * p <;> simp [investment, h] <;> omega

theorem investment_unknown_iff (a : Option (Nat × Nat)) :
    investment a = .undetermined ↔ a = none ∨ ∃ p, a = some (p, 0) := by
  rcases a with _ | ⟨p, _ | n⟩
  · simp [investment]
  · simp [investment]
  · by_cases h : n + 1 ≤ 4 * p <;> simp [investment, h]

/-- 任意投入的最大可满足总额再加一分即不足，含零投入。 -/
theorem one_fen_over_budget (p : Nat) :
    investment (some (p, 4 * p + 1)) = .negated := by
  simp [investment]

theorem eligible_iff (f : Facts) :
    eligible f = .established ↔
      f.premiumPaidInFull = .established ∧ f.landUseCertificate = .established ∧
      f.planningPermit = .established ∧ investment f.investedAndTotalFen = .established ∧
      f.progressFixed = .established ∧ f.completionDeliveryDateFixed = .established ∧
      f.registeredWithHousingAuthority = .established ∧ f.presalePermit = .established := by
  simp [eligible, FactStatus.all, FactStatus.and_eq_established_iff]

/-! ## 合同备案与款项用途，按各自义务已发生的场景核对。 -/

@[legal_source] def filingText : LawSource.SourceText where
  provision := ⟨.registered "cn_04_021", "2020-01-01", ⟨45, 0⟩, "2"⟩
  quotation := "商品房预售人应当按照国家有关规定将预售合同报县级以上人民政府房产管理部门和土地管理部门登记备案。"

@[legal_source] def proceedsText : LawSource.SourceText where
  provision := ⟨.registered "cn_04_021", "2020-01-01", ⟨45, 0⟩, "3"⟩
  quotation := "商品房预售所得款项，必须用于有关的工程建设。"

/-- 分别返回合同备案、所得款项用途的核对结果。 -/
@[legal_model] def performance (housing land relatedConstruction : FactStatus) :
    FactStatus × FactStatus :=
  (housing.and land, relatedConstruction)

@[legal_model] def performanceBinding := LegalModel.mk
  { source := filingText
    supporting := [⟨proceedsText, .relatedProvision, "同条第三款另限预售所得款项的用途。"⟩]
    methods := [.literal, .systematic]
    conclusion := "预售人须按国家有关规定向县级以上人民政府房产管理部门和土地管理部门报合同登记备案，所得款项须用于有关工程建设。"
    scopeNote := "逐项查履行，不要求跑两个窗口，不确定备案期限或合同效力。"
    externalFacts := ["两部门各自备案要求是否满足，所得款项是否用于有关工程建设。"] }
  performance

theorem filing_iff (h l u : FactStatus) :
    (performance h l u).1 = .established ↔ h = .established ∧ l = .established :=
  FactStatus.and_eq_established_iff h l

/-! ## 第68条仅转致第45条第1款。 -/

@[legal_source] def liabilityText : LawSource.SourceText where
  provision := ⟨.registered "cn_04_021", "2020-01-01", ⟨68, 0⟩, "1"⟩
  quotation := "违反本法第四十五条第一款的规定预售商品房的，由县级以上人民政府房产管理部门责令停止预售活动，没收违法所得，可以并处罚款。"

/-- 各字段表示相应义务或裁量权限的触发状态，均由县级以上人民政府房产管理部门行使。 -/
@[legal_model] structure Measures where
  mustOrderStop : FactStatus
  mustConfiscateUnlawfulGains : FactStatus
  mayAddFine : FactStatus

@[legal_model] def enforcement (sold : FactStatus) (f : Facts) : Measures :=
  let violation := sold.and (eligible f).not
  ⟨violation, violation, violation⟩

@[legal_model] def liabilityBinding := LegalModel.mk
  { source := liabilityText
    supporting := [⟨conditionsText, .relatedProvision, "第68条明确转致的全部预售条件。"⟩]
    methods := [.literal, .systematic]
    conclusion := "实际预售且第一款条件不符时，县级以上人民政府房产管理部门应责令停止预售活动、没收违法所得，可以并处罚款。"
    scopeNote := "仅判断本条法定处理的触发，不推定存在违法所得、罚款必处、具体金额或其他责任。"
    externalFacts := ["是否实际预售及当时各条件的证据。"] }
  enforcement

private theorem failed_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

private theorem not_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

theorem enforcement_iff (s : FactStatus) (f : Facts) :
    enforcement s f = ⟨.established, .established, .established⟩ ↔
      s = .established ∧
      (f.premiumPaidInFull = .negated ∨ f.landUseCertificate = .negated ∨
       f.planningPermit = .negated ∨ investment f.investedAndTotalFen = .negated ∨
       f.progressFixed = .negated ∨ f.completionDeliveryDateFixed = .negated ∨
       f.registeredWithHousingAuthority = .negated ∨ f.presalePermit = .negated) := by
  simp [enforcement, FactStatus.and_eq_established_iff, not_established_iff,
    eligible, FactStatus.all, failed_iff]

theorem no_presale (f : Facts) :
    enforcement .negated f = ⟨.negated, .negated, .negated⟩ := by
  simp [enforcement, FactStatus.and]

theorem separate_duties (f : Facts) (ok : eligible f = .established) (u : FactStatus) :
    performance .established .negated u = (.negated, u) ∧
    enforcement .established f = ⟨.negated, .negated, .negated⟩ := by
  simp [performance, enforcement, ok, FactStatus.and, FactStatus.not]

/-- 合成对照，其他事实均已核实。 -/
@[legal_auxiliary "仅为下列临界算例提供合成输入，不作法定推定"] private def sample
    (p t : Nat) (permit : FactStatus) : Facts :=
  ⟨.established, .established, .established, some (p, t),
   .established, .established, .established, permit⟩

theorem presale_boundary :
    eligible (sample 24 100 .established) = .negated ∧
    eligible (sample 25 100 .established) = .established ∧
    eligible (sample 26 100 .established) = .established ∧
    eligible (sample 1 5 .established) = .negated ∧
    eligible (sample 1 4 .established) = .established := by decide

theorem permit_and_unknown :
    enforcement .established (sample 25 100 .negated) = ⟨.established, .established, .established⟩ ∧
    enforcement .established (sample 25 100 .undetermined) = ⟨.undetermined, .undetermined, .undetermined⟩ ∧
    enforcement .established (sample 0 0 .established) = ⟨.undetermined, .undetermined, .undetermined⟩ ∧
    enforcement .established (sample 24 100 .undetermined) = ⟨.established, .established, .established⟩ := by exact ⟨rfl, rfl, rfl, rfl⟩

end CnLaw.Semantics.Administrative.UrbanRealEstate.Presale
