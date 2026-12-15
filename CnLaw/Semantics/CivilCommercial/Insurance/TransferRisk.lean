import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.NumericBounds

/-!
# 财产保险的转让通知、危险增加和事故免责

《中华人民共和国保险法》2015 年 4 月 24 日第三次修正并施行。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_4c715a53f3d4402c89f62ae77809f638.html

第49条第1、2、4款及第52条第2款分别审查通知和事故免责。
第50条对两类合同的解约限制接入第49条第3款和第52条第1款。
同一保单、同一危险变化和一次事故分别核对，不合并两条免责事由。
-/

namespace CnLaw.Semantics.Insurance.TransferRisk
open CnLaw CnLaw.Organization CnLaw.Semantics.ComparisonConditions

/-! ## 第49条 受让人承继与转让通知 -/

@[legal_source] def successionText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 49, "1"⟩
  quotation := "保险标的转让的，保险标的的受让人承继被保险人的权利和义务。"

@[legal_source] def noticeText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 49, "2"⟩
  quotation := "保险标的转让的，被保险人或者受让人应当及时通知保险人，但货物运输保险合同和另有约定的合同除外。"

/-- 两种通知均指依法及时向保险人发出。通知、收悉与答复分别取证。 -/
@[legal_model] structure Transfer where
  transferred : FactStatus
  cargoInsurance : FactStatus
  differentNoticeTerms : FactStatus
  insuredNotified : FactStatus
  transfereeNotified : FactStatus

@[legal_model] def succession : LegalModel (Transfer → FactStatus) :=
  ⟨{ source := successionText
     methods := [.literal]
     conclusion := "转让时受让人承继被保险人的权利义务，不另设通知或保险人同意前提。"
     scopeNote := "仅核对财产保险标的转让，不推断买卖、交付、登记本身的效力。"
     externalFacts := ["本条意义上的转让已经发生。"] },
   fun t => t.transferred⟩

/-- 第一项是原法定通知义务，第二项是该义务未履行。 -/
@[legal_model] def notice : LegalModel (Transfer → FactStatus × FactStatus) :=
  ⟨{ source := noticeText
     methods := [.literal]
     conclusion := "货运险或另有约定均排除本款原义务。被保险人、受让人任一及时通知即足。"
     scopeNote := "另有约定时须另查约定内容。通知触发无需危险增加。"
     externalFacts := ["转让、货运险性质、有效的另行约定、两人分别及时通知保险人。"] },
   fun t =>
     let due := t.transferred.and (t.cargoInsurance.or t.differentNoticeTerms).not
     (due, due.and (t.insuredNotified.or t.transfereeNotified).not)⟩

theorem notice_due_iff (t : Transfer) :
    (notice.expected t).1 = .established ↔
    t.transferred = .established ∧ t.cargoInsurance = .negated ∧
      t.differentNoticeTerms = .negated := by
  simp only [notice, FactStatus.and_eq_established_iff]
  cases t.cargoInsurance <;> cases t.differentNoticeTerms <;> simp [FactStatus.or, FactStatus.not]

theorem failure_iff (t : Transfer) :
    (notice.expected t).2 = .established ↔
    (notice.expected t).1 = .established ∧ t.insuredNotified = .negated ∧
      t.transfereeNotified = .negated := by
  simp only [notice, FactStatus.and_eq_established_iff]
  cases t.insuredNotified <;> cases t.transfereeNotified <;> simp [FactStatus.or, FactStatus.not]

theorem succession_despite_exception (t : Transfer) (ht : t.transferred = .established)
    (he : t.cargoInsurance = .established ∨ t.differentNoticeTerms = .established) :
    succession.expected t = .established ∧ notice.expected t = (.negated, .negated) := by
  rcases he with h | h
  · simp [succession, notice, ht, h, FactStatus.or, FactStatus.not, FactStatus.and]
  · cases hc : t.cargoInsurance <;>
      simp [succession, notice, ht, hc, h, FactStatus.or, FactStatus.not, FactStatus.and]

@[legal_source] def defenceText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 49, "4"⟩
  quotation := "被保险人、受让人未履行本条第二款规定的通知义务的，因转让导致保险标的危险程度显著增加而发生的保险事故，保险人不承担赔偿保险金的责任。"

/-- 除显著性外，逐一核对转让与危险增加、危险增加与保险事故之间的因果关系。 -/
@[legal_model] structure Risk where
  materialIncrease : FactStatus
  causedByTransfer : FactStatus
  causedAccident : FactStatus

@[legal_model] def transferDefence : LegalModel (Transfer → Risk → FactStatus) :=
  ⟨{ source := defenceText
     methods := [.literal, .systematic]
     supporting := [⟨noticeText, .relatedProvision, "本款只追溯第二款规定的通知义务。两个例外仍然适用。"⟩]
     conclusion := "该项不赔责任须通知义务未履行，且转让导致危险显著增加并因此出险。"
     scopeNote := "仅检验本项免责。否定该事由并不认定保险人必然赔付。"
     externalFacts := ["同一保险标的的转让、显著性与两段因果关系、保险事故。"] },
   fun t r => (notice.expected t).2.and
     (r.materialIncrease.and (r.causedByTransfer.and r.causedAccident))⟩

theorem transfer_defence_iff (t : Transfer) (r : Risk) :
    transferDefence.expected t r = .established ↔
    ((t.transferred = .established ∧ t.cargoInsurance = .negated ∧
        t.differentNoticeTerms = .negated) ∧ t.insuredNotified = .negated ∧
        t.transfereeNotified = .negated) ∧ r.materialIncrease = .established ∧
        r.causedByTransfer = .established ∧ r.causedAccident = .established := by
  simp only [transferDefence, FactStatus.and_eq_established_iff, failure_iff, notice_due_iff]

theorem either_notice_blocks (t : Transfer) (r : Risk)
    (h : t.insuredNotified = .established ∨ t.transfereeNotified = .established) :
    transferDefence.expected t r = .negated := by
  have hn : (t.insuredNotified.or t.transfereeNotified).not = .negated := by
    rcases h with h | h
    · rw [h]; rfl
    · rw [h]; cases t.insuredNotified <;> rfl
  simp only [transferDefence, notice, hn]
  cases t.transferred.and (t.cargoInsurance.or t.differentNoticeTerms).not <;> rfl

theorem missing_cause (t : Transfer) (h : (notice.expected t).2 = .established)
    (cause : FactStatus) :
    transferDefence.expected t ⟨.established, .established, cause⟩ = cause ∧
    transferDefence.expected t ⟨.established, cause, .established⟩ = cause := by
  simp only [transferDefence, h]
  cases cause <;> exact ⟨rfl, rfl⟩

theorem unproved_notice_failure (r : Risk) (a : FactStatus) :
    transferDefence.expected ⟨.established, .negated, .negated, .undetermined, a⟩ r ≠
      .established := by
  simp [transfer_defence_iff]

/-! ## 第50条 保险责任开始后的解除限制 -/

@[legal_source] def barText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 50, "1"⟩
  quotation := "货物运输保险合同和运输工具航程保险合同，保险责任开始后，合同当事人不得解除合同。"

@[legal_model] def terminationBar : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := barText
     methods := [.literal]
     conclusion := "货运险、运输工具航程保险任一成立，责任开始后合同当事人不得解除。"
     scopeNote := "只判断本条禁止，不从禁止未触发反推有权解除。"
     externalFacts := ["货物运输保险、运输工具航程保险、保险责任已开始。"] },
   fun cargo voyage started => started.and (cargo.or voyage)⟩

theorem bar_iff (cargo voyage started : FactStatus) :
    terminationBar.expected cargo voyage started = .established ↔
    started = .established ∧ (cargo = .established ∨ voyage = .established) := by
  simp only [terminationBar, FactStatus.and_eq_established_iff]
  cases cargo <;> cases voyage <;> simp [FactStatus.or]

/-! ## 第49条 保险人收到通知后的合同处理 -/

@[legal_source] def responseText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 49, "3"⟩
  quotation := "因保险标的转让导致危险程度显著增加的，保险人自收到前款规定的通知之日起三十日内，可以按照合同约定增加保险费或者解除合同。保险人解除合同的，应当将已收取的保险费，按照合同约定扣除自保险责任开始之日起至合同解除之日止应收的部分后，退还投保人。"

/-- 两种措施的合同依据分开核对。解除事实须另行证实，不能由可解除推出。 -/
@[legal_model] structure Terms where
  voyageInsurance : FactStatus
  liabilityStarted : FactStatus
  allowsIncrease : FactStatus
  allowsTermination : FactStatus

/-- 保险人按约加费与解除的两个独立判断，解除另受第50条限制。 -/
@[legal_model] structure Options where
  increase : FactStatus
  terminate : FactStatus
  deriving DecidableEq

@[legal_model] def contractual (trigger cargo : FactStatus) (p : Terms) : Options :=
  ⟨trigger.and p.allowsIncrease, trigger.and (p.allowsTermination.and
    (terminationBar.expected cargo p.voyageInsurance p.liabilityStarted).not)⟩

/-- 限保险人依本款有效解除后，核定应向投保人退还的正余额，单位为分。
扣除项是按约从责任开始到解除日止应收的部分，额外欠费不在本模型。 -/
@[legal_model] def refundFen (paid earned : Nat) : Nat := paid - earned

@[legal_model] def transferResponse (t : Transfer) (r : Risk) (p : Terms)
    (received : FactStatus) (countedDays : Option Nat) : Options :=
  let within := match countedDays with
    | none => FactStatus.undetermined
    | some n => FactStatus.ofBool (Bound.holds
        ⟨.le, 30, .calendarDay, ⟨"收到第二款通知", "依法核定的期间日数"⟩⟩ n)
  contractual (t.transferred.and (r.materialIncrease.and
    (r.causedByTransfer.and (received.and within)))) t.cargoInsurance p

@[legal_model] def responseModel := LegalModel.mk
  { source := responseText
    methods := [.literal, .systematic]
    supporting := [⟨noticeText, .relatedProvision, "收悉的是本条第二款所指通知。"⟩,
      ⟨barText, .relatedProvision, "责任开始后的特殊险种另有解除限制。"⟩]
    conclusion := "危险因转让显著增加，保险人收到通知后三十日内可按约加费或解除。依法解除后向投保人退还扣减后的保费。"
    scopeNote := "收悉、发出和答复分别取证。计时含最后一日截止前，未核定用 none。退费仅算实际解除后已知金额的余额。"
    externalFacts := ["对应通知的收悉、法定计日、险种、保险责任开始、两项合同依据。", "有效解除、实收及按约应收保险费。"] }
  (transferResponse, refundFen)

theorem receipt_clock (t : Transfer) (r : Risk) (p : Terms)
    (ht : t.transferred = .established) (hm : r.materialIncrease = .established)
    (hc : r.causedByTransfer = .established) (hp : p.allowsIncrease = .established)
    (d : Nat) :
    (transferResponse t r p .established (some d)).increase = .established ↔ d ≤ 30 := by
  simp only [transferResponse, contractual, ht, hm, hc, hp, Bound.holds]
  by_cases h : d ≤ 30 <;> simp [h, FactStatus.ofBool, FactStatus.and]

theorem no_receipt (t : Transfer) (r : Risk) (p : Terms) (d : Option Nat) :
    transferResponse t r p .negated d = ⟨.negated, .negated⟩ := by
  simp only [transferResponse, contractual]
  cases t.transferred <;> cases r.materialIncrease <;> cases r.causedByTransfer <;> rfl

theorem voyage_boundary (i j : FactStatus) :
    let t : Transfer := ⟨.established, .negated, .negated, i, .established⟩
    let r : Risk := ⟨.established, .established, j⟩
    let p : Terms := ⟨.established, .established, .established, .established⟩
    (notice.expected t).1 = .established ∧
    transferResponse t r p .established (some 30) = ⟨.established, .negated⟩ ∧
    transferResponse t r p .established (some 31) = ⟨.negated, .negated⟩ ∧
    transferResponse t r p .established none = ⟨.undetermined, .negated⟩ := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem refund_balance (paid earned : Nat) :
    refundFen paid earned + min earned paid = paid ∧
    (refundFen paid earned = 0 ↔ paid ≤ earned) := by
  unfold refundFen
  omega

/-! ## 第52条 合同有效期内的危险显著增加 -/

@[legal_source] def increaseText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 52, "1"⟩
  quotation := "在合同有效期内，保险标的的危险程度显著增加的，被保险人应当按照合同约定及时通知保险人，保险人可以按照合同约定增加保险费或者解除合同。保险人解除合同的，应当将已收取的保险费，按照合同约定扣除自保险责任开始之日起至合同解除之日止应收的部分后，退还投保人。"

/-- 合同有效与保险责任已经开始是不同事实。第一项查通知义务，第二项查保险人按约措施。 -/
@[legal_model] def riskChange (inForce material cargo : FactStatus) (p : Terms) :=
  let due := inForce.and material
  (due, contractual due cargo p)

@[legal_model] def changeModel := LegalModel.mk
  { source := increaseText
    methods := [.literal, .systematic]
    supporting := [⟨barText, .relatedProvision, "两类合同开始承担保险责任后的解约限制。"⟩]
    conclusion := "合同有效期内危险显著增加，被保险人须按约及时通知保险人。保险人可按约加费或解除，解除后向投保人退还扣减后的保费。"
    scopeNote := "此处不添加第49条收悉后三十日门槛。实际依法解除后用同一余额算法，不处理欠费。"
    externalFacts := ["合同有效、危险显著增加、险种与承保状态、合同约定及其效力。", "实际解除及自保险责任开始至解除日应收和已收保费。"] }
  (riskChange, refundFen)

theorem voyage_change (cargo : FactStatus) :
    riskChange .established .established cargo
      ⟨.established, .established, .established, .established⟩ =
        (.established, ⟨.established, .negated⟩) := by
  cases cargo <;> rfl

theorem unproved_increase (cargo : FactStatus) (p : Terms) :
    (riskChange .established .undetermined cargo p).1 = .undetermined ∧
    (riskChange .established .undetermined cargo p).2.increase ≠ .established ∧
    (riskChange .established .undetermined cargo p).2.terminate ≠ .established := by
  exact ⟨rfl, (FactStatus.and_undetermined_not_established _).2,
    (FactStatus.and_undetermined_not_established _).2⟩

@[legal_source] def failureText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 52, "2"⟩
  quotation := "被保险人未履行前款规定的通知义务的，因保险标的的危险程度显著增加而发生的保险事故，保险人不承担赔偿保险金的责任。"

@[legal_model] def riskDefence :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := failureText
     methods := [.literal, .systematic]
     supporting := [⟨increaseText, .relatedProvision, "引用前款被保险人按约及时通知保险人的义务。"⟩]
     conclusion := "合同有效期内危险显著增加，被保险人没有按约及时通知且因此项危险增加出险，方触发本款免责。"
     scopeNote := "仅判断本条路径。若同时涉及转让，对照第49条单独审查适用关系。"
     externalFacts := ["合同有效、显著增加、被保险人按约及时通知保险人、危险增加导致保险事故。"] },
   fun inForce material notified caused =>
     (inForce.and material).and (notified.not.and caused)⟩

theorem general_defence_iff (v m n cause : FactStatus) :
    riskDefence.expected v m n cause = .established ↔
    (v = .established ∧ m = .established) ∧ n = .negated ∧ cause = .established := by
  simp only [riskDefence, FactStatus.and_eq_established_iff]
  cases n <;> simp [FactStatus.not]

theorem defence_needs_duty (v m n c cargo : FactStatus) (p : Terms)
    (h : riskDefence.expected v m n c = .established) :
    (riskChange v m cargo p).1 = .established := by
  exact (FactStatus.and_eq_established_iff _ _).mpr ((general_defence_iff v m n c).mp h).1

theorem unrelated_accident (v m n : FactStatus) :
    riskDefence.expected v m n .negated = .negated := by
  simp only [riskDefence]
  cases v.and m <;> cases n <;> rfl

/-- 相同的显著性及事故因果证据并不使两个判断等价。第49条还问转让有无导致增加。 -/
theorem different_causes (transferCause : FactStatus) :
    transferDefence.expected ⟨.established, .negated, .negated, .negated, .negated⟩
      ⟨.established, transferCause, .established⟩ = transferCause ∧
    riskDefence.expected .established .established .negated .established = .established := by
  cases transferCause <;> exact ⟨rfl, rfl⟩

end CnLaw.Semantics.Insurance.TransferRisk
