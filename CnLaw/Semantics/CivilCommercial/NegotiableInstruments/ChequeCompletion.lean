import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 纸质支票的缺项、补记和行为限制
《中华人民共和国票据法》2004年8月28日修正施行，第84、85条和第86条第1款。
https://www.nfra.gov.cn/cn/view/pages/ItemDetail.html?docId=879935
中国人民银行《支付结算办法》（银发〔1997〕393号，1997年12月1日起施行）第119条。
https://www.pbc.gov.cn/zhengwugongkai/attachDir/2025/11/2025111818072979794.pdf

限两法源共同适用的境内纸质支票。先查票面，再查补记授权，最后查未补记时的禁令。
第84条缺项与第85条可补记并列输出，不从金额暂缺推导永久无效，也不推定银行应付款。
-/
namespace CnLaw.Semantics.ChequeCompletion
open CnLaw CnLaw.Organization

/-- 同一时点的票面。前六项依第84条排序，最后一项另属第86条。
金额和收款人限已核实记载或空白；字迹争议、越权填写等未决情形填待核。 -/
@[legal_model] structure Face where
  /-- 表明“支票”的字样。 -/
  label : FactStatus
  /-- 无条件支付的委托。 -/
  order : FactStatus
  /-- 确定的金额，含已核实的授权补记。 -/
  amount : FactStatus
  /-- 付款人名称。 -/
  drawee : FactStatus
  /-- 出票日期。 -/
  issued : FactStatus
  /-- 出票人签章。 -/
  signature : FactStatus
  /-- 收款人名称。 -/
  payee : FactStatus

/-- 仅核对第84条的缺项条件，收款人不参与。 -/
@[legal_model] def requiredGap (f : Face) : FactStatus :=
  (FactStatus.all [f.label, f.order, f.amount, f.drawee, f.issued, f.signature]).not

@[legal_model] def requiredRule := LegalModel.mk
  { source := { provision := ⟨.registered "cn_03_009", "2004-08-28", 84, "2"⟩
                quotation := "支票上未记载前款规定事项之一的，支票无效。" }
    supporting := [
      ⟨{ provision := ⟨.registered "cn_03_009", "2004-08-28", 84, "1"⟩
         quotation := "支票必须记载下列事项：（一）表明“支票”的字样；（二）无条件支付的委托；（三）确定的金额；（四）付款人名称；（五）出票日期；（六）出票人签章。" },
       .relatedProvision, "前款六项是缺项判断的全集。"⟩]
    methods := [.literal, .systematic]
    conclusion := "第84条无效事由所指的缺项是这六项中至少一项未记载。"
    scopeNote := "只输出缺项事实。金额另有第85条补记机制，本判断不裁断补记前后的最终效力。"
    externalFacts := ["核定同一张支票在检查时点的票面记载。"] }
  requiredGap

@[legal_auxiliary "任意三值事实列表的合取取反等价式，具体必记事项由 requiredGap 选取"]
private theorem missing_iff (xs : List FactStatus) :
    (FactStatus.all xs).not = .established ↔ .negated ∈ xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    simp only [FactStatus.all, List.mem_cons, ← ih]
    cases x <;> cases FactStatus.all xs <;> decide

/-- 有一项确认欠缺即足够，其余项待核也不掩盖已知缺项。 -/
theorem required_gap_iff (f : Face) :
    requiredGap f = .established ↔ f.label = .negated ∨ f.order = .negated ∨
      f.amount = .negated ∨ f.drawee = .negated ∨ f.issued = .negated ∨
      f.signature = .negated := by
  rw [requiredGap, missing_iff]
  simp [eq_comm]

/-- 缺项已排除要求全部六项均经核定。 -/
theorem complete_iff (f : Face) :
    requiredGap f = .negated ↔ f.label = .established ∧ f.order = .established ∧
      f.amount = .established ∧ f.drawee = .established ∧ f.issued = .established ∧
      f.signature = .established := by
  have h (x : FactStatus) : x.not = .negated ↔ x = .established := by cases x <;> decide
  simp [requiredGap, h, FactStatus.all, FactStatus.and_eq_established_iff]

/-- 第85条。第一分量为有授权可补金额，第二分量为金额空白的使用禁令。
授权限出票人对本次金额补记的授权，不推定该金额已填。 -/
@[legal_model] def amountRules (f : Face) (authority : FactStatus) : FactStatus × FactStatus :=
  (f.amount.not.and authority, f.amount.not)

@[legal_model] def amountRule := LegalModel.mk
  { source := { provision := ⟨.registered "cn_03_009", "2004-08-28", 85, "1"⟩
                quotation := "支票上的金额可以由出票人授权补记，未补记前的支票，不得使用。" }
    methods := [.literal]
    conclusion := "授权决定能否据此补记，金额仍空白时使用禁令不随授权消失。"
    scopeNote := "金额已经记载时只排除此空白限制，不判断其他使用条件。"
    externalFacts := ["金额栏状态及出票人授权范围。"] }
  amountRules

theorem amount_authority_iff (f : Face) (a : FactStatus) :
    (amountRules f a).1 = .established ↔ f.amount = .negated ∧ a = .established := by
  unfold amountRules
  cases f.amount <;> cases a <;> decide

/-- 金额空白时，即使授权待核也可确定不得使用。 -/
theorem blank_amount (f : Face) (a : FactStatus) (h : f.amount = .negated) :
    amountRules f a = (a, .established) := by
  rw [amountRules, h]
  cases a <;> rfl

/-- 第86条第1款。收款人补记单独核对出票人授权。 -/
@[legal_model] def mayNamePayee (f : Face) (authority : FactStatus) : FactStatus :=
  f.payee.not.and authority

@[legal_model] def payeeRule := LegalModel.mk
  { source := { provision := ⟨.registered "cn_03_009", "2004-08-28", 86, "1"⟩
                quotation := "支票上未记载收款人名称的，经出票人授权，可以补记。" }
    methods := [.literal]
    conclusion := "本款许可要求收款人栏空白且出票人授权补记该栏。"
    scopeNote := "不能用金额补记授权替代，不处理既有记载的更改。"
    externalFacts := ["收款人栏状态及出票人对填名的授权。"] }
  mayNamePayee

theorem payee_authority_iff (f : Face) (a : FactStatus) :
    mayNamePayee f a = .established ↔ f.payee = .negated ∧ a = .established := by
  unfold mayNamePayee
  cases f.payee <;> cases a <;> decide

/-- 第119条对背书转让、提示付款设同一空白限制。 -/
@[legal_model] def transferAndPresentBar (f : Face) : FactStatus :=
  (f.amount.and f.payee).not

@[legal_model] def settlementRule := LegalModel.mk
  { source := { provision := ⟨.pending "pbc-settlement-1997" "支付结算办法", "1997-12-01", 119, "1"⟩
                quotation := "支票的金额、收款人名称，可以由出票人授权补记。未补记前不得背书转让和提示付款。" }
    supporting := [⟨amountRule.reading.source, .relatedProvision, "金额空白另有使用禁令。"⟩,
      ⟨payeeRule.reading.source, .relatedProvision, "收款人补记也须单独核对授权。"⟩]
    methods := [.literal, .systematic]
    conclusion := "按并列两栏分别核验，任一仍空白均触发两种行为的限制。"
    scopeNote := "只判本条禁令，不扩张到一切使用，也不评价其他转让限制。"
    externalFacts := ["两栏在拟背书转让或提示付款时的实际记载。"] }
  transferAndPresentBar

theorem settlement_bar_iff (f : Face) :
    transferAndPresentBar f = .established ↔ f.amount = .negated ∨ f.payee = .negated := by
  unfold transferAndPresentBar
  cases f.amount <;> cases f.payee <;> decide

/-- 只补金额仍需检查收款人。后者待核时，不能径行排除第119条限制。 -/
theorem after_amount_entry (f : Face) (a : FactStatus) :
    (amountRules {f with amount := .established} a).2 = .negated ∧
    transferAndPresentBar {f with amount := .established} = f.payee.not := by
  simp [amountRules, transferAndPresentBar, FactStatus.established_and, FactStatus.not]

/-- 补收款人只改变相关限制，不能修复任何第84条缺项。 -/
theorem payee_entry_effect (f : Face) (h : f.amount = .established) :
    requiredGap {f with payee := .established} = requiredGap f ∧
    transferAndPresentBar {f with payee := .established} = .negated := by
  refine ⟨rfl, ?_⟩
  simp [transferAndPresentBar, h, FactStatus.and, FactStatus.not]

example :
    let f : Face := ⟨.established, .established, .established, .established,
      .established, .established, .negated⟩
    requiredGap f = .negated ∧ requiredGap {f with drawee := .negated} = .established ∧
    mayNamePayee f .established = .established ∧ transferAndPresentBar f = .established ∧
    amountRules {f with amount := .negated} .undetermined = (.undetermined, .established) := by
  decide

end CnLaw.Semantics.ChequeCompletion
