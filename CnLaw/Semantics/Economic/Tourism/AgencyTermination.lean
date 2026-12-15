import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国旅游法》旅游者行为与旅行社解除

适用 2018-10-26 第二次修正文本。限已核定的包价旅游关系，逐次核对同一旅游者。
第14条的行为禁令、第66条的合同解除及结算、第72条的损害赔偿各有条件。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_55b4bbc9a30547a9912e7ed61ffa7e20.html
-/
namespace CnLaw.Semantics.Tourism.AgencyTermination
open CnLaw CnLaw.Organization

@[legal_source] def conductText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_045", "2018-10-26", 14, "1"⟩
  quotation := "旅游者在旅游活动中或者在解决纠纷时，不得损害当地居民的合法权益，不得干扰他人的旅游活动，不得损害旅游经营者和旅游从业人员的合法权益。"

@[legal_source] def groundsText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_045", "2018-10-26", 66, "1"⟩
  quotation := "旅游者有下列情形之一的，旅行社可以解除合同：\n（一）患有传染病等疾病，可能危害其他旅游者健康和安全的；\n（二）携带危害公共安全的物品且不同意交有关部门处理的；\n（三）从事违法或者违反社会公德的活动的；\n（四）从事严重影响其他旅游者权益的活动，且不听劝阻、不能制止的；\n（五）法律规定的其他情形。"

@[legal_source] def settlementText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_045", "2018-10-26", 66, "2"⟩
  quotation := "因前款规定情形解除合同的，组团社应当在扣除必要的费用后，将余款退还旅游者；给旅行社造成损失的，旅游者应当依法承担赔偿责任。"

@[legal_source] def harmText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_045", "2018-10-26", 72, "1"⟩
  quotation := "旅游者在旅游活动中或者在解决纠纷时，损害旅行社、履行辅助人、旅游从业人员或者其他旅游者的合法权益的，依法承担赔偿责任。"

/-- 第14条中干扰他人旅游活动的分支。 -/
@[legal_model] def interference : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := conductText
     methods := [.literal]
     conclusion := "旅游活动中或解决纠纷时，旅游者不得干扰他人的旅游活动。"
     scopeNote := "只核该项行为禁令是否被违反，不推定干扰程度、解除事由或损失。"
     externalFacts := ["是否在旅游活动中、是否正在解决纠纷、是否干扰他人的旅游活动。"] },
   fun touring dispute disturbs => (touring.or dispute).and disturbs⟩

theorem interference_iff (touring dispute disturbs : FactStatus) :
    interference.expected touring dispute disturbs = .established ↔
      (touring = .established ∨ dispute = .established) ∧ disturbs = .established := by
  cases touring <;> cases dispute <;> cases disturbs <;> decide

/-- 第66条第一款五项所需事实。第（四）项后半句作为整体核定，
不单凭有人劝阻就认定满足。第（五）项须另有法律依据。 -/
@[legal_model] structure Grounds where
  illness : FactStatus
  illnessMayEndangerOthers : FactStatus
  carriesDangerousItem : FactStatus
  refusesReferral : FactStatus
  unlawfulActivity : FactStatus
  violatesPublicMorals : FactStatus
  severeImpactOnOthers : FactStatus
  ignoresAdviceAndCannotBeStopped : FactStatus
  otherStatutoryGround : FactStatus

@[legal_model] def mayEnd : LegalModel (Grounds → FactStatus) :=
  ⟨{ source := groundsText
     methods := [.literal]
     conclusion := "五项事由任一成立时旅行社可以解除，不据此推断已解除。"
     scopeNote := "只核第66条第一款。干扰、违法性和严重影响各按对应要件认定。"
     assumptions := ["疾病与风险、物品与拒绝交处、严重影响与劝阻制止情况分别指向同一事实。"]
     externalFacts := ["患病及可能危害其他旅游者健康和安全、携带危害公共安全物品及不同意交有关部门处理、违法或违反社会公德、严重影响其他旅游者权益且不听劝阻不能制止、法律规定的其他情形。"] },
   fun g =>
     (g.illness.and g.illnessMayEndangerOthers).or
       ((g.carriesDangerousItem.and g.refusesReferral).or
         ((g.unlawfulActivity.or g.violatesPublicMorals).or
           ((g.severeImpactOnOthers.and g.ignoresAdviceAndCannotBeStopped).or
             g.otherStatutoryGround)))⟩

theorem grounds_iff (g : Grounds) :
    mayEnd.expected g = .established ↔
      (g.illness = .established ∧ g.illnessMayEndangerOthers = .established) ∨
      (g.carriesDangerousItem = .established ∧ g.refusesReferral = .established) ∨
      (g.unlawfulActivity = .established ∨ g.violatesPublicMorals = .established) ∨
      (g.severeImpactOnOthers = .established ∧ g.ignoresAdviceAndCannotBeStopped = .established) ∨
      g.otherStatutoryGround = .established := by
  have h (a b : FactStatus) : a.or b = .established ↔ a = .established ∨ b = .established := by
    cases a <;> cases b <;> decide
  simp only [mayEnd, h, FactStatus.and_eq_established_iff]

theorem no_ground_iff (g : Grounds) :
    mayEnd.expected g = .negated ↔
      (g.illness.and g.illnessMayEndangerOthers) = .negated ∧
      (g.carriesDangerousItem.and g.refusesReferral) = .negated ∧
      (g.unlawfulActivity = .negated ∧ g.violatesPublicMorals = .negated) ∧
      (g.severeImpactOnOthers.and g.ignoresAdviceAndCannotBeStopped) = .negated ∧
      g.otherStatutoryGround = .negated := by
  simp only [mayEnd, FactStatus.or_eq_negated_iff]

theorem open_ground_pending (g : Grounds) (h : g.otherStatutoryGround = .undetermined)
    (noneProved : mayEnd.expected g ≠ .established) : mayEnd.expected g = .undetermined := by
  have notNeg : mayEnd.expected g ≠ .negated := by
    intro neg
    exact absurd (no_ground_iff g |>.mp neg).2.2.2.2 (by simp [h])
  cases e : mayEnd.expected g
  · exact absurd e noneProved
  · exact absurd e notNeg
  · rfl

/-- 单核第（四）项，另四项均已排除。即便干扰已成立，也须另核严重性与制止情况。 -/
theorem interference_vs_ground_four (touring dispute severe resistance : FactStatus)
    (during : touring = .established ∨ dispute = .established) :
    interference.expected touring dispute .established = .established ∧
    mayEnd.expected ⟨.negated, .negated, .negated, .negated, .negated, .negated,
      severe, resistance, .negated⟩ = severe.and resistance := by
  refine ⟨(interference_iff ..).mpr ⟨during, rfl⟩, ?_⟩
  cases severe <;> cases resistance <;> decide

/-- 以分为单位。首项是实际因法定事由解除的状态；中项仅在适用且金额
均已核定时给出非负余款，末项另核给旅行社造成损失的条件。 -/
@[legal_model] def settlement : LegalModel
    (Grounds → FactStatus → Option Nat → Option Nat → FactStatus →
      FactStatus × Option Nat × FactStatus) :=
  ⟨{ source := settlementText
     supporting := [⟨groundsText, .relatedProvision, "第二款限因第一款事由解除的合同。"⟩]
     methods := [.literal, .systematic]
     conclusion := "因法定事由实际解除时组团社退还扣除必要费用后的余款，给旅行社造成损失的另核赔偿。"
     scopeNote := "只计算正余款或零。超出实收的费用能否另行追偿及赔偿数额不在本式中。"
     assumptions := ["解除归因与事由对应。必要费用不含另行主张的损失，不推定抵销。"]
     externalFacts := ["五项事由、旅行社是否实际据此解除、已收款、可扣必要费用、依法应归因的旅行社损失。"] },
   fun g ended paid costs loss =>
     let active := (mayEnd.expected g).and ended
     (active, (match active, paid, costs with
       | .established, some p, some c => some (p - c)
       | _, _, _ => none), active.and loss)⟩

theorem termination_required (g : Grounds) (paid costs : Option Nat) (loss : FactStatus) :
    settlement.expected g .negated paid costs loss = (.negated, none, .negated) := by
  simp only [settlement]
  cases mayEnd.expected g <;> rfl

theorem refund_iff (g : Grounds) (ended loss : FactStatus) (paid costs : Option Nat) (n : Nat) :
    (settlement.expected g ended paid costs loss).2.1 = some n ↔
      mayEnd.expected g = .established ∧ ended = .established ∧
      ∃ p c, paid = some p ∧ costs = some c ∧ n + min c p = p := by
  have bal (p c : Nat) : p - c = n ↔ n + min c p = p := by omega
  simp only [settlement]
  cases mayEnd.expected g <;> cases ended <;> cases paid <;> cases costs <;>
    simp [FactStatus.and, bal]

theorem unknown_amount (g : Grounds) (ended loss : FactStatus) (paid costs : Option Nat)
    (h : paid = none ∨ costs = none) :
    (settlement.expected g ended paid costs loss).2.1 = none := by
  cases e : (settlement.expected g ended paid costs loss).2.1 with
  | none => rfl
  | some n =>
    obtain ⟨_, _, p, c, hp, hc, _⟩ := (refund_iff ..).mp e
    simp [hp, hc] at h

theorem no_balance_iff (g : Grounds) (loss : FactStatus) (p c : Nat)
    (h : mayEnd.expected g = .established) :
    (settlement.expected g .established (some p) (some c) loss).2.1 = some 0 ↔ p ≤ c := by
  rw [refund_iff]
  simp [h]
  omega

theorem agency_loss_iff (g : Grounds) (ended loss : FactStatus) (paid costs : Option Nat) :
    (settlement.expected g ended paid costs loss).2.2 = .established ↔
      mayEnd.expected g = .established ∧ ended = .established ∧ loss = .established := by
  simp only [settlement, FactStatus.and_eq_established_iff, and_assoc]

theorem loss_does_not_reduce_refund (g : Grounds) (ended : FactStatus) (paid costs : Option Nat)
    (a b : FactStatus) :
    (settlement.expected g ended paid costs a).2.1 =
      (settlement.expected g ended paid costs b).2.1 := by rfl

/-- 逐一受损主体核定；同一人可能兼有身份。 -/
@[legal_model] def compensation : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := harmText
     methods := [.literal]
     conclusion := "在旅游活动或解决纠纷中，旅游者损害四类主体之一的合法权益即进入第72条的依法赔偿规则。"
     scopeNote := "只核本条触发条件。不据此推算赔偿数额、免除事由或不同请求权的累加。"
     externalFacts := ["旅游活动、纠纷解决及旅游者是否损害旅行社、履行辅助人、旅游从业人员、其他旅游者的合法权益。"] },
   fun touring dispute agency assistant worker other =>
     (touring.or dispute).and (agency.or (assistant.or (worker.or other)))⟩

theorem compensation_iff (touring dispute agency assistant worker other : FactStatus) :
    compensation.expected touring dispute agency assistant worker other = .established ↔
      (touring = .established ∨ dispute = .established) ∧
      (agency = .established ∨ assistant = .established ∨ worker = .established ∨
        other = .established) := by
  have h (a b : FactStatus) : a.or b = .established ↔ a = .established ∨ b = .established := by
    cases a <;> cases b <;> decide
  simp only [compensation, FactStatus.and_eq_established_iff, h]

theorem dispute_without_termination (g : Grounds) (p c : Option Nat) (touring a b d loss : FactStatus) :
    compensation.expected touring .established a .established b d = .established ∧
    (settlement.expected g .negated p c loss).2.2 = .negated := by
  rw [termination_required]
  exact ⟨(compensation_iff ..).mpr ⟨Or.inr rfl, Or.inr (Or.inl rfl)⟩, rfl⟩

-- 仅携带危害公共安全的物品，是否拒绝交有关部门处理尚待核定。
example :
    let g : Grounds := ⟨.negated, .negated, .established, .undetermined, .negated,
      .negated, .negated, .negated, .negated⟩
    mayEnd.expected g = .undetermined ∧
    mayEnd.expected {g with refusesReferral := .negated} = .negated ∧
    mayEnd.expected {g with refusesReferral := .established} = .established := by decide

example :
    let g : Grounds := ⟨.established, .established, .negated, .negated, .negated,
      .negated, .negated, .negated, .negated⟩
    settlement.expected g .established (some 10000) (some 9999) .established =
      (.established, some 1, .established) ∧
    settlement.expected g .established (some 10000) (some 10001) .negated =
      (.established, some 0, .negated) := by decide

end CnLaw.Semantics.Tourism.AgencyTermination
