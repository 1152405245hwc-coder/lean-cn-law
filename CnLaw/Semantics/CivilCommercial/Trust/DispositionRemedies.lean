import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 信托法第22、23条及第49条第2款 · 不当处分的救济
《中华人民共和国信托法》2001-04-28 通过，2001-10-01 施行。
https://www.shanghai.gov.cn/nw4198/20200813/0001-4198_206.html

针对同一信托、受托人和一项行为。受让人逐人判断。分别查请求事由、
委托人申请权的消灭及法院已经作出的撤销裁定，不从请求事由推导裁判结果。
-/

namespace CnLaw.Semantics.Trust.DispositionRemedies
open CnLaw CnLaw.Organization

/-- disposition 指所涉行为中存在相应的信托财产处分。管理失当和归因于
该失当的信托财产损失须分开查明。重大过失仅限管理运用、处分信托财产。 -/
@[legal_model] structure Incident where
  disposition : FactStatus
  contraryPurpose : FactStatus
  improperAdministration : FactStatus
  resultingLoss : FactStatus
  grossNegligence : FactStatus

@[legal_model] structure Grounds where
  againstTrustee : FactStatus
  toRevoke : FactStatus
  againstRecipient : FactStatus

@[legal_source] def misconduct : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 22, "1"⟩
  quotation := "受托人违反信托目的处分信托财产或者因违背管理职责、处理信托事务不当致使信托财产受到损失的，委托人有权申请人民法院撤销该处分行为，并有权要求受托人恢复信托财产的原状或者予以赔偿；该信托财产的受让人明知是违反信托目的而接受该财产的，应当予以返还或者予以赔偿。"

@[legal_model] def grounds : LegalModel (Incident → FactStatus → FactStatus → Grounds) :=
  ⟨{ source := misconduct
     methods := [.literal, .systematic]
     conclusion := "区分要求受托人恢复原状或赔偿、申请法院撤销该处分、受让人返还或赔偿三项依据。"
     scopeNote := "仅核对实体事由。撤销须有对应的处分。明知须在接受时存在，不能由事后得知或仅应知代替。"
     assumptions := ["把违背管理职责、处理信托事务不当按原文合为一个待核事实，不分别推定二者关系。"]
     externalFacts := ["对应处分、违反信托目的、管理失当、失当与信托财产损失的因果关系。",
                       "该受让人接受同一财产、接受时实际明知违反信托目的。"] },
   fun i accepted knew =>
     let contrary := i.disposition.and i.contraryPurpose
     let basis := contrary.or (i.improperAdministration.and i.resultingLoss)
     ⟨basis, basis.and i.disposition, contrary.and (accepted.and knew)⟩⟩

theorem trustee_iff (i : Incident) (a k : FactStatus) :
    (grounds.expected i a k).againstTrustee = .established ↔
    (i.disposition = .established ∧ i.contraryPurpose = .established) ∨
    (i.improperAdministration = .established ∧ i.resultingLoss = .established) := by
  have disj (x y : FactStatus) : x.or y = .established ↔ x = .established ∨ y = .established := by
    cases x <;> cases y <;> decide
  simp only [grounds, disj, FactStatus.and_eq_established_iff]

theorem revocation_iff (i : Incident) (a k : FactStatus) :
    (grounds.expected i a k).toRevoke = .established ↔
    (grounds.expected i a k).againstTrustee = .established ∧ i.disposition = .established := by
  exact FactStatus.and_eq_established_iff _ _

theorem loss_without_disposition (p g a k : FactStatus) :
    grounds.expected ⟨.negated, p, .established, .established, g⟩ a k =
      ⟨.established, .negated, .negated⟩ := rfl

theorem recipient_iff (i : Incident) (a k : FactStatus) :
    (grounds.expected i a k).againstRecipient = .established ↔
      (i.disposition = .established ∧ i.contraryPurpose = .established) ∧
        a = .established ∧ k = .established := by
  simp only [grounds, FactStatus.and_eq_established_iff]

theorem knowledge_at_acceptance (m l g k : FactStatus) :
    grounds.expected ⟨.established, .established, m, l, g⟩ .established k =
      ⟨.established, .established, k⟩ := by
  cases k <;> rfl

theorem loss_alone_insufficient (g a k : FactStatus) :
    grounds.expected ⟨.established, .negated, .established, .established, g⟩ a k =
      ⟨.established, .established, .negated⟩ := rfl

/-- 各按委托人知道或应当知道撤销原因的证据区分。lastDay 是从相应起点
依法核定的一年期间末日，使用统一日序，不能用固定的365日代替一年。 -/
@[legal_auxiliary "通用期间证据状态，只区分明确不存在、证据待核与已核定末日的输入，具体起点和法律效果由调用方绑定"]
inductive Notice where
  | absent
  | unverified
  | verified (lastDay : Nat)

@[legal_model] def extinguished : LegalModel (Notice → Notice → Nat → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_016", "2001-10-01", 22, "2"⟩,
        "前款规定的申请权，自委托人知道或者应当知道撤销原因之日起一年内不行使的，归于消灭。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨misconduct, .relatedProvision, "只审查委托人已具备的撤销申请权。"⟩]
     conclusion := "知道或应知任一起点对应的一年期间已过且未及时行使，撤销申请权消灭。"
     scopeNote := "在核验日的行权截止时刻前判断。无起点与起点不明分开，不推及恢复、赔偿或解任。"
     externalFacts := ["知道和应当知道分别查明，期间末日经法定历法和顺延校正后输入。",
                       "是否在适用的最早期限内已有效行使另查，误按较晚期限提出不能作及时行使。"] },
   fun actual constructive today timely =>
     let passed : Notice → FactStatus
       | .absent => .negated
       | .unverified => .undetermined
       | .verified last => .ofBool (decide (last < today))
     ((passed actual).or (passed constructive)).and timely.not⟩

theorem earlier_notice (x y d : Nat) :
    extinguished.expected (.verified x) (.verified y) d .negated = .established ↔
      min x y < d := by
  by_cases hx : x < d <;> by_cases hy : y < d <;>
    simp [extinguished, hx, hy, FactStatus.ofBool, FactStatus.or, FactStatus.and, FactStatus.not] <;>
    omega

theorem final_day (x : Nat) :
    extinguished.expected .absent (.verified x) x .negated = .negated ∧
    extinguished.expected .absent (.verified x) (x+1) .negated = .established := by
  simp [extinguished, FactStatus.ofBool, FactStatus.or, FactStatus.and, FactStatus.not]

theorem uncertain_trigger (x d : Nat) (h : d ≤ x) :
    extinguished.expected .unverified (.verified x) d .negated = .undetermined := by
  simp [extinguished, Nat.not_lt.mpr h, FactStatus.ofBool, FactStatus.or, FactStatus.and, FactStatus.not]

theorem timely_exercise (x y : Notice) (d : Nat) :
    extinguished.expected x y d .established = .negated := by
  have right (v : FactStatus) : v.and .negated = .negated := by cases v <;> rfl
  simp only [extinguished, FactStatus.not, right]

@[legal_model] def removal : LegalModel (Incident → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_016", "2001-10-01", 23, "1"⟩,
        "受托人违反信托目的处分信托财产或者管理运用、处分信托财产有重大过失的，委托人有权依照信托文件的规定解任受托人，或者申请人民法院解任受托人。"⟩
     methods := [.literal]
     conclusion := "违反目的处分或管理运用、处分信托财产有重大过失，均构成解任事由。"
     scopeNote := "委托人依信托文件规定解任或申请法院解任。事由成立不等于已经解任。"
     externalFacts := ["重大过失独立评价。依文件解任还需核实文件规定、程序和实际行为。"] },
   fun i => (i.disposition.and i.contraryPurpose).or i.grossNegligence⟩

theorem removal_iff (i : Incident) :
    removal.expected i = .established ↔
      (i.disposition = .established ∧ i.contraryPurpose = .established) ∨
        i.grossNegligence = .established := by
  have disj (x y : FactStatus) : x.or y = .established ↔ x = .established ∨ y = .established := by
    cases x <;> cases y <;> decide
  simp only [removal, disj, FactStatus.and_eq_established_iff]

theorem gross_without_loss (p a k : FactStatus) :
    let i : Incident := ⟨.negated, p, .established, .negated, .established⟩
    removal.expected i = .established ∧
      (grounds.expected i a k).againstTrustee = .negated := by
  exact ⟨rfl, rfl⟩

theorem ordinary_loss_without_removal (p a k : FactStatus) :
    let i : Incident := ⟨.negated, p, .established, .established, .negated⟩
    (grounds.expected i a k).againstTrustee = .established ∧
      removal.expected i = .negated := by
  exact ⟨rfl, rfl⟩

@[legal_model] def commonEffect : LegalModel (Incident → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_016", "2001-10-01", 49, "2"⟩,
        "受托人有本法第二十二条第一款所列行为，共同受益人之一申请人民法院撤销该处分行为的，人民法院所作出的撤销裁定，对全体共同受益人有效。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨misconduct, .relatedProvision, "对应第22条第1款所列行为及其处分，不涉及受让人明知与否。"⟩]
     conclusion := "共同受益人之一申请后，法院就该处分作出的撤销裁定对全体共同受益人有效。"
     scopeNote := "仅核本款的效力扩张依据。申请不等于撤销，不把其他裁定或赔偿判决扩张至全体。"
     externalFacts := ["申请人确为共同受益人之一并实际申请、法院据此对同一处分作出撤销裁定。"] },
   fun i applied order =>
     (grounds.expected i .undetermined .undetermined).toRevoke.and (applied.and order)⟩

theorem common_effect_iff (i : Incident) (a k applied order : FactStatus) :
    commonEffect.expected i applied order = .established ↔
      (grounds.expected i a k).toRevoke = .established ∧
        applied = .established ∧ order = .established := by
  simp only [commonEffect, grounds, FactStatus.and_eq_established_iff]

theorem no_order (i : Incident) (applied : FactStatus) :
    commonEffect.expected i applied .negated = .negated := by
  have right (v : FactStatus) : v.and .negated = .negated := by cases v <;> rfl
  simp only [commonEffect, right]

theorem one_applicant (m l g order : FactStatus) :
    commonEffect.expected ⟨.established, .established, m, l, g⟩ .established order = order := by
  cases order <;> rfl

example : extinguished.expected (.verified 100) (.verified 70) 71 .negated = .established := rfl

example : extinguished.expected .unverified (.verified 70) 71 .undetermined = .undetermined := rfl

example : grounds.expected ⟨.established, .established, .negated, .negated, .negated⟩
    .established .undetermined = ⟨.established, .established, .undetermined⟩ := rfl

end CnLaw.Semantics.Trust.DispositionRemedies
