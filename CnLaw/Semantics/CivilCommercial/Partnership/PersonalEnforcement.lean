import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 个人债权人可以执行合伙份额，为什么不能直接抵销？

《中华人民共和国合伙企业法》2006-08-27 修订，2007-06-01 施行。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_28f19c7b1d204e69a131292d0b793078.html

限普通合伙企业的自然人合伙人或有限合伙企业的自然人有限合伙人。
按一笔已核定的个人金钱债务，区分禁止手段、法定清偿路径、执行阶段的权利和当然退伙。
各判断只及明列的法条路径。执行申请、实际执行、已对全部份额强制执行是不同事实。
-/

namespace CnLaw.Semantics.Partnership.PersonalEnforcement
open CnLaw CnLaw.Organization

@[legal_source] def creditorText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_012", "2007-06-01", 41, "1"⟩
  quotation := "合伙人发生与合伙企业无关的债务，相关债权人不得以其债权抵销其对合伙企业的债务；也不得代位行使合伙人在合伙企业中的权利。"

@[legal_source] def recourseText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_012", "2007-06-01", 42, "1"⟩
  quotation := "合伙人的自有财产不足清偿其与合伙企业无关的债务的，该合伙人可以以其从合伙企业中分取的收益用于清偿；债权人也可以依法请求人民法院强制执行该合伙人在合伙企业中的财产份额用于清偿。"

@[legal_source] def limitedRecourseText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_012", "2007-06-01", 74, "1"⟩
  quotation := "有限合伙人的自有财产不足清偿其与合伙企业无关的债务的，该合伙人可以以其从有限合伙企业中分取的收益用于清偿；债权人也可以依法请求人民法院强制执行该合伙人在有限合伙企业中的财产份额用于清偿。"

@[legal_source] def executionText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_012", "2007-06-01", 42, "2"⟩
  quotation := "人民法院强制执行合伙人的财产份额时，应当通知全体合伙人，其他合伙人有优先购买权；其他合伙人未购买，又不同意将该财产份额转让给他人的，依照本法第五十一条的规定为该合伙人办理退伙结算，或者办理削减该合伙人相应财产份额的结算。"

@[legal_source] def limitedExecutionText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_012", "2007-06-01", 74, "2"⟩
  quotation := "人民法院强制执行有限合伙人的财产份额时，应当通知全体合伙人。在同等条件下，其他合伙人有优先购买权。"

@[legal_source] def inabilityText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_012", "2007-06-01", 48, "1.2"⟩
  quotation := "（二）个人丧失偿债能力；"

@[legal_source] def entireText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_012", "2007-06-01", 48, "1.5"⟩
  quotation := "（五）合伙人在合伙企业中的全部财产份额被人民法院强制执行。"

@[legal_source] def limitedExitText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_012", "2007-06-01", 78, "1"⟩
  quotation := "有限合伙人有本法第四十八条第一款第一项、第三项至第五项所列情形之一的，当然退伙。"

/-- 普通合伙中，相关债权人以其对合伙人的债权抵销对企业的债务，
或代位行使合伙人在企业中的权利。两项分别按实际行为认定。 -/
@[legal_model] def prohibited : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := creditorText
     methods := [.literal]
     conclusion := "债务与企业无关且债权人实施所列任一行为，即命中第41条禁止。"
     scopeNote := "限普通合伙。不得代位行使合伙人权利，不妨碍核验第42条的申请执行路径。"
     externalFacts := ["债务与合伙企业无关", "抵销的债权债务方向", "代位行为"] },
   fun unrelated setoff subrogation => unrelated.and (setoff.or subrogation)⟩

theorem prohibition_iff (u s r : FactStatus) :
    prohibited.expected u s r = .established ↔
      u = .established ∧ (s = .established ∨ r = .established) := by
  cases u <;> cases s <;> cases r <;> decide

theorem no_imputed_act (u : FactStatus) :
    prohibited.expected u .negated .negated = .negated := by cases u <;> rfl

/-- 债额和可用于该债的自有财产价值均按分，已扣除实际受偿。
只核两项清偿路径的共同门槛，未获价值不能当作零资产。 -/
@[legal_model] def recourse : LegalModel (FactStatus → Nat → Option Nat → FactStatus) :=
  ⟨{ source := recourseText
     methods := [.literal, .systematic]
     supporting := [⟨limitedRecourseText, .relatedProvision,
       "第74条第1款对有限合伙人的同两项路径规定相同门槛。"⟩]
     conclusion := "无关债务且自有财产不足时，合伙人可用分取收益清偿，债权人也可依法请求法院执行财产份额。"
     scopeNote := "不要求先以收益清偿。未判断收益实有、执行依据、受理与实际受偿。零余额不存在不足。"
     externalFacts := ["债务与企业的关系", "同一时点的剩余债额及依法核定的可用自有财产价值"] },
   fun unrelated debt assets => unrelated.and (match assets with
     | none => if debt = 0 then .negated else .undetermined
     | some a => FactStatus.ofBool (decide (a < debt)))⟩

theorem recourse_iff (u : FactStatus) (d a : Nat) :
    recourse.expected u d (some a) = .established ↔ u = .established ∧ a < d := by
  change u.and (FactStatus.ofBool (decide (a < d))) = .established ↔ _
  rw [FactStatus.and_eq_established_iff]
  by_cases h : a < d <;> simp [h, FactStatus.ofBool]

theorem sufficient_assets (u : FactStatus) (d a : Nat) (h : d ≤ a) :
    recourse.expected u d (some a) = .negated := by
  change u.and (FactStatus.ofBool (decide (a < d))) = .negated
  rw [decide_eq_false (Nat.not_lt.mpr h)]
  cases u <;> rfl

theorem unknown_assets (d : Nat) :
    recourse.expected .established (d+1) none = .undetermined ∧
    recourse.expected .negated (d+1) none = .negated ∧
    recourse.expected .established 0 none = .negated := by exact ⟨rfl, rfl, rfl⟩

theorem unclassified_debt (d a : Nat) (h : a < d) :
    recourse.expected .undetermined d (some a) = .undetermined ∧
    recourse.expected .negated d (some a) = .negated := by
  change FactStatus.undetermined.and (FactStatus.ofBool (decide (a < d))) = .undetermined ∧
    FactStatus.negated.and (FactStatus.ofBool (decide (a < d))) = .negated
  rw [decide_eq_true h]
  exact ⟨rfl, rfl⟩

theorem one_cent_boundary (a : Nat) :
    recourse.expected .established a (some a) = .negated ∧
    recourse.expected .established (a+1) (some a) = .established :=
  ⟨sufficient_assets _ _ _ (Nat.le_refl _), (recourse_iff _ _ _).mpr ⟨rfl, Nat.lt_succ_self _⟩⟩

theorem prohibited_despite_recourse (a : Nat) (r : FactStatus) :
    prohibited.expected .established .established r = .established ∧
    recourse.expected .established (a+1) (some a) = .established :=
  ⟨(prohibition_iff _ _ _).mpr ⟨rfl, Or.inl rfl⟩, (one_cent_boundary a).2⟩

/-- 通知义务在实际强制执行时触发，缺少通知证据不表示已经违反。 -/
@[legal_model] def noticeFailure (executing notifiedAll : FactStatus) :=
  executing.and notifiedAll.not

/-- 普通合伙其他合伙人的购买和同意转给他人均按依法确定的整体结果输入。
只输出进入两种结算路径的条件，不自行选择退伙或削减。 -/
@[legal_model] def settlement (executing bought consent : FactStatus) :=
  executing.and (bought.not.and consent.not)

@[legal_model] def ordinaryProcedure := LegalModel.mk
  { source := executionText
    methods := [.literal]
    conclusion := "实际执行须通知全体。其他合伙人有优先购买权，既未购买又不同意外转时须退伙结算或削减相应份额结算。"
    scopeNote := "限普通合伙。第51条退伙结算的金额与等待条件另核。沉默不直接视作不同意。"
    externalFacts := ["强制执行阶段", "是否已通知全体", "优先购买结果和外转同意情况"] }
  (noticeFailure, settlement)

@[legal_model] def limitedPriority (executing sameTerms : FactStatus) :=
  executing.and sameTerms

@[legal_model] def limitedProcedure := LegalModel.mk
  { source := limitedExecutionText
    methods := [.literal]
    conclusion := "有限合伙人份额被执行时同样须通知全体，其他合伙人的优先购买权以同等条件为限。"
    scopeNote := "第74条未明述结算二选一，不在此决定能否经第60条补充适用第42条。"
    externalFacts := ["强制执行阶段", "全体通知", "交易条件是否同等"] }
  (noticeFailure, limitedPriority)

theorem notice_failure_iff (e n : FactStatus) :
    noticeFailure e n = .established ↔ e = .established ∧ n = .negated := by
  cases e <;> cases n <;> decide

theorem settlement_iff (e b c : FactStatus) :
    settlement e b c = .established ↔
      e = .established ∧ b = .negated ∧ c = .negated := by
  cases e <;> cases b <;> cases c <;> decide

theorem consent_matters (c : FactStatus) :
    settlement .established .negated c = c.not ∧
    settlement .established .established c = .negated := by
  cases c <;> decide

theorem limited_priority_iff (e t : FactStatus) :
    limitedPriority e t = .established ↔ e = .established ∧ t = .established :=
  FactStatus.and_eq_established_iff _ _

theorem notice_does_not_set_priority (n t : FactStatus) :
    noticeFailure .established n = n.not ∧ limitedPriority .established t = t :=
  ⟨by cases n <;> rfl, by cases t <;> rfl⟩

theorem no_execution_yet (n b c t : FactStatus) :
    noticeFailure .negated n = .negated ∧ settlement .negated b c = .negated ∧
    limitedPriority .negated t = .negated := by exact ⟨rfl, rfl, rfl⟩

/-- limited 为真限有限合伙人。只核个人丧失偿债能力与全部份额已被执行两项事由。
自有财产不足本身不被当作丧失偿债能力。 -/
@[legal_model] def exitGround : LegalModel (Bool → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := entireText
     methods := [.literal, .systematic]
     supporting := [⟨inabilityText, .relatedProvision, "另列普通合伙人的个人丧失偿债能力。"⟩,
       ⟨limitedExitText, .relatedProvision, "有限合伙人承接第五项但没有承接第二项。"⟩]
     conclusion := "全部份额已被强制执行在两类身份均属当然退伙事由，丧失偿债能力只在普通合伙人分支独立触发。"
     scopeNote := "身份已核实。局部执行不等于全部，其他退伙事由及生效日期另查。"
     externalFacts := ["合伙人身份", "丧失偿债能力", "全部份额实际被法院强制执行"] },
   fun limited inability entire => if limited then entire else entire.or inability⟩

theorem entire_execution_suffices (limited : Bool) (i : FactStatus) :
    exitGround.expected limited i .established = .established := by
  cases limited <;> rfl

theorem ordinary_ground_iff (i e : FactStatus) :
    exitGround.expected false i e = .established ↔
      e = .established ∨ i = .established := by cases i <;> cases e <;> decide

theorem limited_only_entire (i e : FactStatus) :
    exitGround.expected true i e = e := rfl

theorem inability_distinguishes (e : FactStatus) :
    exitGround.expected false .established e = .established ∧
    exitGround.expected true .established e = e := by cases e <;> decide

theorem shortfall_not_exit (a : Nat) :
    recourse.expected .established (a+1) (some a) = .established ∧
    exitGround.expected false .negated .negated = .negated :=
  ⟨(one_cent_boundary a).2, rfl⟩

end CnLaw.Semantics.Partnership.PersonalEnforcement
