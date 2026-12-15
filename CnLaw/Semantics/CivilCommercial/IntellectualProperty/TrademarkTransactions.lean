import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 注册商标转让与使用许可
《中华人民共和国商标法》2019年第四次修正，2019年11月1日起施行。
第42、43条。国家知识产权局公布文本
https://www.cnipa.gov.cn/art/2019/7/30/art_95_28179.html
限适用该版的交易。2027年1月1日起施行的修订本不在模型内。

分别核对转让程序、关联商标、拒绝核准事由、取得起点和许可备案的对抗限制。
成立、否定与待核仅针对所问命题，不计算商品类似程度或裁断合同效力。
-/
namespace CnLaw.Semantics.TrademarkTransactions
open CnLaw CnLaw.Organization

/-- 第42条第1款。已知系注册商标转让，核对签订协议和共同申请两项是否齐备。 -/
@[legal_model] def formalities (agreement jointApplication : FactStatus) : FactStatus :=
  agreement.and jointApplication

@[legal_model] def formalitiesRule := LegalModel.mk
  { source := { provision := ⟨.registered "cn_03_002", "2019-11-01", 42, "1"⟩
                quotation := "转让注册商标的，转让人和受让人应当签订转让协议，并共同向商标局提出申请。受让人应当保证使用该注册商标的商品质量。" }
    methods := [.literal]
    conclusion := "双方签订转让协议和共同向商标局申请必须同时满足。"
    scopeNote := "仅核对首句。受让人的质量保证义务另核，不从手续齐备推定核准。"
    externalFacts := ["是否双方签约、双方共同向商标局提出申请。"] }
  formalities

theorem formalities_iff (a j : FactStatus) :
    formalities a j = .established ↔ a = .established ∧ j = .established :=
  FactStatus.and_eq_established_iff a j

theorem one_party_only (a : FactStatus) : formalities a .negated = .negated := by
  cases a <;> decide

/-- 第42条第2款。逐一检查另一商标。
第一项指转让商标的注册人亦注册了被比较商标。相同与近似分别由外部认定。 -/
@[legal_model] def transferTogether
    (sameOwner sameGoods similarGoods sameMark similarMark : FactStatus) : FactStatus :=
  sameOwner.and ((sameGoods.and similarMark).or (similarGoods.and (sameMark.or similarMark)))

@[legal_model] def bundleRule := LegalModel.mk
  { source := { provision := ⟨.registered "cn_03_002", "2019-11-01", 42, "2"⟩
                quotation := "转让注册商标的，商标注册人对其在同一种商品上注册的近似的商标，或者在类似商品上注册的相同或者近似的商标，应当一并转让。" }
    methods := [.literal]
    conclusion := "同一注册人的另一商标符合任一明列组合时，应当一并转让。"
    scopeNote := "仅检查本款明列组合。未命中不能推出可以单独转让，实施条例第31条第2款有独立的补正规则。"
    externalFacts := ["注册人身份，同种与类似商品、相同与近似商标的认定。不能以相同成立自动否定近似。"] }
  transferTogether

@[legal_auxiliary "三值析取为成立的真值表，不涉及商标判断"]
private theorem eitherEstablished (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem together_iff (o g h m n : FactStatus) :
    transferTogether o g h m n = .established ↔ o = .established ∧
      ((g = .established ∧ n = .established) ∨
       (h = .established ∧ (m = .established ∨ n = .established))) := by
  simp only [transferTogether, FactStatus.and_eq_established_iff, eitherEstablished]

theorem similar_goods_same_mark (g n : FactStatus) :
    transferTogether .established g .established .established n = .established := by
  cases g <;> cases n <;> decide

theorem distinct_owner (g h m n : FactStatus) :
    transferTogether .negated g h m n = .negated := by
  unfold transferTogether
  generalize (g.and n).or (h.and (m.or n)) = f
  cases f <;> decide

example : transferTogether .established .established .negated .negated .undetermined =
    .undetermined ∧
    transferTogether .established .established .negated .negated .established =
    .established := by decide

/-- 第42条第3款。本款不予核准并书面通知申请人、说明理由的触发条件。 -/
@[legal_model] def refusalDue (likelyConfusion otherAdverseImpact : FactStatus) : FactStatus :=
  likelyConfusion.or otherAdverseImpact

@[legal_model] def refusalRule := LegalModel.mk
  { source := { provision := ⟨.registered "cn_03_002", "2019-11-01", 42, "3"⟩
                quotation := "对容易导致混淆或者有其他不良影响的转让，商标局不予核准，书面通知申请人并说明理由。" }
    methods := [.literal]
    conclusion := "容易导致混淆或有其他不良影响任一成立，即触发本款拒绝核准及书面通知并说明理由的义务。"
    scopeNote := "未触发本款不能推出应予核准。"
    externalFacts := ["混淆可能性和其他不良影响的评价。"] }
  refusalDue

theorem refusal_iff (c a : FactStatus) :
    refusalDue c a = .established ↔ c = .established ∨ a = .established :=
  eitherEstablished c a

theorem complete_but_refused (c : FactStatus) :
    formalities .established .established = .established ∧
    refusalDue c .established = .established := by cases c <;> decide

/-- 第42条第4款。评价日相对于本次核准转让的公告日。尚无公告与公告事实待核分开输入。
判定是否已到达受让人取得专用权的起点，后续失效另核。 -/
@[legal_model] def acquisitionReached (approved announced : FactStatus)
    (asOfVsNotice : Option Ordering) : FactStatus :=
  approved.and (announced.and (match asOfVsNotice with
    | none => .undetermined
    | some .lt => .negated
    | some .eq | some .gt => .established))

@[legal_model] def acquisitionRule := LegalModel.mk
  { source := { provision := ⟨.registered "cn_03_002", "2019-11-01", 42, "4"⟩
                quotation := "转让注册商标经核准后，予以公告。受让人自公告之日起享有商标专用权。" }
    methods := [.literal]
    conclusion := "须有核准及该次核准转让的公告，评价日达到公告日即已到本款起点。"
    scopeNote := "只核对取得起点，不认定此后权利是否继续有效。"
    assumptions := ["评价日与公告日按同一日历比较。公告日不明或尚无公告时不提供顺序。"]
    externalFacts := ["核准事实、对应的正式公告及评价日相对公告日的顺序。"] }
  acquisitionReached

theorem acquisition_iff (a p : FactStatus) (t : Option Ordering) :
    acquisitionReached a p t = .established ↔ a = .established ∧
      p = .established ∧ (t = some .eq ∨ t = some .gt) := by
  simp only [acquisitionReached, FactStatus.and_eq_established_iff]
  cases t with
  | none => simp
  | some d => cases d <;> simp

theorem approval_alone :
    acquisitionReached .established .negated none = .negated ∧
    acquisitionReached .established .undetermined none = .undetermined ∧
    acquisitionReached .established .established none = .undetermined := by decide

theorem notice_day :
    acquisitionReached .established .established (some .lt) = .negated ∧
    acquisitionReached .established .established (some .eq) = .established := by decide

/-- 第43条第2款。已确认经许可在商品上使用他人注册商标，核对两项标注。 -/
@[legal_model] def labellingComplete (licenseeName goodsOrigin : FactStatus) : FactStatus :=
  licenseeName.and goodsOrigin

@[legal_model] def labellingRule := LegalModel.mk
  { source := { provision := ⟨.registered "cn_03_002", "2019-11-01", 43, "2"⟩
                quotation := "经许可使用他人注册商标的，必须在使用该注册商标的商品上标明被许可人的名称和商品产地。" }
    methods := [.literal]
    conclusion := "已确认经许可在商品上使用的，须同时标明被许可人名称和商品产地。"
    scopeNote := "只检查本款的商品标注，不据此认定许可或备案。"
    externalFacts := ["商品上实际标注的名称、产地是否符合要求。"] }
  labellingComplete

theorem labelling_iff (n o : FactStatus) :
    labellingComplete n o = .established ↔ n = .established ∧ o = .established :=
  FactStatus.and_eq_established_iff n o

/-- 第43条第3款。是否触发本款不得对抗的限制。第三项指相对人属善意第三人。 -/
@[legal_model] def oppositionBar (licence recorded goodFaithThirdParty : FactStatus) :
    FactStatus := licence.and (recorded.not.and goodFaithThirdParty)

@[legal_model] def recordingRule := LegalModel.mk
  { source := { provision := ⟨.registered "cn_03_002", "2019-11-01", 43, "3"⟩
                quotation := "许可他人使用其注册商标的，许可人应当将其商标使用许可报商标局备案，由商标局公告。商标使用许可未经备案不得对抗善意第三人。" }
    methods := [.literal]
    conclusion := "已许可而未经备案时，对善意第三人触发本款不得对抗的限制。"
    scopeNote := "许可人备案义务不以存在善意第三人为条件。本模型只核对第二句，不能推出合同无效或反向确认可对抗。"
    externalFacts := ["注册商标使用许可、相关时点备案状态及相对人的善意第三人身份。"] }
  oppositionBar

theorem opposition_iff (l r t : FactStatus) :
    oppositionBar l r t = .established ↔
      l = .established ∧ r = .negated ∧ t = .established := by
  cases l <;> cases r <;> cases t <;> decide

theorem unrecorded_pending :
    oppositionBar .established .negated .undetermined = .undetermined ∧
    oppositionBar .established .undetermined .established = .undetermined := by decide

/-- 许可未备案却已完整标注，与许可已备案却漏标产地，都须分项核对。 -/
theorem independent_checks :
    (oppositionBar .established .negated .established = .established ∧
     labellingComplete .established .established = .established) ∧
    (oppositionBar .established .established .established = .negated ∧
     labellingComplete .established .negated = .negated) := by decide

end CnLaw.Semantics.TrademarkTransactions
