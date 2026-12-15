import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国电子商务法》平台知识产权纠纷
2018-08-31 通过，2019-01-01 施行。第42条第2、3款，第45条及第84条限期改正部分。
https://www.mofcom.gov.cn/zhrmghgdzswf/fg/art/2018/art_cc9187dd95cd40158552d78a610e8c29.html

同一平台、同一平台内经营者和同一涉案行为。先看通知、知情两条路径，再查责改，
最后单独判断发出错误通知者的加倍赔偿。仅核验所列条文要件，不累计赔偿。
-/

namespace CnLaw.Semantics.ECommerce.PlatformIP
open CnLaw CnLaw.Organization

/-- 均为截至核验时点的法律事实。通知须已依法发出并送达。
omitted 为依法应采取的必要措施仍未采取，lateAction 为措施已采取但依法认定迟延。
expanded 指可归因于该迟延或不作为的扩大损害。 -/
@[legal_model] structure Incident where
  infringement : FactStatus
  received : FactStatus
  knew : FactStatus
  shouldKnow : FactStatus
  omitted : FactStatus
  lateAction : FactStatus
  expanded : FactStatus

@[legal_source] def noticeText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_052", "2019-01-01", 42, "2"⟩
  quotation := "电子商务平台经营者接到通知后，应当及时采取必要措施，并将该通知转送平台内经营者；未及时采取必要措施的，对损害的扩大部分与平台内经营者承担连带责任。"

/-- 第42条第2款的措施要件，由本款扩大损害判断与第84条责改判断共用。
迟延采取与仍未采取分别录入，单独未转送通知不据此认定措施迟延。 -/
@[legal_model] def noticeFailure (e : Incident) : FactStatus :=
  e.received.and (e.omitted.or e.lateAction)

@[legal_model] def expansionJoint : LegalModel (Incident → FactStatus) :=
  ⟨{ source := noticeText
     methods := [.literal]
     conclusion := "收到通知后迟延采取或仍未采取必要措施，按通知路径核验对损害扩大部分的连带责任。"
     scopeNote := "限已认定平台内经营者侵权及可归责的扩大部分，不涉及原始损害。单独未转送通知不等于未采取措施。"
     externalFacts := ["有效通知的接收、措施的必要性与及时性、侵权及因果关系须独立核实，不从接到通知推定侵权。"] },
   fun e => (noticeFailure e).and (e.infringement.and e.expanded)⟩

@[legal_auxiliary "三值析取的成立条件"]
private theorem or_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem expansion_iff (e : Incident) :
    expansionJoint.expected e = .established ↔
      (e.received = .established ∧
        (e.omitted = .established ∨ e.lateAction = .established)) ∧
      e.infringement = .established ∧ e.expanded = .established := by
  simp only [expansionJoint, noticeFailure, FactStatus.and_eq_established_iff, or_iff]

/-- 无可归责的扩大部分，并不消灭接到通知后的措施义务。 -/
theorem no_expansion (e : Incident) :
    expansionJoint.expected {e with expanded := .negated} = .negated ∧
    noticeFailure {e with expanded := .negated} = noticeFailure e := by
  have hn (a : FactStatus) : a.and .negated = .negated := by cases a <;> rfl
  exact ⟨by simp only [expansionJoint, hn], rfl⟩

@[legal_source] def knowledgeText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_052", "2019-01-01", 45, "1"⟩
  quotation := "电子商务平台经营者知道或者应当知道平台内经营者侵犯知识产权的，应当采取删除、屏蔽、断开链接、终止交易和服务等必要措施；未采取必要措施的，与侵权人承担连带责任。"

@[legal_model] def knowledgeJoint : LegalModel (Incident → FactStatus) :=
  ⟨{ source := knowledgeText
     methods := [.literal]
     conclusion := "侵权已成立且平台知道或应当知道，未采取必要措施时进入本条连带责任路径。"
     scopeNote := "仅核验未采取分支，不以事后采取当然消灭在先责任，也不确定赔偿数额。"
     externalFacts := ["侵权、实际知道、应当知道及未采取措施分别认定。"] },
   fun e => (e.infringement.and (e.knew.or e.shouldKnow)).and e.omitted⟩

theorem knowledge_iff (e : Incident) :
    knowledgeJoint.expected e = .established ↔
      (e.infringement = .established ∧
       (e.knew = .established ∨ e.shouldKnow = .established)) ∧
      e.omitted = .established := by
  simp only [knowledgeJoint, FactStatus.and_eq_established_iff, or_iff]

/-- 单独改变是否应知，既无通知也无实际知道的案件仍可进入第45条。 -/
theorem without_notice (constructive growth : FactStatus) :
    let e : Incident := ⟨.established, .negated, .negated, constructive,
                         .established, .negated, growth⟩
    expansionJoint.expected e = .negated ∧ knowledgeJoint.expected e = constructive := by
  cases constructive <;> exact ⟨rfl, rfl⟩

/-- 已采取但迟延，与截至核验时点仍未采取的输入分开。 -/
theorem late_only (growth actual constructive : FactStatus) :
    let e : Incident := ⟨.established, .established, actual, constructive,
                         .negated, .established, growth⟩
    expansionJoint.expected e = growth ∧ knowledgeJoint.expected e = .negated := by
  have hn (a : FactStatus) : a.and .negated = .negated := by cases a <;> rfl
  exact ⟨by cases growth <;> rfl, hn _⟩

@[legal_source] def orderText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_052", "2019-01-01", 84, "1"⟩
  quotation := "电子商务平台经营者违反本法第四十二条、第四十五条规定，对平台内经营者实施侵犯知识产权行为未依法采取必要措施的，由有关知识产权行政部门责令限期改正；逾期不改正的，处五万元以上五十万元以下的罚款；情节严重的，处五十万元以上二百万元以下的罚款。"

@[legal_model] def orderCorrection : LegalModel (Incident → FactStatus → FactStatus) :=
  ⟨{ source := orderText
     supporting := [⟨noticeText, .relatedProvision, "接到通知后的必要措施。"⟩,
                    ⟨knowledgeText, .relatedProvision, "知情后未采取必要措施。"⟩]
     methods := [.literal, .systematic]
     conclusion := "按两条措施义务分别可触发的读法，另核实侵权及未依法采取措施。"
     scopeNote := "限知识产权行政部门的责改入口，不推定迟延必然构成本条违法，不判断罚款。"
     externalFacts := ["对该侵权行为未依法采取必要措施的行政认定单独输入。"] },
   fun e unlawful => (e.infringement.and unlawful).and
     ((noticeFailure e).or (knowledgeJoint.expected e))⟩

theorem order_iff (e : Incident) (u : FactStatus) :
    orderCorrection.expected e u = .established ↔
      (e.infringement = .established ∧ u = .established) ∧
      (noticeFailure e = .established ∨ knowledgeJoint.expected e = .established) := by
  simp only [orderCorrection, FactStatus.and_eq_established_iff, or_iff]

theorem order_independent_of_growth (e : Incident) (u g : FactStatus) :
    orderCorrection.expected {e with expanded := g} u = orderCorrection.expected e u := rfl

/-- 即使没有扩大损害，行政认定未定与成立仍有差别。 -/
theorem order_without_expansion (u : FactStatus) :
    let e : Incident := ⟨.established, .established, .negated, .negated,
                         .established, .negated, .negated⟩
    expansionJoint.expected e = .negated ∧ knowledgeJoint.expected e = .negated ∧
      orderCorrection.expected e u = u := by
  cases u <;> decide

@[legal_source] def mistakeText : LawSource.SourceText where
  provision := ⟨.registered "cn_05_052", "2019-01-01", 42, "3"⟩
  quotation := "因通知错误造成平台内经营者损害的，依法承担民事责任。恶意发出错误通知，造成平台内经营者损失的，加倍承担赔偿责任。"

/-- 仅核算第二句的加倍数额。基数由外部依法认定，以分计。 -/
@[legal_model] def doubled : LegalModel
    (FactStatus → FactStatus → FactStatus → Option Nat → Option Nat) :=
  ⟨{ source := mistakeText
     methods := [.literal]
     conclusion := "错误、恶意和因此给平台内经营者造成的损失均成立时，按已核定正基数的两倍计算。"
     scopeNote := "无可核算结果不等于免除责任。首句一般责任与善意错误通知免责另核。"
     assumptions := ["加倍按基数的二倍总额表达，零基数不输出正赔偿额。"]
     externalFacts := ["通知错误、发出时恶意、因果损失及未加倍的赔偿基数逐项另核。"] },
   fun wrong malicious loss base =>
     if (wrong.and (malicious.and loss)) = .established then
       match base with
       | some (n + 1) => some (2 * (n + 1))
       | _ => none
     else none⟩

theorem doubled_iff (w m l : FactStatus) (b : Option Nat) (amount : Nat) :
    doubled.expected w m l b = some amount ↔
      w = .established ∧ m = .established ∧ l = .established ∧
      ∃ n, b = some (n + 1) ∧ amount = 2 * (n + 1) := by
  by_cases h : w = .established ∧ m = .established ∧ l = .established
  · rcases h with ⟨rfl, rfl, rfl⟩
    cases b with
    | none => simp [doubled, FactStatus.and]
    | some n => cases n <;> simp [doubled, FactStatus.and, eq_comm]
  · have hx : w.and (m.and l) ≠ .established := by
      simpa only [ne_eq, FactStatus.and_eq_established_iff] using h
    simp only [doubled, hx, ite_false, reduceCtorEq, false_iff]
    exact fun t => h ⟨t.1, t.2.1, t.2.2.1⟩

theorem missing_or_zero (w m l : FactStatus) :
    doubled.expected w m l none = none ∧ doubled.expected w m l (some 0) = none := by
  simp [doubled]

theorem no_malice_proof (w m l : FactStatus) (b : Option Nat) (h : m ≠ .established) :
    doubled.expected w m l b = none := by
  have hx : w.and (m.and l) ≠ .established :=
    fun e => h ((FactStatus.and_eq_established_iff _ _).mp
      ((FactStatus.and_eq_established_iff _ _).mp e).2).1
  simp [doubled, hx]

theorem double_conserves_base (w m l : FactStatus) (n amount : Nat)
    (h : doubled.expected w m l (some n) = some amount) :
    0 < n ∧ amount = n + n ∧ n < amount := by
  obtain ⟨_, _, _, j, hj, ha⟩ := (doubled_iff _ _ _ _ _).mp h
  simp only [Option.some.injEq] at hj
  omega

example : doubled.expected .established .established .established (some 1) = some 2 ∧
    doubled.expected .established .undetermined .established (some 1) = none := by decide

example :
    let e : Incident := ⟨.established, .negated, .negated, .established,
      .established, .negated, .undetermined⟩
    expansionJoint.expected e = .negated ∧ knowledgeJoint.expected e = .established ∧
    orderCorrection.expected e .established = .established := by decide

end CnLaw.Semantics.ECommerce.PlatformIP
