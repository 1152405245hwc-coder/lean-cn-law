import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国海警法》第四章 海上行政案件快速办理
2021-01-22 通过并公布，依第84条自 2021-02-01 施行。按全国目录施行日定位。
外交部所载主席令第七十一号及全文
https://www.mfa.gov.cn/wjb_673085/zzjg_673183/bjhysws_674671/bhflfg/hyfxzhxfl/202303/P020230313590000926661.pdf

先查第31条排除事由，再合并第30条第1款准入条件。
第30条第4款另查实际快速办理案件的处理决定时限，不由准入推断已选择程序。
不涉及第2、3款取证及笔录规则。
-/

namespace CnLaw.Semantics.Administrative.CoastGuard.Expedited
open CnLaw CnLaw.Organization

@[legal_source] def art31 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_073", "2021-02-01", ⟨31, 0⟩, "1"⟩
  quotation := "海上行政案件有下列情形之一，不适用快速办理：\n（一）依法应当适用听证程序的；\n（二）可能作出十日以上行政拘留处罚的；\n（三）有重大社会影响的；\n（四）可能涉嫌犯罪的；\n（五）其他不宜快速办理的。"

/-- 依次为法定听证、可能拘留达到门槛、重大社会影响、可能涉嫌犯罪和兜底事由。 -/
@[legal_model, legal_non_action] inductive Bar where
  | hearing | detention | impact | crime | other
  deriving DecidableEq

@[legal_model] def bars : LegalModel (List Bar) :=
  ⟨{ source := art31
     methods := [.literal]
     conclusion := "各项均能独立排除快速办理，末项保留开放判断。"
     scopeNote := "列全五项类别，不穷举不宜快速办理的事实。" },
   [.hearing, .detention, .impact, .crime, .other]⟩

@[legal_model] def barMapping : LegalModel.EnumerationMapping bars where
  entries := [("依法应当适用听证程序", [.hearing]), ("可能作出十日以上行政拘留处罚", [.detention]),
              ("有重大社会影响", [.impact]), ("可能涉嫌犯罪", [.crime]), ("其他不宜快速办理", [.other])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 同一海上行政案件的事前评估。已知不可能拘留记零日，可能上限未核定记 none。 -/
@[legal_model] structure Risks where
  hearingRequired : FactStatus
  maxPossibleDays : Option Nat
  majorImpact : FactStatus
  possibleCrime : FactStatus
  otherwiseUnsuitable : FactStatus

/-- 逐项核查，第二项取可能判处的最高日数，不用最终实处日数。 -/
@[legal_model] def applies (r : Risks) : Bar → FactStatus
  | .hearing => r.hearingRequired
  | .detention => match r.maxPossibleDays with
    | none => .undetermined
    | some d => .ofBool (decide (10 ≤ d))
  | .impact => r.majorImpact
  | .crime => r.possibleCrime
  | .other => r.otherwiseUnsuitable

@[legal_model] def clearOfBars : LegalModel (Risks → FactStatus) :=
  ⟨{ source := art31
     methods := [.literal]
     conclusion := "任一项成立即排除，故须逐项否定才能通过。十日以上含十日。"
     scopeNote := "通过排除检查不能单独确立快速办理资格。"
     assumptions := ["以个案可能作出的最高行政拘留日数表示是否可能达到十日，无拘留可能记零。"]
     externalFacts := ["法定听证要求、拘留可能范围、重大影响、可能涉罪及其他不宜情形分别核定。"] },
   fun r => FactStatus.all (bars.expected.map fun b => (applies r b).not)⟩

/-- 不论其余事实是否查清，任何一项成立都足以否定通过。 -/
theorem any_bar_blocks (r : Risks) (b : Bar) (h : applies r b = .established) :
    clearOfBars.expected r = .negated := by
  have blocked (x : FactStatus) : x.and .negated = .negated := by cases x <;> rfl
  change FactStatus.all [(applies r .hearing).not, (applies r .detention).not,
    (applies r .impact).not, (applies r .crime).not, (applies r .other).not] = _
  have stop (x : FactStatus) : FactStatus.negated.and x = .negated := rfl
  cases b <;> simp only [h, FactStatus.all, FactStatus.not, blocked, stop]

/-- 其余四项均排除时，可能拘留日数的完整边界，包括未核定。 -/
theorem detention_boundary (d : Option Nat) :
    clearOfBars.expected ⟨.negated, d, .negated, .negated, .negated⟩ =
      match d with
      | none => .undetermined
      | some n => if n < 10 then .established else .negated := by
  cases d with
  | none => rfl
  | some n =>
    by_cases h : 10 ≤ n
    · simp [clearOfBars, bars, applies, h, Nat.not_lt.mpr h, FactStatus.all,
        FactStatus.ofBool, FactStatus.not, FactStatus.and]
    · simp [clearOfBars, bars, applies, h, Nat.lt_of_not_ge h, FactStatus.all,
        FactStatus.ofBool, FactStatus.not, FactStatus.and]

@[legal_source] def art30p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_073", "2021-02-01", ⟨30, 0⟩, "1"⟩
  quotation := "对不适用当场处罚，但事实清楚，当事人自愿认错认罚，且对违法事实和法律适用没有异议的海上行政案件，海警机构征得当事人书面同意后，可以通过简化取证方式和审核审批等措施快速办理。"

/-- 当场处罚的可适用性、事实清楚、自愿认错认罚、两类异议、书面同意各自核定。 -/
@[legal_model] structure CaseFacts where
  onSpotApplicable : FactStatus
  factsClear : FactStatus
  voluntaryAdmissionAndAcceptance : FactStatus
  factualObjection : FactStatus
  legalObjection : FactStatus
  writtenConsent : FactStatus
  risks : Risks

@[legal_model] def eligible : LegalModel (CaseFacts → FactStatus) :=
  ⟨{ source := art30p1
     methods := [.literal, .systematic]
     supporting := [⟨art31, .relatedProvision, "同版第31条任一排除事由优先阻却许可。"⟩]
     conclusion := "不适用当场处罚区别于未实际当场处罚。无异议须兼及事实与法律，书面同意独立于认错认罚。"
     scopeNote := "仅判断海警机构对海上行政案件的快速办理许可，不强制选择。"
     externalFacts := ["当场处罚适用性须综合其他规定核定，另查事实清楚程度、当事人意思表示和各排除事由。"] },
   fun c => FactStatus.all [c.onSpotApplicable.not, c.factsClear,
     c.voluntaryAdmissionAndAcceptance, c.factualObjection.not, c.legalObjection.not,
     c.writtenConsent, clearOfBars.expected c.risks]⟩

/-- 许可成立要求所有正面要件齐备并逐项排除第31条各事由。 -/
theorem eligible_iff (c : CaseFacts) :
    eligible.expected c = .established ↔
      c.onSpotApplicable = .negated ∧ c.factsClear = .established ∧
      c.voluntaryAdmissionAndAcceptance = .established ∧ c.factualObjection = .negated ∧
      c.legalObjection = .negated ∧ c.writtenConsent = .established ∧
      ∀ b : Bar, applies c.risks b = .negated := by
  have neg (x : FactStatus) : x.not = .established ↔ x = .negated := by cases x <;> decide
  have exhaustive (p : Bar → Prop) : (∀ b, p b) ↔
      p .hearing ∧ p .detention ∧ p .impact ∧ p .crime ∧ p .other :=
    ⟨fun h => ⟨h _, h _, h _, h _, h _⟩, by
      rintro ⟨a,b,c',d,e⟩ x
      cases x <;> assumption⟩
  rw [exhaustive]
  simp [eligible, clearOfBars, bars, FactStatus.all, FactStatus.and_eq_established_iff, neg]

-- 其他条件不变，十日即排除；欠缺书面同意或法律适用有异议亦不能快速办理。
example :
    let r : Risks := ⟨.negated, some 9, .negated, .negated, .negated⟩
    let c : CaseFacts := ⟨.negated, .established, .established, .negated, .negated, .established, r⟩
    eligible.expected c = .established ∧
    eligible.expected {c with risks := {r with maxPossibleDays := some 10}} = .negated ∧
    eligible.expected {c with risks := {r with maxPossibleDays := none}} = .undetermined ∧
    eligible.expected {c with writtenConsent := .negated} = .negated ∧
    eligible.expected {c with legalObjection := .established} = .negated := by decide

@[legal_source] def art30p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_073", "2021-02-01", ⟨30, 0⟩, "4"⟩
  quotation := "对快速办理的海上行政案件，海警机构应当在当事人到案后四十八小时内作出处理决定。"

/-- 已快速办理且已有处理决定的案件。输入为依法计入期间的秒数，未核定时不判断迟延。 -/
@[legal_model] def timely : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := art30p4
     methods := [.literal]
     conclusion := "到案触发时限，作出决定为终点，四十八小时内包含上限。"
     scopeNote := "仅检查决定是否及时，不判断程序选择是否合法或逾期后果。"
     assumptions := ["一小时折合3600秒。"]
     externalFacts := ["当事人到案至海警机构作出处理决定之间依法计入的秒数由外部核定。"] },
   fun elapsed => match elapsed with
   | none => .undetermined
   | some s => .ofBool (decide (s ≤ 48 * 3600))⟩

theorem late_iff (s : Nat) : timely.expected (some s) = .negated ↔ 172800 < s := by
  simp [timely, FactStatus.ofBool]
  split <;> simp_all <;> omega

theorem timing_unknown_iff (elapsed : Option Nat) :
    timely.expected elapsed = .undetermined ↔ elapsed = none := by
  cases elapsed with
  | none => decide
  | some s =>
    simp [timely, FactStatus.ofBool]
    split <;> simp

example : timely.expected (some 172799) = .established ∧
    timely.expected (some 172800) = .established ∧
    timely.expected (some 172801) = .negated := by decide

end CnLaw.Semantics.Administrative.CoastGuard.Expedited
