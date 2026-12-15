import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 企业破产法第67、68条 · 债权人委员会的组成、监督与法院决定
《中华人民共和国企业破产法》2006-08-27 通过，2007-06-01 施行。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_d60b9e67b65240e4a739143cca5b57a6.html

对同一届委员会、同一事项、同一相对人逐次核对。名册、授权范围、表决、
监督遭拒和期间依据分别举证。成员资格欠缺不在此推导既往行为当然无效。
-/

namespace CnLaw.Semantics.Bankruptcy.CreditorsCommittee
open CnLaw CnLaw.Organization

/-- 对已经查清的完整名册按席位归类。兼具多种身份者只按本次席位计一次。
other 是不能归入前三类的席位；身份不明时不能把未查明者当作零人。 -/
@[legal_model] structure Seats where
  creditors : Nat
  employees : Nat
  unionReps : Nat
  other : Nat

@[legal_source] def membership : LawSource.SourceText where
  provision := ⟨.registered "cn_03_020", "2007-06-01", 67, "1"⟩
  quotation := "债权人会议可以决定设立债权人委员会。债权人委员会由债权人会议选任的债权人代表和一名债务人的职工代表或者工会代表组成。债权人委员会成员不得超过九人。"

@[legal_model] def composition : LegalModel (Seats → Bool) :=
  ⟨{ source := membership
     methods := [.literal, .systematic]
     conclusion := "须含债权人代表。职工代表或工会代表合占一席，计入全体九人的上限。"
     scopeNote := "只判断名册的席位结构。职工一方的单个名额适用于两种代表中的任一种。"
     externalFacts := ["名册完整、身份无重复，每人的代表资格和本次所占席位已经查清。"] },
   fun s => decide (0 < s.creditors ∧ s.employees + s.unionReps = 1 ∧ s.other = 0 ∧
      s.creditors + s.employees + s.unionReps + s.other ≤ 9)⟩

theorem seat_limits (s : Seats) :
    composition.expected s = true ↔
      1 ≤ s.creditors ∧ s.creditors ≤ 8 ∧ s.other = 0 ∧
        ((s.employees = 1 ∧ s.unionReps = 0) ∨ (s.employees = 0 ∧ s.unionReps = 1)) := by
  simp only [composition, decide_eq_true_eq]
  omega

theorem substitution (s : Seats) :
    composition.expected {s with employees := s.unionReps, unionReps := s.employees} =
      composition.expected s := by
  apply Bool.eq_iff_iff.mpr
  rw [seat_limits, seat_limits]
  dsimp
  omega

theorem two_labor_seats (n : Nat) :
    composition.expected ⟨n, 1, 1, 0⟩ = false := by
  simp [composition]

/-- 不以“可以设立”代替实际决议，不以口头认可代替书面决定。 -/
@[legal_model] def formation :
    LegalModel (Option Seats → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_020", "2007-06-01", 67, "2"⟩,
        "债权人委员会成员应当经人民法院书面决定认可。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨membership, .relatedProvision, "设立决议、债权人代表选任及席位构成。"⟩]
     conclusion := "分别核对会议决定设立、会议选任债权人代表、人数构成以及人民法院对成员的书面认可。"
     scopeNote := "结论仅指所列要件是否备齐。名册待查不作空名册处理。"
     externalFacts := ["设立决议、选任和覆盖全体成员的法院书面决定均须独立查明。"] },
   fun roster decided elected written =>
     (decided.and (elected.and written)).and
       (match roster with
        | none => .undetermined
        | some s => .ofBool (composition.expected s))⟩

theorem formation_iff (roster : Option Seats) (d e w : FactStatus) :
    formation.expected roster d e w = .established ↔
      (d = .established ∧ e = .established ∧ w = .established) ∧
      ∃ s, roster = some s ∧ composition.expected s = true := by
  cases roster with
  | none => simp [formation, FactStatus.and_eq_established_iff]
  | some s =>
    simp only [formation, FactStatus.and_eq_established_iff]
    cases h : composition.expected s <;> simp [FactStatus.ofBool, h]

theorem no_written_recognition (r : Option Seats) (d e : FactStatus) :
    formation.expected r d e .negated = .negated := by
  cases e <;> cases d <;> rfl

theorem missing_roster (w : FactStatus) :
    formation.expected none .established .established w =
      (if w = .negated then .negated else .undetermined) := by
  cases w <;> rfl

/-- 当事人是否为管理人、债务人的有关人员分别核验；执行职务与事项范围也分别核验。 -/
@[legal_model] structure Matter where
  onDuty : FactStatus
  inScope : FactStatus
  administrator : FactStatus
  relevantDebtorPersonnel : FactStatus

@[legal_model] def information : LegalModel (Matter → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_020", "2007-06-01", 68, "2"⟩,
        "债权人委员会执行职务时，有权要求管理人、债务人的有关人员对其职权范围内的事务作出说明或者提供有关文件。"⟩
     methods := [.literal, .systematic]
     conclusion := "执行职务时，可就职权内的事务向管理人或债务人的有关人员要求说明或提供有关文件。"
     scopeNote := "按一个合法履职的委员会的一项要求核对。仅有知情愿望或资料相关性不足以证明有权。"
     externalFacts := ["本次履职、相对人身份、事项是否属于第68条第1款的职权及相应授权效力。"] },
   fun m => (m.onDuty.and m.inScope).and (m.administrator.or m.relevantDebtorPersonnel)⟩

theorem information_iff (m : Matter) :
    information.expected m = .established ↔
      (m.onDuty = .established ∧ m.inScope = .established) ∧
      (m.administrator = .established ∨ m.relevantDebtorPersonnel = .established) := by
  simp only [information, FactStatus.and_eq_established_iff]
  cases m.administrator <;> cases m.relevantDebtorPersonnel <;> simp [FactStatus.or]

theorem unknown_remit (other : FactStatus) :
    information.expected ⟨.established, .undetermined, .established, other⟩ = .undetermined := rfl

@[legal_source] def refusal : LawSource.SourceText where
  provision := ⟨.registered "cn_03_020", "2007-06-01", 68, "3"⟩
  quotation := "管理人、债务人的有关人员违反本法规定拒绝接受监督的，债权人委员会有权就监督事项请求人民法院作出决定；人民法院应当在五日内作出决定。"

/-- 监督遭拒可包括拒交文件以外的情形，不把先行索取文件当作法定要件。 -/
@[legal_model] def recourse : LegalModel (Matter → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := refusal
     methods := [.literal, .systematic]
     conclusion := "就本次监督的违法拒绝产生请求权。第二项仅查委员会是否实际行使了本条请求权。"
     scopeNote := "相对人和履职范围沿用上款的核验，不限于曾有说明或文件要求的案件。"
     assumptions := ["只处理监督事项。其他事项上的提议权等不视为监督。"]
     externalFacts := ["违法拒绝接受监督须另证，不能仅由沉默推定。另查向法院实际提出本项请求。"] },
   fun m unlawful requested =>
     let right := (information.expected m).and unlawful
     (right, right.and requested)⟩

theorem request_right (m : Matter) (u r : FactStatus) :
    (recourse.expected m u r).1 = .established ↔
      information.expected m = .established ∧ u = .established := by
  simp [recourse, FactStatus.and_eq_established_iff]

theorem exercised_iff (m : Matter) (u r : FactStatus) :
    (recourse.expected m u r).2 = .established ↔
      (recourse.expected m u r).1 = .established ∧ r = .established := by
  exact FactStatus.and_eq_established_iff _ _

theorem request_not_presumed (m : Matter) (h : information.expected m = .established)
    (r : FactStatus) :
    recourse.expected m .established r = (.established, r) := by
  cases r <;> simp [recourse, h, FactStatus.and]

/-- 限法院决定义务已经触发的案件。起算事件、实际作出决定日和届满日顺延量
以同一日序计，须有经核定的期间依据；起算当日不计入五日。 -/
@[legal_model] def timeliness : LegalModel (Nat → Nat → Option Nat → Option Bool) :=
  ⟨{ source := refusal
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_03_020", "2007-06-01", 4, "1"⟩,
          "破产案件审理程序，本法没有规定的，适用民事诉讼法的有关规定。"⟩,
          .relatedProvision, "本法未另作规定的程序问题适用相应的民事诉讼法规则。"⟩,
       ⟨⟨⟨.registered "cn_09_003", "2024-01-01", 85, "2"⟩,
          "期间以时、日、月、年计算。期间开始的时和日，不计算在期间内。"⟩,
          .companionNorm, "限适用2023年修正文本、按日计期的案件。"⟩,
       ⟨⟨⟨.registered "cn_09_003", "2024-01-01", 85, "3"⟩,
          "期间届满的最后一日是法定休假日的，以法定休假日后的第一日为期间届满的日期。"⟩,
          .companionNorm, "仅就最后一日校正，不把期间中的所有休假日都扣除。"⟩]
     conclusion := "以五日为基准，决定日在依法校正后的届满日当天仍及时。"
     scopeNote := "适用于已有决定且按日计期的案件。未确定顺延量或日期倒置时不下结论。"
     assumptions := ["第4条转引的程序法适用及期间计算已核实，日序不是年月日拼接值。"]
     externalFacts := ["法院五日义务的法定起算点、决定作出日、届满日依法向后调整的天数（无顺延为零）。"] },
   fun start made extension => match extension with
     | none => none
     | some extra => if made < start then none else some (decide (made ≤ start + 5 + extra))⟩

theorem on_time_iff (s d : Nat) (e : Option Nat) :
    timeliness.expected s d e = some true ↔
      s ≤ d ∧ ∃ x, e = some x ∧ d ≤ s + 5 + x := by
  cases e <;> simp [timeliness] <;> split <;> simp_all <;> omega

theorem late_iff (s d : Nat) (e : Option Nat) :
    timeliness.expected s d e = some false ↔
      ∃ x, e = some x ∧ s + 5 + x < d := by
  cases e <;> simp [timeliness] <;> omega

theorem invalid_iff (s d : Nat) (e : Option Nat) :
    timeliness.expected s d e = none ↔ e = none ∨ d < s := by
  cases e <;> simp [timeliness]

theorem last_day (s x : Nat) :
    timeliness.expected s (s + 5 + x) (some x) = some true ∧
    timeliness.expected s (s + 6 + x) (some x) = some false := by
  simp [on_time_iff, late_iff] <;> omega

example : composition.expected ⟨8, 1, 0, 0⟩ = true ∧ composition.expected ⟨9, 0, 1, 0⟩ = false := by
  decide

example : formation.expected none .established .established .established = .undetermined := rfl

example : timeliness.expected 10 16 (some 0) = some false ∧
    timeliness.expected 10 16 (some 1) = some true := by decide

end CnLaw.Semantics.Bankruptcy.CreditorsCommittee
