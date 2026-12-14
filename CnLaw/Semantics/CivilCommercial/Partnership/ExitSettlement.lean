import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.NumericBounds

/-!
# 普通合伙企业除名、退伙结算及财产不足

《中华人民共和国合伙企业法》2006-08-27 修订、2007-06-01 施行，第49、51、54条。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_28f19c7b1d204e69a131292d0b793078.html

只处理普通合伙企业。核验除名通知、结算时点和扣减，不重做第53条对外债务责任。
事实待核不作否定。资产、债务、份额价值和赔偿额按分传入，不以出资额替代份额价值。
-/

namespace CnLaw.Semantics.Partnership.ExitSettlement
open CnLaw CnLaw.Organization CnLaw.Semantics.ComparisonConditions

/-- 正常书面通知路径。决议已依法作出以第49条第1款为准；
收到通知日期不同于作出决议日期。距接到通知的日数依适用期间规则核定。
第二项只核有异议者的起诉窗口，不判断实际起诉或法院处理。 -/
@[legal_model] def removal (resolved received : FactStatus) (days : Option Nat) :=
  let exit := resolved.and received
  let window := match days with
    | none => FactStatus.undetermined
    | some n => FactStatus.ofBool
        ((⟨.le, 30, .calendarDay, ⟨"接到书面除名通知", "依法核定"⟩⟩ : Bound).holds n)
  (exit, exit.and window)

@[legal_model] def removalRule := LegalModel.mk
  { source := ⟨⟨.registered "cn_03_012", "2007-06-01", 49, "2"⟩,
      "对合伙人的除名决议应当书面通知被除名人。被除名人接到除名通知之日，除名生效，被除名人退伙。"⟩
    methods := [.literal, .systematic]
    supporting := [⟨⟨⟨.registered "cn_03_012", "2007-06-01", 49, "3"⟩,
      "被除名人对除名决议有异议的，可以自接到除名通知之日起三十日内，向人民法院起诉。"⟩,
      .relatedProvision, "异议起诉期间同样从接到通知起算。"⟩]
    conclusion := "依法决议后的书面通知到达即触发退伙，不等到异议期结束。窗口届满也不回转退伙。"
    scopeNote := "决议须另核法定事由与其他合伙人一致同意。其他送达方式的效力及诉讼结果另查。"
    externalFacts := ["除名决议的合法成立、书面通知收讫、期间起算及顺延后的日数。"] }
  removal

theorem effective_iff (r n : FactStatus) (d : Option Nat) :
    (removal r n d).1 = .established ↔ r = .established ∧ n = .established :=
  FactStatus.and_eq_established_iff r n

theorem objection_window_iff (r n : FactStatus) (d : Nat) :
    (removal r n (some d)).2 = .established ↔
      (r = .established ∧ n = .established) ∧ d ≤ 30 := by
  rw [removal, FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff]
  by_cases h : d ≤ 30 <;> simp [Bound.holds, h, FactStatus.ofBool]

theorem unknown_count (r n : FactStatus) :
    removal r n none = (r.and n, (r.and n).and .undetermined) := by rfl

theorem missing_count :
    removal .established .established none = (.established, .undetermined) ∧
    removal .established .negated none = (.negated, .negated) ∧
    removal .established .undetermined none = (.undetermined, .undetermined) := by decide

theorem notice_day_edges :
    removal .established .established (some 0) = (.established, .established) ∧
    removal .established .established (some 30) = (.established, .established) ∧
    removal .established .established (some 31) = (.established, .negated) := by decide

/-- 只问退伙时是否有未了事务及这些事务现在是否全部了结。 -/
@[legal_model] def ready (exited openAtExit finished : FactStatus) : FactStatus :=
  exited.and (openAtExit.not.or finished)

/-- 份额价值为退伙时基准、依适用规则核定的非负可退额，损害赔偿责任及金额已核定。
两项分别为扣后可退额、此份额未能抵扣的赔偿数额。后项不裁断另行追偿。 -/
@[legal_model] def offset (share damages : Nat) := (share - damages, damages - share)

/-- 未到结算时点或时点待查，均不输出零元账单。原因另见 ready。 -/
@[legal_model] def statement (exited openAtExit finished : FactStatus) (share damages : Nat) :=
  if ready exited openAtExit finished = .established then some (offset share damages) else none

@[legal_model] def settlementRule := LegalModel.mk
  { source := ⟨⟨.registered "cn_03_012", "2007-06-01", 51, "1"⟩,
      "合伙人退伙，其他合伙人应当与该退伙人按照退伙时的合伙企业财产状况进行结算，退还退伙人的财产份额。退伙人对给合伙企业造成的损失负有赔偿责任的，相应扣减其应当赔偿的数额。"⟩
    methods := [.literal, .systematic]
    supporting := [⟨⟨⟨.registered "cn_03_012", "2007-06-01", 51, "2"⟩,
      "退伙时有未了结的合伙企业事务的，待该事务了结后进行结算。"⟩,
      .relatedProvision, "未了事务决定须否等待，估值仍以退伙时为准。"⟩]
    conclusion := "退伙已生效且无须再等未了事务，才按已核定的退伙时财产状况结算并扣减应赔额。"
    scopeNote := "对退伙时财产状况的核定包括未了事务的处理影响。不核算原始份额和另行追偿，不选定返还形式。"
    externalFacts := ["退伙效力、退出时未了事务及其了结情况、按分核定的可退份额和应赔额。"] }
  (ready, offset, statement)

theorem ready_iff (x o f : FactStatus) :
    ready x o f = .established ↔ x = .established ∧ (o = .negated ∨ f = .established) := by
  cases x <;> cases o <;> cases f <;> decide

theorem not_received (r o f : FactStatus) (s d : Nat) :
    statement (removal r .negated none).1 o f s d = none := by
  cases r <;> rfl

theorem wait_for_unfinished (s d : Nat) :
    statement .established .established .negated s d = none ∧
    statement .established .established .undetermined s d = none ∧
    statement .established .established .established s d = some (offset s d) := by exact ⟨rfl, rfl, rfl⟩

theorem statement_iff (x o f : FactStatus) (s d a b : Nat) :
    statement x o f s d = some (a, b) ↔
      (x = .established ∧ (o = .negated ∨ f = .established)) ∧ a = s - d ∧ b = d - s := by
  by_cases h : ready x o f = .established <;>
    simp [statement, h, ← ready_iff, offset, eq_comm]

theorem books_balance (s d : Nat) :
    (offset s d).1 + min s d = s ∧ (offset s d).2 + min s d = d := by
  simp only [offset]
  omega

theorem exclusive_residuals (s d : Nat) :
    (offset s d).1 = 0 ∨ (offset s d).2 = 0 := by
  simp only [offset]
  omega

theorem refund_positive_iff (s d : Nat) : 0 < (offset s d).1 ↔ d < s := by
  simp only [offset]
  omega

theorem payout_edges :
    statement .established .negated .undetermined 100 99 = some (1, 0) ∧
    statement .established .negated .undetermined 100 100 = some (0, 0) ∧
    statement .established .negated .undetermined 100 101 = some (0, 1) := by decide

/-- 比较的是退伙时企业的全部财产和债务，不能用个人份额与应赔额作比较。 -/
@[legal_model] def shareLoss (exited : FactStatus) (assets debts : Nat) : FactStatus :=
  exited.and (.ofBool (decide (assets < debts)))

@[legal_model] def lossRule := LegalModel.mk
  { source := ⟨⟨.registered "cn_03_012", "2007-06-01", 54, "1"⟩,
      "合伙人退伙时，合伙企业财产少于合伙企业债务的，退伙人应当依照本法第三十三条第一款的规定分担亏损。"⟩
    methods := [.literal]
    conclusion := "退伙时资产严格低于债务，触发本条的亏损分担。资产等于债务时未触发本条。"
    scopeNote := "不计算第33条第1款分担比例，不排除其他责任。"
    externalFacts := ["退伙效力、退伙时企业的资产与债务总额，单位为分。"] }
  shareLoss

theorem shareLoss_iff (x : FactStatus) (a b : Nat) :
    shareLoss x a b = .established ↔ x = .established ∧ a < b := by
  unfold shareLoss
  rw [FactStatus.and_eq_established_iff]
  by_cases h : a < b <;> simp [FactStatus.ofBool, h]

theorem no_shortfall_at_equality (x : FactStatus) (a : Nat) :
    shareLoss x a a = .negated := by
  cases x <;> simp [shareLoss, FactStatus.ofBool, FactStatus.and]

theorem loss_while_waiting (a s d : Nat) :
    shareLoss .established a (a + 1) = .established ∧
    statement .established .established .negated s d = none := by
  simp [shareLoss, FactStatus.ofBool, statement, ready, FactStatus.not, FactStatus.or, FactStatus.and]

end CnLaw.Semantics.Partnership.ExitSettlement
