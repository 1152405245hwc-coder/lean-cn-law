import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 公募基金份额持有人大会的召集、重新召集与表决

《中华人民共和国证券投资基金法》2015年4月24日修正并施行，第83至86条。
市场监管总局公开文本
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_f70635e95c74402c878c9f9a0a362c16.html

各阶段独立核对。份额用同一最小计量单位，分母、分子及计日数据须已核实。
缺失数值不能用零补齐。分母为零或分子超出分母时该比例待核。模型不判断决议效力。
-/
namespace CnLaw.Semantics.SecuritiesFunds.HolderMeeting
open CnLaw CnLaw.Organization

@[legal_auxiliary "命题判定转为三值事实时的成立条件"]
private theorem yes (p : Prop) [Decidable p] :
    FactStatus.ofBool (decide p) = .established ↔ p := by
  by_cases h : p <;> simp [h, FactStatus.ofBool]

@[legal_auxiliary "命题判定转为三值事实时的否定条件"]
private theorem no (p : Prop) [Decidable p] :
    FactStatus.ofBool (decide p) = .negated ↔ ¬ p := by
  by_cases h : p <;> simp [h, FactStatus.ofBool]

/-- 第83条第2款。对提出要求和自行召集两个环节分别查百分之十。 -/
@[legal_model] def tenth (total units : Nat) : FactStatus :=
  if total = 0 ∨ total < units then .undetermined else .ofBool (decide (total ≤ 10 * units))

/-- 两个环节各用相应基准的总份额与代表份额。
sameRequest 指已有就同一事项的召集要求。noneCalled 指法定前序主体均未召集。 -/
@[legal_model] def selfCall (requestedTotal requested callingTotal calling : Nat)
    (sameRequest noneCalled : FactStatus) : FactStatus :=
  (tenth requestedTotal requested).and
    (sameRequest.and (noneCalled.and (tenth callingTotal calling)))

@[legal_model] def selfCallRule := LegalModel.mk
  { source := { provision := ⟨.registered "cn_03_018", "2015-04-24", 83, "2"⟩
                quotation := "代表基金份额百分之十以上的基金份额持有人就同一事项要求召开基金份额持有人大会，而基金份额持有人大会的日常机构、基金管理人、基金托管人都不召集的，代表基金份额百分之十以上的基金份额持有人有权自行召集，并报国务院证券监督管理机构备案。" }
    methods := [.literal]
    conclusion := "提出要求及自行召集两处均含百分之十本数。还须同一事项且前序主体均不召集。"
    scopeNote := "只核自行召集权。须向国务院证券监督管理机构备案，未将完成备案作为权利产生条件。"
    assumptions := ["按两次出现的份额要求分别核对，不据此裁断两组成员是否必须完全相同。"]
    externalFacts := ["两次基准及代表份额、持有人资格及关联要求、事项同一性、已设日常机构及管理人和托管人是否均不召集。未设日常机构及前序程序另核。"] }
  (tenth, selfCall)

theorem tenth_iff (t n : Nat) :
    tenth t n = .established ↔ 0 < t ∧ n ≤ t ∧ t ≤ 10 * n := by
  unfold tenth
  split <;> simp [yes] <;> omega

theorem self_call_iff (a b c d : Nat) (s n : FactStatus) :
    selfCall a b c d s n = .established ↔
      (0 < a ∧ b ≤ a ∧ a ≤ 10 * b) ∧ s = .established ∧ n = .established ∧
      (0 < c ∧ d ≤ c ∧ c ≤ 10 * d) := by
  simp only [selfCall, FactStatus.and_eq_established_iff, tenth_iff]

theorem two_tenths :
    selfCall 100 10 100 10 .established .established = .established ∧
    selfCall 100 10 101 10 .established .established = .negated ∧
    selfCall 101 10 100 10 .established .established = .negated ∧
    selfCall 100 10 100 10 .established .undetermined = .undetermined := by decide

/-- 第84条。给定已经发布的公告。第一项查提前量及法定内容，第二项查特定事项禁投票。 -/
@[legal_model] def notice (leadDays : Nat) (complete itemAnnounced : FactStatus) :
    FactStatus × FactStatus :=
  ((FactStatus.ofBool (decide (30 ≤ leadDays))).and complete, itemAnnounced.not)

@[legal_model] def noticeRule := LegalModel.mk
  { source := { provision := ⟨.registered "cn_03_018", "2015-04-24", 84, "1"⟩
                quotation := "召开基金份额持有人大会，召集人应当至少提前三十日公告基金份额持有人大会的召开时间、会议形式、审议事项、议事程序和表决方式等事项。" }
    methods := [.literal]
    supporting := [⟨{ provision := ⟨.registered "cn_03_018", "2015-04-24", 84, "2"⟩
                      quotation := "基金份额持有人大会不得就未经公告的事项进行表决。" },
      .relatedProvision, "逐项检查是否触发未经公告不得表决的禁令。"⟩]
    conclusion := "至少提前三十日并公告完整事项。另查拟表决事项有无公告。"
    scopeNote := "不将公告晚一天自动视为事项未经公告，也不据此认定迟延无后果。"
    externalFacts := ["公告实际提前的法定日数、公告列明内容及其他要求是否完整、拟表决事项是否已经公告。"] }
  notice

theorem notice_iff (d : Nat) (c a : FactStatus) :
    ((notice d c a).1 = .established ↔ 30 ≤ d ∧ c = .established) ∧
    ((notice d c a).2 = .established ↔ a = .negated) := by
  cases a <;> simp [notice, yes, FactStatus.and_eq_established_iff, FactStatus.not]

theorem late_and_unannounced :
    notice 29 .established .established = (.negated, .negated) ∧
    notice 30 .established .established = (.established, .negated) ∧
    notice 30 .negated .negated = (.negated, .established) := by decide

/-- 第86条第1款。首次是否达到出席份额门槛，不能把分母无效当作未达门槛。 -/
@[legal_model] def firstQuorum (total attending : Nat) : FactStatus :=
  if total = 0 ∨ total < attending then .undetermined
  else .ofBool (decide (total ≤ 2 * attending))

@[legal_model] def firstRule := LegalModel.mk
  { source := { provision := ⟨.registered "cn_03_018", "2015-04-24", 86, "1"⟩
                quotation := "基金份额持有人大会应当有代表二分之一以上基金份额的持有人参加，方可召开。" }
    methods := [.literal]
    conclusion := "首次出席代表份额达到总份额一半即符合本款门槛。"
    scopeNote := "只查份额门槛，不推定召集和表决程序完备。"
    externalFacts := ["首次总份额及参加大会的持有人代表份额，代理及重复计算另核。"] }
  firstQuorum

theorem first_quorum_iff (t n : Nat) :
    firstQuorum t n = .established ↔ 0 < t ∧ n ≤ t ∧ t ≤ 2 * n := by
  unfold firstQuorum
  split <;> simp [yes] <;> omega

theorem shortfall_iff (t n : Nat) :
    (firstQuorum t n).not = .established ↔ 2 * n < t := by
  have flip (a : FactStatus) : a.not = .established ↔ a = .negated := by cases a <;> decide
  rw [flip]
  unfold firstQuorum
  split <;> simp [no] <;> omega

/-- 三个月和六个月界点按原公告的召开时间另行核定，使用同一日序。
对正好落在三个月界点的“以后”是否含当日保留外部判断，六个月以内含上界。 -/
@[legal_model] def window (three six day : Nat) (atThree : FactStatus) : FactStatus :=
  if six ≤ three then .undetermined
  else if day = three then atThree
  else .ofBool (decide (three < day ∧ day ≤ six))

/-- 第86条第2款。先核重新召集路径，再核重新召集后的出席份额。
两场会议各取其适用的份额基准。 -/
@[legal_model] def repeatMeeting (firstTotal firstAttending three six day : Nat)
    (atThree originalAgenda : FactStatus) (newTotal newAttending : Nat) :
    FactStatus × FactStatus :=
  let eligible := (firstQuorum firstTotal firstAttending).not.and
    ((window three six day atThree).and originalAgenda)
  let quorum := if newTotal = 0 ∨ newTotal < newAttending then FactStatus.undetermined
    else FactStatus.ofBool (decide (newTotal ≤ 3 * newAttending))
  (eligible, eligible.and quorum)

@[legal_model] def repeatRule := LegalModel.mk
  { source := { provision := ⟨.registered "cn_03_018", "2015-04-24", 86, "2"⟩
                quotation := "参加基金份额持有人大会的持有人的基金份额低于前款规定比例的，召集人可以在原公告的基金份额持有人大会召开时间的三个月以后、六个月以内，就原定审议事项重新召集基金份额持有人大会。重新召集的基金份额持有人大会应当有代表三分之一以上基金份额的持有人参加，方可召开。" }
    methods := [.literal, .systematic]
    supporting := [⟨firstRule.reading.source, .relatedProvision, "须确实低于首次门槛，不能仅因达标尚未证成而重新召集。"⟩]
    conclusion := "首次不足一半，且在法定窗口内就原定事项重新召集，才检查本款重新召集会议三分之一的出席门槛。"
    scopeNote := "只查本款条件。不判断公告及其他程序完备性。"
    assumptions := ["不将月换算为固定日数，六个月以内含上界。三个月以后恰好到界的口径待核时输入待定。"]
    externalFacts := ["原公告召开时间、月界、计入窗口的重新召集时点、三个月当日口径、原定事项、两次会议的总份额及出席份额。"] }
  (window, repeatMeeting)

theorem window_iff (l u d : Nat) (e : FactStatus) :
    window l u d e = .established ↔
      l < u ∧ ((d = l ∧ e = .established) ∨ (l < d ∧ d ≤ u)) := by
  unfold window
  split
  · have hu : ¬ l < u := by omega
    simp [hu]
  · split
    · subst d
      have h : l < u := by omega
      simp [h]
    · rename_i h hd
      have hu : l < u := by omega
      rw [yes]
      simp [hu, hd]

theorem repeat_allowed_iff (t n l u d : Nat) (e a : FactStatus) (s k : Nat) :
    (repeatMeeting t n l u d e a s k).1 = .established ↔
      2 * n < t ∧ window l u d e = .established ∧ a = .established := by
  simp only [repeatMeeting, FactStatus.and_eq_established_iff, shortfall_iff]

theorem repeat_quorum_iff (t n l u d : Nat) (e a : FactStatus) (s k : Nat) :
    (repeatMeeting t n l u d e a s k).2 = .established ↔
      (repeatMeeting t n l u d e a s k).1 = .established ∧
      0 < s ∧ k ≤ s ∧ s ≤ 3 * k := by
  simp only [repeatMeeting, FactStatus.and_eq_established_iff]
  split <;> simp [yes] <;> omega

theorem repeat_edges (e : FactStatus) :
    window 100 192 100 e = e ∧
    repeatMeeting 100 49 100 192 192 e .established 99 33 = (.established, .established) ∧
    repeatMeeting 100 49 100 192 192 e .established 100 33 = (.established, .negated) ∧
    repeatMeeting 100 50 100 192 192 e .established 99 33 = (.negated, .negated) ∧
    repeatMeeting 100 49 100 192 193 e .established 99 33 = (.negated, .negated) := by
  cases e <;> decide

example :
    repeatMeeting 0 0 100 192 140 .negated .established 99 33 = (.undetermined, .undetermined) ∧
    repeatMeeting 100 49 100 192 140 .negated .negated 99 33 = (.negated, .negated) ∧
    repeatMeeting 100 49 100 192 140 .negated .established 99 100 =
      (.established, .undetermined) := by decide

/-- 第85条第2款、第86条第3款。按出席者所持份额计算分母，赞成票作分子。
特殊事项未查明时，两种门槛均满足或均不满足仍有确定结论。 -/
@[legal_model] def voteShare (represented ayes : Nat) (special : FactStatus) : FactStatus :=
  if represented = 0 ∨ represented < ayes then .undetermined
  else if 2 * represented ≤ 3 * ayes then .established
  else if 2 * ayes < represented then .negated
  else special.not

@[legal_model] def voteRule := LegalModel.mk
  { source := { provision := ⟨.registered "cn_03_018", "2015-04-24", 86, "3"⟩
                quotation := "基金份额持有人大会就审议事项作出决定，应当经参加大会的基金份额持有人所持表决权的二分之一以上通过；但是，转换基金的运作方式、更换基金管理人或者基金托管人、提前终止基金合同、与其他基金合并，应当经参加大会的基金份额持有人所持表决权的三分之二以上通过。" }
    methods := [.literal, .systematic]
    supporting := [⟨{ provision := ⟨.registered "cn_03_018", "2015-04-24", 85, "2"⟩
                      quotation := "每一基金份额具有一票表决权，基金份额持有人可以委托代理人出席基金份额持有人大会并行使表决权。" },
      .relatedProvision, "一份一票，按出席持有人的份额核对表决权。"⟩]
    conclusion := "赞成票须达出席者所持表决权的一半，特别事项须达三分之二。两端均含本数。"
    scopeNote := "只查法定票数，不认定事项可表决、会议程序合法或决议生效。"
    assumptions := ["分母包括出席者中弃权者所持表决权，已核实代理权限、去重和票数。"]
    externalFacts := ["是否属于转换运作方式、更换管理人或托管人、提前终止基金合同、与其他基金合并，及出席份额和赞成票数。"] }
  voteShare

theorem general_vote_iff (n y : Nat) :
    voteShare n y .negated = .established ↔ 0 < n ∧ y ≤ n ∧ n ≤ 2 * y := by
  unfold voteShare
  repeat' split
  all_goals simp [FactStatus.not] <;> omega

theorem special_vote_iff (n y : Nat) :
    voteShare n y .established = .established ↔ 0 < n ∧ y ≤ n ∧ 2 * n ≤ 3 * y := by
  unfold voteShare
  repeat' split
  all_goals simp [FactStatus.not] <;> omega

theorem unknown_type_iff (n y : Nat) (valid : 0 < n) (bound : y ≤ n) :
    voteShare n y .undetermined = .undetermined ↔ n ≤ 2 * y ∧ 3 * y < 2 * n := by
  unfold voteShare
  repeat' split
  all_goals simp [FactStatus.not] <;> omega

/-- 有效代理出席的两成份额均投反对票。出席比例由不足一半升至达标，
但原有的三成赞成票在扩大分母后仅及普通门槛。先前比例只作算术对照。 -/
theorem proxy_changes_denominator (n : Nat) (positive : 0 < n) :
    (firstQuorum (10 * n) (4 * n)).not = .established ∧
    firstQuorum (10 * n) (4 * n + 2 * n) = .established ∧
    voteShare (4 * n) (3 * n) .established = .established ∧
    voteShare (4 * n + 2 * n) (3 * n) .negated = .established ∧
    voteShare (4 * n + 2 * n) (3 * n) .established ≠ .established := by
  simp only [shortfall_iff, first_quorum_iff, general_vote_iff, special_vote_iff, Ne]
  omega

/-- 100份出席60份。普通事项30票达标，特殊事项须40票。全票赞成不能补正未公告。 -/
theorem represented_votes :
    firstQuorum 100 60 = .established ∧
    voteShare 60 30 .negated = .established ∧
    voteShare 60 39 .established = .negated ∧
    voteShare 60 40 .established = .established ∧
    voteShare 60 60 .undetermined = .established ∧
    (notice 30 .negated .negated).2 = .established := by decide

example : voteShare 0 0 .negated = .undetermined ∧
    voteShare 60 61 .established = .undetermined ∧
    voteShare 61 30 .undetermined = .negated := by decide

end CnLaw.Semantics.SecuritiesFunds.HolderMeeting
