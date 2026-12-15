import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 农民专业合作社法第22、30条 · 成员大会的出席人数与票数
2017-12-27 修订，2018-07-01 施行。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_dcc36bd37f5d461d9a6b92618059b212.html
限已核第15条第11项的章程行使范围且全社附加票都可用于本项的成员大会单一议题。分开核对个人附加票资格与全社数量门槛，
不处理成员代表大会、理事会、代理投票或决议效力争议。
-/

namespace CnLaw.Semantics.Cooperative.MemberVoting
open CnLaw CnLaw.Organization

@[legal_source] def charterText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_021", "2018-07-01", 15, "1.11"⟩
  quotation := "（十一）附加表决权的设立、行使方式和行使范围；"

@[legal_source] def basicText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_021", "2018-07-01", 22, "1"⟩
  quotation := "农民专业合作社成员大会选举和表决，实行一人一票制，成员各享有一票的基本表决权。"

@[legal_source] def extraText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_021", "2018-07-01", 22, "2"⟩
  quotation := "出资额或者与本社交易量（额）较大的成员按照章程规定，可以享有附加表决权。本社的附加表决权总票数，不得超过本社成员基本表决权总票数的百分之二十。享有附加表决权的成员及其享有的附加表决权数，应当在每次成员大会召开时告知出席会议的全体成员。"

@[legal_model] def eligible : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := extraText
     methods := [.literal]
     conclusion := "在章程允许下，出资额较大或与本社交易量（额）较大任一成立，即可进入附加票人选范围。"
     scopeNote := "限已确认成员，仅判断可享有的资格，实际分配和会时告知另核。"
     externalFacts := ["章程对该成员的授权、出资额较大、与本社交易量（额）较大。"] },
   fun charter capital trade => charter.and (capital.or trade)⟩

theorem eligible_iff (r c t : FactStatus) :
    eligible.expected r c t = .established ↔
      r = .established ∧ (c = .established ∨ t = .established) := by
  cases r <;> cases c <;> cases t <;> decide

theorem trade_unsettled (t : FactStatus) :
    eligible.expected .established .negated t = t ∧
    eligible.expected .established .established t = .established := by
  cases t <;> decide

@[legal_model] def withinCap : LegalModel (Nat → Nat → Bool) :=
  ⟨{ source := extraText
     methods := [.literal, .systematic]
     conclusion := "基本票数等于成员人数，按全社基本票的五分之一限制附加票数。"
     supporting := [⟨basicText, .relatedProvision, "每位成员一票基本表决权。"⟩]
     scopeNote := "票数为整数，不用出席人数或含附加票的总票数作分母。"
     externalFacts := ["全社在册成员人数，全社实际享有的附加票数。"] },
   fun n x => decide (5 * x ≤ n)⟩

theorem cap_iff (n x : Nat) :
    withinCap.expected n x = true ↔ x ≤ n / 5 := by
  simp only [withinCap, decide_eq_true_eq]
  omega

theorem last_extra (n : Nat) :
    withinCap.expected n (n / 5) = true ∧
    withinCap.expected n (n / 5 + 1) = false := by
  simp only [withinCap, decide_eq_true_eq, decide_eq_false_iff_not]
  omega

@[legal_source] def attendanceText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_021", "2018-07-01", 30, "1"⟩
  quotation := "农民专业合作社召开成员大会，出席人数应当达到成员总数三分之二以上。"

@[legal_source] def decisionText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_021", "2018-07-01", 30, "2"⟩
  quotation := "成员大会选举或者作出决议，应当由本社成员表决权总数过半数通过；作出修改章程或者合并、分立、解散，以及设立、加入联合社的决议应当由本社成员表决权总数的三分之二以上通过。章程对表决权数有较高规定的，从其规定。"

/-- members、present 按人计。extra 是全社实际获配的附加票总数，presentExtra 为出席者所持部分。
录入前按第15条第11项核对章程。仅当所有获配附加票均可用于本项议题时使用本表。
例如章程只允许在对外投资决议中使用附加票，修改章程时便不能套用这张表。
yes 是同一议题的有效赞成票，包含出席者实际投出的赞成附加票。 -/
@[legal_model] structure Count where
  members : Nat
  present : Nat
  extra : Nat
  presentExtra : Nat
  yes : Nat

/-- 汇总表的内部一致性只作输入检查。名册完整、分配合规、选票真实另核。 -/
@[legal_auxiliary "排除空名册、出席数或附加票归属相互矛盾、赞成票超出出席者持票量"]
def consistent (c : Count) : Bool :=
  decide (0 < c.members ∧ c.present ≤ c.members ∧ c.presentExtra ≤ c.extra ∧
    (c.present = 0 → c.presentExtra = 0) ∧
    (c.present = c.members → c.presentExtra = c.extra) ∧ c.yes ≤ c.present + c.presentExtra)

/-- special 对应修改章程、合并、分立、解散、设立或加入联合社。
charter 为已折算的章程最低赞成票数，无较高规定填 some 0，仅该最低票数未查明填 none。 -/
@[legal_model] def meetsThresholds : LegalModel (Count → Bool → Option Nat → Option Bool) :=
  ⟨{ source := decisionText
     methods := [.literal, .systematic]
     conclusion := "出席按全社人数，赞成票按全社基本票与附加票之和。普通事项严格过半，列举事项三分之二以上，章程只能提高门槛。"
     supporting := [⟨attendanceText, .relatedProvision, "出席人数独立判断。"⟩,
                    ⟨basicText, .relatedProvision, "每人一票基本表决权。"⟩,
                    ⟨extraText, .relatedProvision, "全社附加票先核上限，再计入表决权总数。"⟩,
                    ⟨charterText, .relatedProvision, "章程载明附加表决权行使范围，须按议题核实。"⟩]
     scopeNote := "仅核验数量门槛。名册矛盾、附加票超限均暂停计算。法定门槛已落空时无需等待章程最低票数。"
     assumptions := ["已依第15条第11项核对章程，所有获配附加票均可用于本项议题。范围受限或未核实请勿套用。",
                     "限实际出席者投票，表决权总数含未出席者及弃权者的权数。"]
     externalFacts := ["成员资格、附加票逐人资格与实际赋票、该议题的行使范围、出席、有效票、议题类别和章程最低赞成票数。"] },
   fun c special charter =>
     if consistent c && withinCap.expected c.members c.extra then
       let total := c.members + c.extra
       if 2 * c.members ≤ 3 * c.present ∧
           (if special then 2 * total ≤ 3 * c.yes else total < 2 * c.yes) then
         charter.map fun k => decide (k ≤ c.yes)
       else some false
     else none⟩

theorem pass_iff (c : Count) (s : Bool) (k : Option Nat) :
    meetsThresholds.expected c s k = some true ↔
      (consistent c = true ∧ c.extra ≤ c.members / 5) ∧
      (2 * c.members ≤ 3 * c.present ∧
        (if s then 2 * (c.members + c.extra) ≤ 3 * c.yes
         else c.members + c.extra < 2 * c.yes)) ∧
      ∃ m, k = some m ∧ m ≤ c.yes := by
  cases k <;> simp [meetsThresholds, cap_iff]
  intro _ _
  by_cases h : 2 * c.members ≤ 3 * c.present ∧
      (if s then 2 * (c.members + c.extra) ≤ 3 * c.yes else c.members + c.extra < 2 * c.yes)
  · rw [ite_eq_left h]
    simp [h]
  · rw [ite_eq_right h]
    simp [h]

theorem over_cap (c : Count) (s : Bool) (k : Option Nat) (h : c.members / 5 < c.extra) :
    meetsThresholds.expected c s k = none := by
  have hx : withinCap.expected c.members c.extra ≠ true := mt (cap_iff _ _).mp (by omega)
  simp [meetsThresholds, hx]

theorem impossible_votes (c : Count) (s : Bool) (k : Option Nat)
    (h : c.present + c.presentExtra < c.yes) :
    meetsThresholds.expected c s k = none := by
  simp [meetsThresholds, consistent, Nat.not_le.mpr h]

theorem quorum_short (c : Count) (s : Bool) (k : Option Nat)
    (valid : consistent c = true) (cap : withinCap.expected c.members c.extra = true)
    (h : 3 * c.present < 2 * c.members) :
    meetsThresholds.expected c s k = some false := by
  simp [meetsThresholds, valid, cap, Nat.not_le.mpr h]

theorem half_fails (c : Count) (k : Option Nat)
    (valid : consistent c = true) (cap : withinCap.expected c.members c.extra = true)
    (half : 2 * c.yes = c.members + c.extra) :
    meetsThresholds.expected c false k = some false := by
  simp [meetsThresholds, valid, cap, half]

/-- 在同一章程票数要求下，达到特别决议门槛必然也达到普通门槛。 -/
theorem special_implies_ordinary (c : Count) (k : Option Nat)
    (h : meetsThresholds.expected c true k = some true) :
    meetsThresholds.expected c false k = some true := by
  obtain ⟨⟨v, x⟩, ⟨a, b⟩, m⟩ := (pass_iff _ _ _).mp h
  apply (pass_iff _ _ _).mpr
  refine ⟨⟨v, x⟩, ⟨a, ?_⟩, m⟩
  simp only [consistent, decide_eq_true_eq] at v
  simp only [ite_true, Bool.false_eq_true, ite_false] at b ⊢
  omega

theorem unknown_charter (c : Count) (s : Bool)
    (h : meetsThresholds.expected c s (some 0) = some true) :
    meetsThresholds.expected c s none = none := by
  obtain ⟨⟨v, x⟩, b, _⟩ := (pass_iff _ _ _).mp h
  simp [meetsThresholds, v, (cap_iff _ _).mpr x, b]

theorem charter_floor (c : Count) (s : Bool)
    (h : meetsThresholds.expected c s (some 0) = some true) :
    meetsThresholds.expected c s (some c.yes) = some true ∧
    meetsThresholds.expected c s (some (c.yes + 1)) = some false := by
  obtain ⟨⟨v, x⟩, b, _⟩ := (pass_iff _ _ _).mp h
  simp [meetsThresholds, v, (cap_iff _ _).mpr x, b]

-- 本项允许使用全部附加票，15名成员共18票。10人出席、12票赞成同时压线。少一人或一票分别检验。
example :
    let c : Count := ⟨15, 10, 3, 3, 12⟩
    meetsThresholds.expected c true (some 0) = some true ∧
    meetsThresholds.expected {c with present := 9} true (some 0) = some false ∧
    meetsThresholds.expected {c with yes := 11} true (some 0) = some false ∧
    meetsThresholds.expected {c with yes := 11} false (some 0) = some true := by decide

-- 出席者未持有附加票。9票虽在出席者中占多数，却仅为全社权数一半。
example :
    let c : Count := ⟨15, 10, 3, 0, 9⟩
    meetsThresholds.expected c false (some 0) = some false ∧
    meetsThresholds.expected {c with yes := 10} false none = none ∧
    meetsThresholds.expected {c with yes := 10} false (some 11) = some false ∧
    meetsThresholds.expected {c with extra := 4} false (some 0) = none := by decide

end CnLaw.Semantics.Cooperative.MemberVoting
