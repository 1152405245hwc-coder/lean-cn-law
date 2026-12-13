import CnLaw.Semantics.Procedural.StatutoryPeriods.DayCount

namespace CnLaw.Semantics.StatutoryPeriods

open CnLaw.TimePeriod

/-! 《预算法》第 80 条。批复发出与收到是两个时点。 -/
namespace FinalAccounts

def timely (approval financeIssued departmentReceived unitIssued : Nat) : Bool :=
  within 20 approval financeIssued &&
  decide (financeIssued ≤ departmentReceived) &&
  within 15 departmentReceived unitIssued

theorem bound_with_transit (a f r u : Nat) (h : timely a f r u) :
    u ≤ a + 35 + (r - f) ∧ a ≤ f ∧ f ≤ r ∧ r ≤ u := by
  simp only [timely, Bool.and_eq_true, within_iff, decide_eq_true_eq] at h
  omega

theorem sharp_for_any_transit (a delivery : Nat) :
    timely a (a + 20) (a + 20 + delivery) (a + 35 + delivery) ∧
    timely a (a + 20) (a + 20 + delivery) (a + 36 + delivery) = false := by
  simp only [timely, Bool.and_eq_true, within, decide_eq_true_eq]
  constructor
  · omega
  · simp
    omega

end FinalAccounts

/-! 《审计法》第 44 条。以取得书面意见并报送的记录为对象。 -/
namespace AuditReport

def opinionOnTime (received delivered : Nat) (written : Bool) : Bool :=
  written && within 10 received delivered

/-- Same calendar date can contain distinct ordered events. -/
def packet (consultBeforeFiling enclosed : Bool) (received delivered filed : Nat) : Bool :=
  consultBeforeFiling && enclosed && decide (received ≤ delivered ∧ delivered ≤ filed)

theorem combined_iff (r d f : Nat) (w c e : Bool) :
    (opinionOnTime r d w ∧ packet c e r d f) ↔
      w ∧ c ∧ e ∧ r ≤ d ∧ d ≤ min (r + 10) f := by
  simp only [opinionOnTime, packet, Bool.and_eq_true, within_iff, decide_eq_true_eq, Nat.le_min]
  constructor
  · rintro ⟨⟨hw, hrd, hdt⟩, ⟨hc, he⟩, _, hdf⟩
    exact ⟨hw, hc, he, hrd, hdt, hdf⟩
  · rintro ⟨hw, hc, he, hrd, hdt, hdf⟩
    exact ⟨⟨hw, hrd, hdt⟩, ⟨hc, he⟩, hrd, hdf⟩

theorem late_but_enclosed (r d f : Nat) (hl : r + 10 < d) (hf : d ≤ f) :
    opinionOnTime r d true = false ∧ packet true true r d f := by
  simp [opinionOnTime, packet, within]
  omega

end AuditReport

/-! 《环境保护税法》第 20 条按收到数据起算。《耕地占用税法》第 13 条按收到申请起算。
    已经发生的复核，分别检查提请依据、出具意见时间和后续义务。 -/
namespace EnvironmentalTax

def mayRefer (anomaly missedFiling : Bool) := anomaly || missedFiling

structure Review where
  compared : Bool
  anomaly : Bool
  missedFiling : Bool
  dataReceived : Nat
  opinionIssued : Nat
  adjustedToReviewedData : Bool

def complete (r : Review) :=
  r.compared && mayRefer r.anomaly r.missedFiling &&
    within 15 r.dataReceived r.opinionIssued && r.adjustedToReviewedData

theorem complete_iff (r : Review) :
    complete r = true ↔ r.compared ∧ (r.anomaly ∨ r.missedFiling) ∧
      r.dataReceived ≤ r.opinionIssued ∧ r.opinionIssued ≤ r.dataReceived + 15 ∧
      r.adjustedToReviewedData := by
  simp [complete, mayRefer, and_assoc]

theorem review_does_not_substitute_for_adjustment (r : Review) :
    complete { r with adjustedToReviewedData := false } = false := by
  simp [complete]

end EnvironmentalTax

namespace FarmlandTax

structure Cooperation where
  informationSharing : Bool
  coordination : Bool
  periodicProvision : Bool

def routine (c : Cooperation) := c.informationSharing && c.coordination && c.periodicProvision

def mayRefer (anomaly missedReturn : Bool) := anomaly || missedReturn

def reviewTimely (applicationReceived opinionIssued : Nat) :=
  within 30 applicationReceived opinionIssued

def reviewRecord (c : Cooperation) (anomaly missedReturn : Bool) (r o : Nat) :=
  routine c && mayRefer anomaly missedReturn && reviewTimely r o

theorem record_iff (c : Cooperation) (a m : Bool) (r o : Nat) :
    reviewRecord c a m r o = true ↔ c.informationSharing ∧ c.coordination ∧
      c.periodicProvision ∧ (a ∨ m) ∧ r ≤ o ∧ o ≤ r + 30 := by
  simp [reviewRecord, routine, mayRefer, reviewTimely, and_assoc]

/-- Calendar comparison only. Neither statute supplies the other's trigger. -/
theorem differing_windows (request dataDay issued : Nat) :
    (reviewTimely request issued ∧ within 15 dataDay issued = false) ↔
    request ≤ issued ∧ issued ≤ request + 30 ∧ (issued < dataDay ∨ dataDay + 15 < issued) := by
  simp only [reviewTimely, within, decide_eq_true_eq, decide_eq_false_iff_not]
  omega

end FarmlandTax

/-! 《烟叶税法》第 9 条。申报、缴纳均从纳税义务发生月终了起算。 -/
namespace TobaccoLeaf

def monthEnd (d : Date) : Nat :=
  daysBeforeYear d.val.year + daysBeforeMonth d.val.year d.val.month +
    daysInMonth d.val.year d.val.month

def fulfilled (liability filed paid : Date) : Bool :=
  within 15 (monthEnd liability) filed.val.toOrdinal &&
    within 15 (monthEnd liability) paid.val.toOrdinal

theorem anchor_after_liability (d : Date) : d.val.toOrdinal ≤ monthEnd d := by
  exact Nat.add_le_add_left ((of_decide_eq_true d.property).2.2.2.2) _

theorem same_month (a b f p : Date)
    (hy : a.val.year = b.val.year) (hm : a.val.month = b.val.month) :
    fulfilled a f p = fulfilled b f p := by
  simp [fulfilled, monthEnd, hy, hm]

theorem both_actions_iff (a f p : Date) :
    fulfilled a f p = true ↔ monthEnd a ≤ min f.val.toOrdinal p.val.toOrdinal ∧
      max f.val.toOrdinal p.val.toOrdinal ≤ monthEnd a + 15 := by
  simp only [fulfilled, Bool.and_eq_true, within_iff]
  omega

theorem leap_month :
    fulfilled ⟨⟨2024,2,1⟩,by decide⟩ ⟨⟨2024,3,15⟩,by decide⟩ ⟨⟨2024,3,15⟩,by decide⟩ ∧
    fulfilled ⟨⟨2024,2,29⟩,by decide⟩ ⟨⟨2024,3,15⟩,by decide⟩ ⟨⟨2024,3,16⟩,by decide⟩ = false := by
  decide

end TobaccoLeaf

end CnLaw.Semantics.StatutoryPeriods
