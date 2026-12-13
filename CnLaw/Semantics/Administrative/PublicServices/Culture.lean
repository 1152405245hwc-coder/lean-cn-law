/-!
# 文化资源的开放、调查与收费
各条分别限定主体。比较不同法条的义务不自动判定其在具体场景中的适用顺位。
-/
namespace CnLaw.Semantics.PublicServices

/-! 《档案法》第27、28条。县级以上各级档案馆，以档案形成后已满周年数为输入。 -/
namespace Archives

structure Record where
  elapsedYears : Nat
  earlierClass : Bool
  nationalSecurity : Bool
  majorInterests : Bool
  otherwiseUnsuitableAtMaturity : Bool

def earlyOption (r : Record) := r.earlierClass && decide (r.elapsedYears < 25)

def laterGround (r : Record) :=
  r.nationalSecurity || r.majorInterests || r.otherwiseUnsuitableAtMaturity

/-- 基准时点已到且没有第27条列明的延后事由。不是实际开放状态。 -/
def ordinaryDue (r : Record) :=
  decide (25 ≤ r.elapsedYears) && !laterGround r

/-- 只核已经开放的档案的利用路径。未开放档案另有第29条。 -/
def publicUseRoute (opened lawfulProof : Bool) := opened && lawfulProof

theorem default_and_exception (r : Record) :
    ordinaryDue r = true ↔ 25 ≤ r.elapsedYears ∧ r.nationalSecurity = false ∧
      r.majorInterests = false ∧ r.otherwiseUnsuitableAtMaturity = false := by
  simp [ordinaryDue, laterGround, and_assoc]

/-- 提前开放的类别与延后事由可能并存。只计算两个标志，不替复核机关确定取舍。 -/
theorem competing_flags (r : Record) :
    (earlyOption r ∧ laterGround r) ↔ r.earlierClass ∧ r.elapsedYears < 25 ∧
      (r.nationalSecurity ∨ r.majorInterests ∨ r.otherwiseUnsuitableAtMaturity) := by
  simp [earlyOption, laterGround, and_assoc, or_assoc]

theorem threshold (r : Record) (clear : laterGround r = false) :
    ordinaryDue {r with elapsedYears := 24} = false ∧
    ordinaryDue {r with elapsedYears := 25} ∧
    ordinaryDue {r with elapsedYears := 25, majorInterests := true} = false := by
  unfold laterGround at clear
  simp [ordinaryDue, laterGround, clear]

theorem release_and_use_differ :
    let r : Record := ⟨20, true, false, false, false⟩
    earlyOption r ∧ ordinaryDue r = false ∧ publicUseRoute true true ∧
      publicUseRoute true false = false ∧ publicUseRoute false true = false := by decide

end Archives

/-! 《非物质文化遗产法》第15、16条。境外组织或个人在境内调查，至少涉及一个省级行政区。 -/
namespace Heritage

inductive Visitor where
  | organization | individual
  deriving DecidableEq, Repr

inductive Authority where
  | provincial | national
  deriving DecidableEq, Repr

/-- 首个省级行政区以外的不同省级行政区数。 -/
def competent (additional : Nat) : Authority :=
  if additional = 0 then .provincial else .national

structure Survey where
  visitor : Visitor
  additional : Nat
  approval : Option Authority
  domesticAcademicPartner : Bool
  consent : Bool
  respectsCustoms : Bool
  harmsRights : Bool

def conduct (r : Survey) :=
  r.approval == some (competent r.additional) &&
  (r.visitor == .individual || r.domesticAcademicPartner) &&
  r.consent && r.respectsCustoms && !r.harmsRights

/-- 结束后的材料清单以实际取得的实物图片和资料复制件为限。 -/
def completed (r : Survey) (recipient : Authority) (report photos copies : Bool) :=
  conduct r && r.approval == some recipient && report && photos && copies

theorem recipient_follows_scope (r : Survey) (a : Authority) (report photos copies : Bool)
    (h : completed r a report photos copies) :
    (a = .national ↔ 1 ≤ r.additional) ∧ report ∧ photos ∧ copies := by
  simp [completed, conduct] at h
  unfold competent at h
  grind

theorem partnership_changes_outcome (r : Survey) :
    (conduct {r with visitor := .individual} ∧ conduct {r with visitor := .organization} = false) ↔
      r.approval = some (competent r.additional) ∧ r.domesticAcademicPartner = false ∧
      r.consent ∧ r.respectsCustoms ∧ r.harmsRights = false := by
  simp [conduct]
  grind

theorem two_provinces :
    let r : Survey := ⟨.organization, 1, some .national, true, true, true, false⟩
    completed r .national true true true ∧ completed r .provincial true true true = false ∧
    conduct {r with approval := some .provincial} = false ∧
    conduct {r with consent := false} = false := by decide

end Heritage

/-! 《公共文化服务保障法》第31条。收费审批、用途、面向学生的定期免费开放与信息公示分别核验。 -/
namespace Facility

structure Charges where
  admission : Bool
  trainingOrOtherServices : Bool

structure Evidence where
  monthlyFreeForPupils : Bool
  chargesApproved : Bool
  proceedsRestricted : Bool

def feeDuties (c : Charges) (e : Evidence) :=
  (!c.admission || e.monthlyFreeForPupils) &&
  (!(c.admission || c.trainingOrOtherServices) || (e.chargesApproved && e.proceedsRestricted))

def publicity (programs hours temporaryClosure promptNotice : Bool) :=
  programs && hours && (!temporaryClosure || promptNotice)

theorem training_only (e : Evidence) :
    feeDuties ⟨false, true⟩ e = true ↔ e.chargesApproved ∧ e.proceedsRestricted := by
  simp [feeDuties]

theorem extra_obligation_iff (e : Evidence) (other : Bool) :
    (feeDuties ⟨false, true⟩ e ∧ feeDuties ⟨true, other⟩ e = false) ↔
      e.chargesApproved ∧ e.proceedsRestricted ∧ e.monthlyFreeForPupils = false := by
  grind [feeDuties]

theorem notice_is_additional (programs hours prompt : Bool) :
    (publicity programs hours false prompt ∧ publicity programs hours true prompt = false) ↔
      programs ∧ hours ∧ prompt = false := by
  grind [publicity]

theorem approval_alone :
    feeDuties ⟨false, true⟩ ⟨false, true, true⟩ ∧
    feeDuties ⟨true, false⟩ ⟨false, true, true⟩ = false ∧
    feeDuties ⟨true, true⟩ ⟨true, true, false⟩ = false := by decide

end Facility

/-! 《公共图书馆法》第38条。不可抗力例外限于提前公告，不消除一般公示要求。 -/
namespace Library

structure Schedule where
  servicesPublished : Bool
  hoursPublished : Bool
  lendingRulesPublished : Bool
  closed : Bool
  hoursChanged : Bool
  forceMajeure : Bool
  advanceNotice : Bool

def ordinary (s : Schedule) :=
  s.servicesPublished && s.hoursPublished && s.lendingRulesPublished

def noticeCheck (s : Schedule) :=
  ordinary s && (!(s.closed || s.hoursChanged) || s.forceMajeure || s.advanceNotice)

def openingCheck (restDay statutoryHoliday openOnRestDay someHolidayHours : Bool) :=
  (!restDay || openOnRestDay) && (!statutoryHoliday || someHolidayHours)

theorem force_majeure_difference (s : Schedule) :
    (noticeCheck {s with forceMajeure := true} ∧ noticeCheck {s with forceMajeure := false} = false) ↔
    ordinary s ∧ (s.closed ∨ s.hoursChanged) ∧ s.advanceNotice = false := by
  simp [noticeCheck, ordinary]
  grind

theorem simultaneous_calendar_duties (a b : Bool) :
    openingCheck true true a b = true ↔ a ∧ b := by
  simp [openingCheck]

/-- 同一次临时闭馆若也适用《公共文化服务保障法》第31条，另核该条的及时公告。 -/
theorem separate_notice :
    let s : Schedule := ⟨true, true, true, true, false, true, false⟩
    noticeCheck s ∧ noticeCheck {s with hoursPublished := false} = false ∧
    Facility.publicity true true true false = false ∧ Facility.publicity true true true true := by decide

end Library
end CnLaw.Semantics.PublicServices
