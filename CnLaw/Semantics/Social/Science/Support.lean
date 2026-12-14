import CnLawNational.S.Social.S017
import CnLaw.Kernel.Interpretation

/-!
# 科学技术普及法（2024 年修订）第 53、55–57 条

把违法类型、责任触发和实际可指认的退还对象分开。第 55 条的两种金额口径均待核，
只对照减免利益是否计入款项，不判定税款追缴、资格撤销或实际处分。
-/
namespace CnLaw.Semantics.ScienceSupport

open CnLawNational.S.Social.S017

theorem sources_live :
    ([⟨s_49, "1", some 0⟩, ⟨s_50, "1", some 0⟩,
      ⟨s_53, "1", some 0⟩, ⟨s_55, "1", some 0⟩,
      ⟨s_56, "1", some 0⟩, ⟨s_57, "1", some 0⟩] : List Loc).all Loc.inForce = true := by
  decide

/-- 一项财产的定性。经费与组织、个人资助财产可以重合，三个行为也可并存。 -/
structure Use where
  budget : Bool := false
  donation : Bool := false
  withheld : Bool := false
  intercepted : Bool := false
  misappropriated : Bool := false

/-- 仅第 53 条后半段的三项禁止行为，不把其他用途争议自动计入第 55 条。 -/
def diversion (u : Use) : Bool :=
  (u.budget || u.donation) && (u.withheld || u.intercepted || u.misappropriated)

theorem diversion_iff (u : Use) :
    diversion u = true ↔ (u.budget = true ∨ u.donation = true) ∧
      (u.withheld = true ∨ u.intercepted = true ∨ u.misappropriated = true) := by
  simp [diversion, or_assoc]

/-- 第 55 条，相关款物按实核定。减免仅指另行核实的骗取税惠金额，与现金互不重复。 -/
structure Support where
  asset : Use := {}
  policyFraud : Bool := false
  serious : Bool := false
  cashFen : Nat := 0
  goods : Bool := false
  taxSavingFen : Nat := 0

inductive Response where
  | outside
  | returnAndDiscipline
  | returnDisciplineAndBan
  deriving DecidableEq

/-- 由主管部门责令限期退还，追究负有责任的领导人员、直接责任人员的处分责任。
严重时另禁一定期限内申请科普优惠政策支持。 -/
def response (s : Support) : Response :=
  if diversion s.asset || s.policyFraud then
    if s.serious then .returnDisciplineAndBan else .returnAndDiscipline
  else .outside

theorem return_order_iff (s : Support) :
    response s ≠ .outside ↔ diversion s.asset = true ∨ s.policyFraud = true := by
  cases h : s.serious <;> cases hd : diversion s.asset <;> simp [response, h, hd] <;> grind

theorem ban_iff (s : Support) :
    response s = .returnDisciplineAndBan ↔
      (diversion s.asset = true ∨ s.policyFraud = true) ∧ s.serious = true := by
  cases h : s.serious <;> cases hd : diversion s.asset <;> simp [response, h, hd] <;> grind

/-- 第 49、50 条为优惠背景。比较两种假设，不把税收上的独立追缴权移植到第 55 条。 -/
inductive Reading where
  | transferredOnly
  | includeTaxSaving
  deriving DecidableEq

def amountFen (r : Reading) (s : Support) : Nat :=
  if response s = .outside then 0
  else if r = .includeTaxSaving ∧ s.policyFraud = true then s.cashFen + s.taxSavingFen
  else s.cashFen

/-- 在该口径下，能否指认至少一种具体退还对象。未估价的实物也算。 -/
def identified (r : Reading) (s : Support) : Bool :=
  decide (response s ≠ .outside) && (s.goods || decide (0 < amountFen r s))

theorem amount_gap (s : Support) :
    amountFen .includeTaxSaving s = amountFen .transferredOnly s +
      (if s.policyFraud then s.taxSavingFen else 0) := by
  cases h : s.policyFraud
  · simp [amountFen, h]
  · have hit := (return_order_iff s).mpr (Or.inr h)
    simp [amountFen, h, hit]

/-- 严重程度改变禁申后果，不会单独增加退还项目或金额。 -/
theorem severity_independent (r : Reading) (s : Support) (serious : Bool) :
    let t := { s with serious := serious }
    amountFen r t = amountFen r s ∧ identified r t = identified r s := by
  have same : response { s with serious := serious } ≠ .outside ↔ response s ≠ .outside := by
    rw [return_order_iff, return_order_iff]
  by_cases h : response s = .outside
  · have h' : response { s with serious := serious } = .outside := by
      apply Decidable.byContradiction
      intro hne
      exact same.mp hne h
    simp [identified, amountFen, h, h']
  · simp [identified, amountFen, h, same.mpr h]

def taxOnly (s : Support) : Prop :=
  s.policyFraud = true ∧ 0 < s.taxSavingFen ∧ s.cashFen = 0 ∧ s.goods = false

/-- 两种口径对金额与对是否有对象的分歧域不同。有实物或现金时，仅金额还可能有别。 -/
theorem object_gap_iff (s : Support) :
    identified .transferredOnly s ≠ identified .includeTaxSaving s ↔
      taxOnly s := by
  unfold identified taxOnly
  rw [amount_gap]
  cases h : s.policyFraud
  · simp
  · have hit := (return_order_iff s).mpr (Or.inr h)
    cases g : s.goods <;> simp [amountFen, hit] <;> omega

/-- 两项候选均为审计线索的假设检验，不进入现行可接受解释集。 -/
def proposal (r : Reading) : Interpretation.Candidate Support where
  id := match r with
    | .transferredOnly => "science.transferredOnly"
    | .includeTaxSaving => "science.includeTaxSaving"
  provisionId := s_55.id
  methods := match r with
    | .transferredOnly => [.literal]
    | .includeTaxSaving => [.systematic, .purposive]
  basis := {
    kind := .counterfactualOrDraft
    sourceTitle := "全国层社会法审计线索第 16 项（假设对照）"
    scopeNote := "仅检验第 55 条相关款物是否包括骗取税惠的减免额" }
  status := .unverified
  applies := fun s => response s ≠ .outside
  holds := fun s => identified r s = true

theorem proposals_pending (r : Reading) :
    (proposal r).isCurrent = false ∧ (proposal r).appliesTo taxOnly := by
  refine ⟨rfl, fun s h => (return_order_iff s).mpr (Or.inr h.1)⟩

theorem readings_disagree :
    Interpretation.DisagreeOn taxOnly (proposal .transferredOnly).holds
      (proposal .includeTaxSaving).holds := by
  refine ⟨{ policyFraud := true, taxSavingFen := 1 }, ?_, Or.inr ⟨?_, ?_⟩⟩
  · unfold taxOnly
    decide
  · rfl
  · intro h
    cases h

/-- 第 56 条，严重程度独立核实。 -/
structure Venue where
  governmentBuilt : Bool
  repurposed : Bool
  unauthorized : Bool
  serious : Bool

inductive VenueResponse where
  | outside
  | correctiveOrder
  | correctiveOrderWithWarningOrCriticismAndDiscipline
  deriving DecidableEq

def venueResponse (v : Venue) : VenueResponse :=
  if v.governmentBuilt && v.repurposed && v.unauthorized then
    if v.serious then .correctiveOrderWithWarningOrCriticismAndDiscipline
    else .correctiveOrder
  else .outside

theorem venue_response_iff (v : Venue) :
    venueResponse v ≠ .outside ↔
      v.governmentBuilt = true ∧ v.repurposed = true ∧ v.unauthorized = true := by
  cases h : v.serious <;> simp [venueResponse, h, and_assoc]

theorem venue_escalation_iff (v : Venue) :
    venueResponse v = .correctiveOrderWithWarningOrCriticismAndDiscipline ↔
      venueResponse v ≠ .outside ∧ v.serious = true := by
  rw [venue_response_iff]
  cases h : v.serious <;> simp [venueResponse, h, and_assoc] <;> grind

/-- 第 57 条，已实际获得的表彰、奖励内容。可能仅有荣誉。 -/
structure Items where
  honor : Bool := false
  medal : Bool := false
  certificate : Bool := false
  bonusFen : Nat := 0
  otherMaterial : Bool := false
  deriving DecidableEq

structure Award where
  commendationFraud : Bool := false
  rewardFraud : Bool := false
  obtained : Items

/-- some 表示授予部门或单位按实际取得内容撤销荣誉、收回奖章和证书、追回物质奖励，
并由所在单位或有关部门依法处分。金额为零不排除处分。 -/
def award (a : Award) : Option Items :=
  if a.commendationFraud || a.rewardFraud then some a.obtained else none

theorem award_iff (a : Award) (items : Items) :
    award a = some items ↔
      (a.commendationFraud = true ∨ a.rewardFraud = true) ∧ a.obtained = items := by
  simp [award]

theorem award_only (a : Award) (s : Support) (v : Venue)
    (ha : a.commendationFraud = true ∨ a.rewardFraud = true)
    (hs : diversion s.asset = false) (hf : s.policyFraud = false)
    (hv : v.unauthorized = false) :
    award a = some a.obtained ∧ response s = .outside ∧ venueResponse v = .outside := by
  exact ⟨(award_iff a _).mpr ⟨ha, rfl⟩, by simp [response, hs, hf], by simp [venueResponse, hv]⟩

example : diversion { withheld := true } = false := by decide
example : diversion { donation := true, intercepted := true } = true := by decide
example : diversion { budget := true, withheld := true } = true := by decide
example : response { asset := { budget := true, misappropriated := true } } =
    .returnAndDiscipline := by decide
example : response { serious := true, cashFen := 100 } = .outside := by decide
example : response { policyFraud := true } = .returnAndDiscipline := by decide
example : response { policyFraud := true, serious := true } = .returnDisciplineAndBan := by decide
example : identified .includeTaxSaving { policyFraud := true } = false := by decide
example : identified .transferredOnly { policyFraud := true, goods := true } = true := by decide
example : amountFen .includeTaxSaving { policyFraud := true, cashFen := 50, taxSavingFen := 1 }
    = 51 := by decide
example : venueResponse ⟨true, true, true, false⟩ = .correctiveOrder := by decide
example : venueResponse ⟨true, true, true, true⟩ =
    .correctiveOrderWithWarningOrCriticismAndDiscipline := by decide
example : venueResponse ⟨false, true, true, true⟩ = .outside := by decide
example : venueResponse ⟨true, false, true, true⟩ = .outside := by decide
example : venueResponse ⟨true, true, false, true⟩ = .outside := by decide
example : award { obtained := { bonusFen := 100 } } = none := by decide
example : award { commendationFraud := true, obtained := { honor := true } } =
    some { honor := true } := by decide
example : award { rewardFraud := true, obtained := { certificate := true, bonusFen := 1 } } =
    some { certificate := true, bonusFen := 1 } := by decide

end CnLaw.Semantics.ScienceSupport
