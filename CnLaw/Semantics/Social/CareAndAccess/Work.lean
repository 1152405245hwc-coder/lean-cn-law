/-! 招录、用工与工作场所。所有例外与事实均按当事人、行为和岗位分别查明。 -/
namespace CnLaw.Semantics.CareAndAccess

/-! 妇女权益保障法第 43 条、第 44 条第 1 款。国家另有规定仅在其适用范围内排除对应行为。
五项行为可并存，询问婚育限于超出个人基本信息的情形。 -/
namespace Recruitment

inductive Conduct where
  | menOnlyOrPreferred | familyInquiry | pregnancyTest | marriageOrBirthCondition
  | otherSexBasedExclusionOrHigherBar
  deriving DecidableEq

structure Record where
  occurred : Conduct → Bool
  exception : Conduct → Bool
  hired : Bool
  lawfulContractOrServiceAgreement : Bool
  protectionClause : Bool
  restriction : Bool

def violation (r : Record) (c : Conduct) := r.occurred c && !r.exception c

def complies (r : Record) : Bool :=
  ![Conduct.menOnlyOrPreferred, .familyInquiry, .pregnancyTest,
    .marriageOrBirthCondition, .otherSexBasedExclusionOrHigherBar].any (violation r) &&
  (!r.hired || (r.lawfulContractOrServiceAgreement && r.protectionClause && !r.restriction))

theorem exhaustive (r : Record) :
    complies r = true ↔
      (∀ c, r.occurred c = true → r.exception c = true) ∧
      (r.hired → r.lawfulContractOrServiceAgreement ∧ r.protectionClause ∧ ¬r.restriction) := by
  have all : ∀ (p : Conduct → Prop), (∀ c, p c) ↔
      p .menOnlyOrPreferred ∧ p .familyInquiry ∧ p .pregnancyTest ∧
      p .marriageOrBirthCondition ∧ p .otherSexBasedExclusionOrHigherBar := by
    intro p
    constructor
    · exact fun h => ⟨h _, h _, h _, h _, h _⟩
    · rintro ⟨a,b,c,d,e⟩ x
      cases x <;> assumption
  have cond (a b : Bool) : (a = true → b = true) ↔ (a = false ∨ b = true) := by
    cases a <;> simp
  rw [all]
  cases h : r.hired <;> simp [complies, List.any, violation, h, and_assoc, cond]

theorem contract_not_waived (r : Record) (h : r.hired) (b : r.restriction) :
    complies r = false := by simp [complies, h, b]

theorem exception_per_act :
    let x : Record := ⟨fun _ => true, fun c => decide (c ≠ .pregnancyTest),
      false, false, false, false⟩
    complies x = false ∧ complies {x with exception := fun _ => true} = true := by decide

end Recruitment

/-! 职业病防治法第 35 条第 2 款。分别核对安排接害作业、调离安置及解除或终止合同。
岗位是否落在职业禁忌范围、检查所见是否与本职业相关均为已经认定的事实。 -/
namespace HealthCheck

structure Plan where
  assignedExposure : Bool
  preCheck : Bool
  assignedContraindicated : Bool
  workRelatedFinding : Bool
  transferred : Bool
  resettled : Bool
  rescind : Bool
  terminate : Bool
  exitCheck : Bool

def defects (p : Plan) : List Nat :=
  (if p.assignedExposure && !p.preCheck then [1] else []) ++
  (if p.assignedContraindicated then [2] else []) ++
  (if p.workRelatedFinding && !(p.transferred && p.resettled) then [3] else []) ++
  (if (p.rescind || p.terminate) && !p.exitCheck then [4] else [])

theorem clear_iff (p : Plan) :
    defects p = [] ↔
      (p.assignedExposure → p.preCheck) ∧ ¬ p.assignedContraindicated ∧
      (p.workRelatedFinding → p.transferred ∧ p.resettled) ∧
      (p.rescind ∨ p.terminate → p.exitCheck) := by
  simp [defects, ite_eq_right_iff]

theorem transfer_alone_insufficient (p : Plan) (f : p.workRelatedFinding)
    (t : p.transferred) (r : ¬ p.resettled) : 3 ∈ defects p := by
  simp [defects, f, t, r]

theorem independent_checks :
    let p : Plan := ⟨true,true,false,true,true,false,false,true,false⟩
    defects p = [3,4] ∧ defects {p with resettled := true, exitCheck := true} = [] := by decide

end HealthCheck

/-! 安全生产法第 24 条和第 26 条第 4 款。一个单位可能兼有多类业务。
单位分类由外部核实。通知义务仅核对管理人员的任免事件。 -/
namespace SafetyStaff

structure Activity where
  mining : Bool
  smelting : Bool
  construction : Bool
  transport : Bool
  hazardousProduction : Bool
  hazardousBusiness : Bool
  hazardousStorage : Bool
  hazardousLoadingOrUnloading : Bool

def special (a : Activity) :=
  a.mining || a.smelting || a.construction || a.transport || a.hazardousProduction ||
  a.hazardousBusiness || a.hazardousStorage || a.hazardousLoadingOrUnloading

def staffing (a : Activity) (workers : Nat) (unit full part : Bool) : Bool :=
  if special a || decide (workers > 100) then unit || full else full || part

def notify (a : Activity) (appointmentOrRemoval : Bool) :=
  appointmentOrRemoval &&
    (a.hazardousProduction || a.hazardousStorage || a.mining || a.smelting)

theorem part_time_only (a : Activity) (n : Nat) :
    staffing a n false false true = true ↔ ¬ special a ∧ n ≤ 100 := by
  simp [staffing]

theorem notification_subset (a : Activity) (h : notify a true) (n : Nat) :
    staffing a n false false true = false := by
  have s : special a = true := by
    simp only [special, Bool.or_eq_true]
    simp [notify] at h
    rcases h with (((h|h)|h)|h) <;> simp [h]
  simp [staffing, s]

theorem hundred_and_transport :
    let ordinary : Activity := ⟨false,false,false,false,false,false,false,false⟩
    let transport := {ordinary with transport := true}
    staffing ordinary 100 false false true ∧ ¬ staffing ordinary 101 false false true ∧
    ¬ staffing transport 100 false false true ∧ staffing transport 100 true false false ∧
    ¬ notify transport true ∧ notify {transport with mining := true} true := by decide

end SafetyStaff
end CnLaw.Semantics.CareAndAccess
