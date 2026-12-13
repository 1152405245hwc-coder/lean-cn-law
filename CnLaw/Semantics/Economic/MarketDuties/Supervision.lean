import CnLaw.Kernel.Interpretation

/-!
Scoped checks under four different statutes. Missing an express ground in one provision
does not resolve refusal rights or powers under other provisions.
-/
namespace CnLaw.Semantics.MarketDuties

/-! 《统计法》第 38 条。县级以上政府统计机构监督检查。人数义务、明示拒绝事由、
以及调查统计违法行为或核查数据时登记保存有关材料的内部批准分开判断。 -/
namespace Statistics

def crew (count : Nat) (credentials : Bool) : Prop := 2 ≤ count ∧ credentials

def expressRefusal (credentials : Bool) : Prop := credentials = false

def preservation (count : Nat) (credentials investigationOrCheck headApproval : Bool) : Prop :=
  crew count credentials ∧ investigationOrCheck ∧ headApproval

theorem staffing_without_express_refusal (n : Nat) (shown : Bool) :
    (¬ crew n shown ∧ ¬ expressRefusal shown) ↔ n < 2 ∧ shown = true := by
  cases shown <;> simp [crew, expressRefusal]

theorem approval_is_additional (n : Nat) (shown task approved : Bool) (h : crew n shown) :
    preservation n shown task approved ↔ task = true ∧ approved = true := by
  simp [preservation, h]

theorem records : preservation 2 true true true ∧ ¬ preservation 2 true true false ∧
    ¬ crew 1 true ∧ ¬ expressRefusal true ∧ expressRefusal false := by
  simp [preservation, crew, expressRefusal]

end Statistics

/-! 《银行业监督管理法》第 34 条。审慎监管现场检查，按未完整出示证件与通知书
理解拒绝条款。第 1 款第 3 项的封存对象另须核实有关资料的转移、隐匿或毁损风险。 -/
namespace BankInspection

def inspectionTeam (n : Nat) (credentials notice : Bool) : Prop :=
  2 ≤ n ∧ credentials ∧ notice

def refusal (n : Nat) (credentials notice : Bool) : Prop :=
  n < 2 ∨ ¬ (credentials = true ∧ notice = true)

/-- 对照读法仅将两件全未出示计入证件事由。与上一读法均留待复核。 -/
def refusalBothAbsent (n : Nat) (credentials notice : Bool) : Prop :=
  n < 2 ∨ (credentials = false ∧ notice = false)

theorem missing_document_boundary (n : Nat) (c d : Bool) :
    (refusal n c d ∧ ¬ refusalBothAbsent n c d) ↔ 2 ≤ n ∧ c ≠ d := by
  cases c <;> cases d <;> simp [refusal, refusalBothAbsent]

/-- 《银行业监督管理法》第34条第2款。检查人员至少两名时，只出示一类文件的拒绝权范围随解释而不同，待法学复核。 -/
theorem readings_diverge (n : Nat) :
    CnLaw.Interpretation.DisagreeOn (fun _ : Bool × Bool => True)
      (fun x => refusal n x.1 x.2) (fun x => refusalBothAbsent n x.1 x.2) ↔ 2 ≤ n := by
  by_cases h : n < 2
  · simp [CnLaw.Interpretation.DisagreeOn, refusal, refusalBothAbsent, h, Nat.not_le.mpr h]
  · refine ⟨fun _ => Nat.le_of_not_gt h, fun _ => ⟨(true, false), trivial, Or.inl ?_⟩⟩
    simp [refusal, refusalBothAbsent, h]

def maySeal (n : Nat) (credentials notice approval related atRisk : Bool) : Prop :=
  approval ∧ inspectionTeam n credentials notice ∧ related ∧ atRisk

theorem no_refusal_still_insufficient (n : Nat) (c d a related risk : Bool) :
    (¬ refusal n c d ∧ ¬ maySeal n c d a related risk) ↔
    inspectionTeam n c d ∧ (a = false ∨ related = false ∨ risk = false) := by
  simp only [refusal, inspectionTeam, maySeal, not_or, Nat.not_lt, Classical.not_not]
  cases a <;> cases related <;> cases risk <;> simp

theorem single_officer (c d : Bool) : refusal 1 c d ∧ ¬ Statistics.expressRefusal true := by
  simp [refusal, Statistics.expressRefusal]

theorem sealing_examples : maySeal 2 true true true true true ∧
    ¬ maySeal 2 true true true true false ∧ refusal 2 false true ∧ refusal 2 true false := by
  simp [maySeal, inspectionTeam, refusal]

end BankInspection

/-! 《期货和衍生品法》第 62 条。第一款每一申请事项单独处理，多个事由不相互覆盖。
第 1、2、4 项纳入普通组，第 5 项限监管机构已规定的其他重大事项。 -/
namespace FuturesApproval

structure Changes where
  reorganization : Bool   -- merger, division, suspension, dissolution or bankruptcy application
  controller : Bool       -- major shareholder or actual controller
  capital : Bool
  equity : Bool
  businessScope : Bool
  designatedOther : Bool

def short (x : Changes) : Prop := (x.capital ∧ x.equity) ∨ x.designatedOther = true
def ordinary (x : Changes) : Prop := x.reorganization ∨ x.controller ∨ x.businessScope = true

/-- Decision may grant or refuse. None records no decision yet. -/
def met (span accepted : Nat) (decision : Option Nat) : Prop :=
  ∃ d, decision = some d ∧ accepted ≤ d ∧ d ≤ accepted + span

def complete (x : Changes) (a : Nat) (fast regular : Option Nat) : Prop :=
  (short x → met 20 a fast) ∧ (ordinary x → met 60 a regular)

theorem two_clocks (x : Changes) (a f r : Nat) (hs : short x) (ho : ordinary x) :
    complete x a (some f) (some r) ↔
      a ≤ f ∧ f ≤ a + 20 ∧ a ≤ r ∧ r ≤ a + 60 := by
  simp [complete, hs, ho, met, and_assoc]

theorem unacted (x : Changes) (a : Nat) :
    complete x a none none ↔ ¬ short x ∧ ¬ ordinary x := by
  simp [complete, met]

theorem mixed_change (a : Nat) :
    let x : Changes := ⟨false, false, true, true, true, false⟩
    complete x a (some (a+20)) (some (a+60)) ∧
    ¬ complete x a (some (a+21)) (some (a+21)) ∧
    ¬ short { x with equity := false } ∧ short { x with capital := false, designatedOther := true } := by
  simp [complete, short, ordinary, met]

end FuturesApproval

/-! 《中国人民银行法》第 28 至 30 条。商业银行期限限整月合同。不对其他单位套用这一年期。
国务院决定须明确指向该非银行金融机构。政府财政透支、直接认购或包销政府债券另列。 -/
namespace CentralBank

inductive Operation where
  | commercialLoan (months : Nat) (policyNeed : Bool)
  | nonbankLoan (specificDecision : Bool)
  | localGovernmentOrDepartmentLoan
  | otherUnitOrIndividualLoan
  | guarantee
  | fiscalOverdraft
  | directSubscriptionOrUnderwriting

inductive Assessment where
  | discretionary | specificException | barred | policyGroundMissing
  deriving DecidableEq

def assess : Operation → Assessment
  | .commercialLoan months need =>
    if months > 12 then .barred else if need then .discretionary else .policyGroundMissing
  | .nonbankLoan true => .specificException
  | _ => .barred

theorem commercial_limit (n : Nat) (need : Bool) :
    assess (.commercialLoan n need) = .discretionary ↔ n ≤ 12 ∧ need = true := by
  by_cases h : n > 12
  · simp [assess, h, Nat.not_le.mpr h]
  · cases need <;> simp [assess, h, Nat.le_of_not_gt h]

theorem no_transfer (op : Operation) :
    assess op = .specificException ↔ op = .nonbankLoan true := by
  cases op with
  | commercialLoan m need =>
    simp [assess]
    split <;> cases need <;> simp
  | nonbankLoan decision => cases decision <;> simp [assess]
  | _ => simp [assess]

theorem limits : assess (.commercialLoan 12 true) = .discretionary ∧
    assess (.commercialLoan 13 true) = .barred ∧ assess (.nonbankLoan true) = .specificException ∧
    assess (.nonbankLoan false) = .barred ∧ assess .guarantee = .barred := by decide

end CentralBank

end CnLaw.Semantics.MarketDuties
