/-!
Checks on independent stages of a transaction. Facts and classifications are external.
Amounts are integer fen. Dates for advance publication are ordered day indices.
-/
namespace CnLaw.Semantics.MarketDuties

/-! 《邮政法》第 19 条。完整一周，以七天逐日投递次数为输入。
边远地区及乡镇其他地区另查邮政管理部门规定，不推定适用城市或乡镇政府所在地口径。 -/
namespace Postal

inductive Area where
  | city | townshipSeat | separateRules

structure Week where
  openDays : Fin 8
  deliveries : Fin 7 → Nat

def total (w : Week) : Nat :=
  w.deliveries 0 + w.deliveries 1 + w.deliveries 2 + w.deliveries 3 +
    w.deliveries 4 + w.deliveries 5 + w.deliveries 6

def minimum (w : Week) : Area → Option Bool
  | .city => some (decide (6 ≤ w.openDays.val ∧ ∀ d, 1 ≤ w.deliveries d))
  | .townshipSeat => some (decide (5 ≤ w.openDays.val ∧ 5 ≤ total w))
  | .separateRules => none

theorem daily_implies_weekly (w : Week) (h : minimum w .city = some true) :
    minimum w .townshipSeat = some true := by
  simp [minimum] at h ⊢
  have h0 := h.2 0
  have h1 := h.2 1
  have h2 := h.2 2
  have h3 := h.2 3
  have h4 := h.2 4
  unfold total
  omega

/-- Even an arbitrary volume on one day cannot replace missing days in a city. -/
theorem concentrated (n : Nat) (h : 5 ≤ n) :
    let w : Week := ⟨6, fun d => if d = 0 then n else 0⟩
    minimum w .townshipSeat = some true ∧ minimum w .city = some false ∧
      minimum w .separateRules = none := by
  dsimp
  simp [minimum, total, h]
  exact ⟨by decide, fun _ => ⟨1, fun h => False.elim ((by decide : (1 : Fin 7) ≠ 0) h)⟩⟩

end Postal

/-! 《标准化法》第 27 条。就企业执行的各项标准逐项核对编号、名称与自行制定时的
附加公开项目。公共平台渠道属于鼓励事项。技术达标与信息公开分别核对。 -/
namespace Standards

structure Record where
  ownEnterpriseStandard : Bool
  product : Bool
  numberPublished : Bool
  namePublished : Bool
  functionPublished : Bool
  performancePublished : Bool
  onPublicPlatform : Bool
  meetsTechnicalRequirements : Bool

def published (x : Record) : Prop :=
  x.numberPublished ∧ x.namePublished ∧
  (x.ownEnterpriseStandard = true → x.functionPublished ∧
    (x.product = true → x.performancePublished = true))

def bothChecks (x : Record) : Prop := published x ∧ x.meetsTechnicalRequirements = true

theorem platform_independent (x : Record) (flag : Bool) :
    bothChecks { x with onPublicPlatform := flag } ↔ bothChecks x := by rfl

theorem service_vs_product (x : Record) :
    (published { x with product := false } ∧ ¬ published { x with product := true }) ↔
    x.numberPublished ∧ x.namePublished ∧ x.ownEnterpriseStandard ∧
      x.functionPublished ∧ x.performancePublished = false := by
  cases x with
  | mk own product num name fn perf platform tech =>
    cases own <;> cases fn <;> cases perf <;> simp [published, and_assoc] <;> exact fun hn hm => ⟨hn, hm⟩

theorem publication_not_conformity :
    let x : Record := ⟨true, true, true, true, true, true, true, false⟩
    published x ∧ ¬ bothChecks x ∧ bothChecks { x with meetsTechnicalRequirements := true } := by
  simp [published, bothChecks]

end Standards

/-! 《产品质量法》第 41 至 43 条。受害人请求对象、生产者免责、销售者责任与赔偿后追偿分开。
先核实缺陷与损害间的因果关系。追偿方向只在最终责任归属另经认定后判断。 -/
namespace Product

structure Facts where
  causedByDefect : Bool
  injury : Bool
  otherProperty : Bool
  provedNotCirculated : Bool
  provedLaterDefect : Bool
  provedUndetectable : Bool
  sellerFaultCausedDefect : Bool
  producerIdentified : Bool
  supplierIdentified : Bool

def claim (x : Facts) : Prop := x.causedByDefect ∧ (x.injury ∨ x.otherProperty = true)
def producer (x : Facts) : Prop :=
  claim x ∧ ¬ (x.provedNotCirculated ∨ x.provedLaterDefect ∨ x.provedUndetectable = true)
def seller (x : Facts) : Prop :=
  claim x ∧ (x.sellerFaultCausedDefect ∨ (x.producerIdentified = false ∧ x.supplierIdentified = false))

inductive Party where
  | producer | seller
  deriving DecidableEq

def recourse (x : Facts) (payer responsible : Party) (paid : Bool) : Prop :=
  claim x ∧ paid ∧ payer ≠ responsible

theorem innocent_seller (x : Facts) (h : claim x) (noFault : x.sellerFaultCausedDefect = false) :
    ¬ seller x ↔ x.producerIdentified = true ∨ x.supplierIdentified = true := by
  simp [seller, h, noFault]
  cases x.producerIdentified <;> cases x.supplierIdentified <;> simp

theorem defence_preserves_request (x : Facts) (h : claim x) :
    claim { x with provedLaterDefect := true } ∧ ¬ producer { x with provedLaterDefect := true } := by
  exact ⟨h, by simp [producer]⟩

theorem sale_recourse (x : Facts) (d : Party) (paid : Bool) (h : claim x) :
    recourse x .seller d paid ↔ paid = true ∧ d = .producer := by
  cases d <;> simp [recourse, h]

theorem traceability :
    let x : Facts := ⟨true, false, true, false, false, false, false, false, false⟩
    seller x ∧ ¬ seller { x with supplierIdentified := true } ∧
      ¬ claim { x with otherProperty := false } := by
  simp [claim, seller]

end Product

/-! 《政府采购法》第 31 条第 3 项和第 49 条。分别累计本项目添购与履行中补充合同金额，
两本台账可有交集，不以其中一个许可推定另一个。 -/
namespace Procurement

def addOn (goodsOrServices consistent support sameSupplierNecessary : Bool)
    (original purchases : Nat) : Prop :=
  goodsOrServices ∧ (consistent ∨ support = true) ∧ sameSupplierNecessary ∧ 10 * purchases ≤ original

def supplement (performance sameSubject unchanged negotiated : Bool)
    (original prior next : Nat) : Prop :=
  performance ∧ sameSubject ∧ unchanged ∧ negotiated ∧ 10 * (prior + next) ≤ original

theorem budget_left (o p n : Nat) :
    supplement true true true true o p n ↔ p ≤ o / 10 ∧ n ≤ o / 10 - p := by
  simp [supplement]
  omega

theorem no_splitting (o p a b : Nat) :
    supplement true true true true o p (a+b) ↔
    supplement true true true true o p a ∧ supplement true true true true o (p+a) b := by
  simp [supplement]
  omega

theorem independent_grounds (n : Nat) :
    supplement true true true true (10 * n) 0 n ∧
    ¬ addOn false true true true (10 * n) n ∧
    addOn true false true true (10 * n) n ∧
    ¬ supplement true true false true (10 * n) 0 n := by
  simp [supplement, addOn]

theorem cumulative_cap :
    supplement true true true true 109 6 4 ∧ ¬ supplement true true true true 109 6 5 := by
  simp [supplement]

end Procurement

/-! 《电子商务法》第 34 条。征求意见、公示和退出分别核验。承责按修改前规则，
不把七日提前公示误作退出请求的截止日期。 -/
namespace Platform

def procedure (prominent heard : Bool) (published effective : Nat) : Prop :=
  prominent ∧ heard ∧ published + 7 ≤ effective

def exitDuties (reject wantsExit blocked oldTerms : Bool) : Prop :=
  reject = true ∧ wantsExit = true → blocked = false ∧ oldTerms = true

theorem publication_edges (p : Nat) :
    procedure true true p (p + 7) ∧ ¬ procedure true true p (p + 6) ∧
    ¬ procedure false true p (p + 7) := by
  simp [procedure]

theorem exit_breach (r w b o : Bool) :
    ¬ exitDuties r w b o ↔ r ∧ w ∧ (b = true ∨ o = false) := by
  cases r <;> cases w <;> cases b <;> cases o <;> simp [exitDuties]

theorem independent (p : Nat) :
    procedure true true p (p + 7) ∧ ¬ exitDuties true true false false ∧
    exitDuties true true false true := by
  simp [procedure, exitDuties]

end Platform

/-! 《外商投资法》第 28、29 条。清单外按内外资一致原则管理。
按国家规定独立输入项目是否须核准、备案。这里仅检验所列门槛。 -/
namespace Investment

inductive Sector where
  | prohibited
  | restricted (met : Bool)
  | outsideList

def listPass : Sector → Prop
  | .prohibited => False
  | .restricted met => met = true
  | .outsideList => True

def project (s : Sector) (needApproval approved needRecord recorded : Bool) : Prop :=
  listPass s ∧ (needApproval = true → approved = true) ∧ (needRecord = true → recorded = true)

theorem procedural_obstacle (s : Sector) (a c b d : Bool) (h : listPass s) :
    ¬ project s a c b d ↔ (a ∧ c = false) ∨ (b ∧ d = false) := by
  cases a <;> cases c <;> cases b <;> cases d <;> simp [project, h]

theorem no_cure (s : Sector) :
    (∃ a c b d, project s a c b d) ↔ listPass s := by
  exact ⟨fun ⟨_, _, _, _, x⟩ => x.1, fun h => ⟨true, true, true, true, h, fun _ => rfl, fun _ => rfl⟩⟩

theorem outside_not_exempt : ¬ project .outsideList false false true false ∧
    project .outsideList false false true true ∧ ¬ project (.restricted false) true true true true ∧
    ¬ project .prohibited true true true true := by
  simp [project, listPass]

end Investment

end CnLaw.Semantics.MarketDuties
