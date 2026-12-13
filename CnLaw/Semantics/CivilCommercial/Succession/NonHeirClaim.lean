import CnLaw.Semantics.CivilCommercial.Succession.TestamentaryBequestDiscretion

/-!
# 继承人以外之人的酌给数额比较与独立诉权

依据2021年1月1日起施行的《民法典》第1131条及
继承编解释（一）第20、21条。

复用既有酌给资格模型，独立输入实际分给数额、继承人比较对象、
权利受侵害事实和裁判结果。不将拟分给数额视为实际所得。
金额统一采用整数分，不计算具体适当份额，不覆盖解释第41条。
-/

namespace CnLaw.Semantics.Succession.NonHeirClaim

open CnLaw.Semantics.TestamentaryBequestDiscretion

/-- 选定的同一遗产中的继承人比较对象及其实际所得。 -/
inductive HeirReference where
  | absent
  | pending
  | known (fen : Nat)
  deriving Repr, DecidableEq

/-- 第20条数额比较，不表示具体数额已经符合适当性要求。 -/
inductive AmountComparison where
  | notApplicable
  | noComparator
  | pending
  | known (relation : Ordering)
  deriving Repr, DecidableEq

/-- 第21条所涉权利受侵害事实，由外部核定。 -/
inductive Infringement where
  | yes
  | no
  | pending
  deriving Repr, DecidableEq

/-- 第21条规定的本人独立起诉权。 -/
inductive Standing where
  | independentRight
  | notTriggered
  | pending
  deriving Repr, DecidableEq

/-- 外部输入的诉请裁判结果，不由本模块计算。 -/
inductive MeritsOutcome where
  | unresolved
  | granted
  | notGranted
  deriving Repr, DecidableEq

structure ClaimFacts where
  shareCase : Art1131EstateShareCase
  actualAllotmentFen : Option Nat
  heirReference : HeirReference
  infringement : Infringement
  meritsOutcome : MeritsOutcome
  deriving Repr, DecidableEq

/-- 第20条：资格成立时比较实际分给数额。
无比较对象与数额待核分别保留；等额亦为独立结果。 -/
def relativeAmount (f : ClaimFacts) : AmountComparison :=
  if isEligibleForArt1131Share f.shareCase then
    match f.heirReference with
    | .absent => .noComparator
    | .pending => .pending
    | .known b =>
      match f.actualAllotmentFen with
      | none => .pending
      | some a =>
        .known (if a < b then .lt else if b < a then .gt else .eq)
  else
    .notApplicable

/-- 第21条：具备第1131条资格且依法取得遗产权利受到侵犯时，
本人有权以独立诉讼主体资格向人民法院起诉。
未触发仅指本条路径，不表示排除其他诉讼依据。 -/
def standing (f : ClaimFacts) : Standing :=
  if isEligibleForArt1131Share f.shareCase then
    match f.infringement with
    | .yes => .independentRight
    | .no => .notTriggered
    | .pending => .pending
  else
    .notTriggered

/-! ## 一、第20条：实际所得的相对数额 -/

theorem known_comparison_iff (f : ClaimFacts) (a b : Nat)
    (h : isEligibleForArt1131Share f.shareCase = true)
    (ha : f.actualAllotmentFen = some a)
    (hb : f.heirReference = .known b) :
    (relativeAmount f = .known .lt ↔ a < b) ∧
    (relativeAmount f = .known .eq ↔ a = b) ∧
    (relativeAmount f = .known .gt ↔ b < a) := by
  by_cases hl : a < b
  · have hg : ¬ b < a := by omega
    have he : a ≠ b := by omega
    simp [relativeAmount, h, ha, hb, hl, hg, he]
  · by_cases hg : b < a
    · have he : a ≠ b := by omega
      simp [relativeAmount, h, ha, hb, hl, hg, he]
    · have he : a = b := by omega
      simp [relativeAmount, h, ha, hb, he]

theorem comparison_not_applicable_iff (f : ClaimFacts) :
    relativeAmount f = .notApplicable ↔
      isEligibleForArt1131Share f.shareCase = false := by
  cases h : isEligibleForArt1131Share f.shareCase <;>
    cases hr : f.heirReference <;>
    cases ha : f.actualAllotmentFen <;>
    simp [relativeAmount, h, hr, ha]

theorem comparison_no_comparator_iff (f : ClaimFacts) :
    relativeAmount f = .noComparator ↔
      isEligibleForArt1131Share f.shareCase = true ∧
        f.heirReference = .absent := by
  cases h : isEligibleForArt1131Share f.shareCase <;>
    cases hr : f.heirReference <;>
    cases ha : f.actualAllotmentFen <;>
    simp [relativeAmount, h, hr, ha]

theorem comparison_pending_iff (f : ClaimFacts) :
    relativeAmount f = .pending ↔
      isEligibleForArt1131Share f.shareCase = true ∧
        (f.heirReference = .pending ∨
          (f.heirReference ≠ .absent ∧
            f.actualAllotmentFen = none)) := by
  cases h : isEligibleForArt1131Share f.shareCase <;>
    cases hr : f.heirReference <;>
    cases ha : f.actualAllotmentFen <;>
    simp [relativeAmount, h, hr, ha]

/-! ## 二、第21条：独立诉权 -/

theorem standing_right_iff (f : ClaimFacts) :
    standing f = .independentRight ↔
      isEligibleForArt1131Share f.shareCase = true ∧
        f.infringement = .yes := by
  cases h : isEligibleForArt1131Share f.shareCase <;>
    cases hi : f.infringement <;>
    simp [standing, h, hi]

theorem standing_not_triggered_iff (f : ClaimFacts) :
    standing f = .notTriggered ↔
      isEligibleForArt1131Share f.shareCase = false ∨
        f.infringement = .no := by
  cases h : isEligibleForArt1131Share f.shareCase <;>
    cases hi : f.infringement <;>
    simp [standing, h, hi]

theorem standing_pending_iff (f : ClaimFacts) :
    standing f = .pending ↔
      isEligibleForArt1131Share f.shareCase = true ∧
        f.infringement = .pending := by
  cases h : isEligibleForArt1131Share f.shareCase <;>
    cases hi : f.infringement <;>
    simp [standing, h, hi]

/-! ## 三、事实与法律效果的独立性 -/

/-- 拟分给数额不能替代实际所得或侵害事实。 -/
theorem proposal_independent (f : ClaimFacts) (p : Option Nat) :
    let g := { f with shareCase := { f.shareCase with proposedAllotmentFen := p } }
    relativeAmount g = relativeAmount f ∧
      standing g = standing f := by
  exact ⟨rfl, rfl⟩

/-- 数额、比较对象及裁判结果不替代第21条触发条件。 -/
theorem standing_amounts_merits_independent
    (f : ClaimFacts) (a : Option Nat)
    (b : HeirReference) (m : MeritsOutcome) :
    standing { f with actualAllotmentFen := a, heirReference := b, meritsOutcome := m } =
      standing f := by
  rfl

/-- 侵害认定及裁判结果不改变既定数额之间的算术关系。 -/
theorem comparison_evidence_independent
    (f : ClaimFacts) (i : Infringement) (m : MeritsOutcome) :
    relativeAmount { f with infringement := i, meritsOutcome := m } =
      relativeAmount f := by
  rfl

/-! ## 四、非空边界见证 -/

/-- 第20条：少于、等于、多于均可比较；
未确定、明确零值及无比较对象不能混同。 -/
theorem comparison_examples :
    let f : ClaimFacts :=
      ⟨⟨false, true, false, 1000, some 900⟩,
        some 100, .known 200, .no, .unresolved⟩
    relativeAmount f = .known .lt ∧
    relativeAmount { f with actualAllotmentFen := some 200 } = .known .eq ∧
    relativeAmount { f with actualAllotmentFen := some 300 } = .known .gt ∧
    relativeAmount { f with actualAllotmentFen := some 0 } = .known .lt ∧
    relativeAmount { f with actualAllotmentFen := some 0, heirReference := .known 0 } =
      .known .eq ∧
    relativeAmount { f with actualAllotmentFen := none } = .pending ∧
    relativeAmount { f with heirReference := .absent } = .noComparator ∧
    relativeAmount { f with heirReference := .pending } = .pending ∧
    relativeAmount { f with actualAllotmentFen := none, heirReference := .absent } =
      .noComparator := by
  decide

/-- 少于继承人并不自动构成侵害。
固定数额，仅改变侵害事实，可以得到三种诉权判断。 -/
theorem less_not_infringement_examples :
    let f : ClaimFacts :=
      ⟨⟨false, false, true, 1000, none⟩,
        some 100, .known 200, .no, .unresolved⟩
    relativeAmount f = .known .lt ∧
    standing f = .notTriggered ∧
    standing { f with infringement := .yes } = .independentRight ∧
    standing { f with infringement := .pending } = .pending ∧
    relativeAmount { f with infringement := .pending } = .known .lt ∧
    standing { f with infringement := .yes, heirReference := .absent } =
      .independentRight := by
  decide

/-- 独立起诉权不等于诉请已获支持。
外部裁判结果的假设输入不表示本模块认可某一具体裁判。 -/
theorem standing_not_success_examples :
    let f : ClaimFacts :=
      ⟨⟨false, true, false, 1000, none⟩,
        none, .absent, .yes, .unresolved⟩
    let g := { f with meritsOutcome := .notGranted }
    standing f = .independentRight ∧
    f.meritsOutcome ≠ .granted ∧
    standing g = .independentRight ∧
    g.meritsOutcome = .notGranted ∧
    standing { f with shareCase := { f.shareCase with isStatutoryHeir := true } } =
      .notTriggered ∧
    relativeAmount { f with shareCase := { f.shareCase with isStatutoryHeir := true } } =
      .notApplicable := by
  decide

end CnLaw.Semantics.Succession.NonHeirClaim
