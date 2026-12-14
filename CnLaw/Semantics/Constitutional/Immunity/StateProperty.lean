import CnLawNational.S.Constitutional.S052
import CnLawNational.S.Constitutional.S038

/-!
# 接受管辖、财产用途与司法强制措施豁免

外国国家豁免法第 13–15、21、22 条，外国中央银行财产司法强制措施豁免法第 1–3 条。
对同一项拟采取的财产保全或执行措施分别列示两法的国内条文结果，不预断何法优先。
事实均经外部核实。适用的条约、其他特权、主体归属及放弃的具体范围须分别审查。
-/
namespace CnLaw.Semantics.StateProperty

open CnLawNational.S.Constitutional

theorem sources_live :
    ([⟨S052.s_13, "1", some 0⟩, ⟨S052.s_13, "2", some 1⟩,
      ⟨S052.s_14, "1", some 0⟩, ⟨S052.s_15, "1", some 0⟩,
      ⟨S052.s_21, "1", some 0⟩, ⟨S052.s_22, "1", some 0⟩,
      ⟨S038.s_1, "1", some 0⟩, ⟨S038.s_2, "1", some 0⟩,
      ⟨S038.s_2, "2", some 1⟩, ⟨S038.s_3, "1", some 0⟩] : List Loc).all Loc.inForce = true := by
  decide

/-- 只按外国中央银行财产司法强制措施豁免法第 2 条所列主体及其财产归属分类，不由存放地点推定所有人。 -/
inductive Owner where
  | foreignCentralBank | regionalCentralBank
  | foreignMonetaryAuthority | regionalMonetaryAuthority | other
  deriving DecidableEq

/-- 两类金融管理机构均指实际履行中央银行职能者，区域指区域经济一体化组织。 -/
def centralProperty : Owner → Bool
  | .other => false
  | _ => true

structure Property where
  owner : Owner
  missionOfficial : Bool := false
  military : Bool := false
  heritageOrArchive : Bool := false
  valuedExhibit : Bool := false
  offeredForSale : Bool := false
  intendedForSale : Bool := false
  otherCourtExclusion : Bool := false

/-- 第 15 条六类可重叠。出售条件仅限定文化遗产、档案和有特定价值的展品。 -/
def excluded (p : Property) : Bool :=
  p.missionOfficial || p.military || centralProperty p.owner ||
    ((p.heritageOrArchive || p.valuedExhibit) && !p.offeredForSale && !p.intendedForSale) ||
    p.otherCourtExclusion

structure StateFacts where
  stateProperty : Bool
  submittedToJurisdiction : Bool := false
  expressWaiver : Bool := false
  earmarkedOrAllocated : Bool := false
  enforceEffectiveChineseRuling : Bool := false
  inChina : Bool := false
  commercialUse : Bool := false
  connectedWithSuit : Bool := false
  lowerTreatment : Bool := false
  applicableTreatyDiffers : Bool := false

def commercialRoute (p : Property) (s : StateFacts) : Bool :=
  s.enforceEffectiveChineseRuling && s.inChina && s.commercialUse &&
    s.connectedWithSuit && !excluded p

/-- 两法各自的审查结果。例外命中只排除该条下的豁免，仍需另核程序要件。 -/
inductive Result where
  | outside | refer | immune | exceptionApplies
  deriving DecidableEq

def stateRule (p : Property) (s : StateFacts) : Result :=
  if !s.stateProperty then .outside
  else if s.applicableTreatyDiffers || s.lowerTreatment then .refer
  else if s.expressWaiver || s.earmarkedOrAllocated || commercialRoute p s then .exceptionApplies
  else .immune

/-- 单独记录中央银行或其所属国政府的书面放弃，以及针对该财产的指定。 -/
structure BankFacts where
  writtenByBank : Bool := false
  writtenByGovernment : Bool := false
  designated : Bool := false
  /-- 分别指对我国央行或特别行政区金融管理机构的财产不给予豁免或待遇较低。 -/
  lowerForCentralBank : Bool := false
  lowerForRegionalAuthority : Bool := false

def bankRule (p : Property) (b : BankFacts) : Result :=
  if !centralProperty p.owner then .outside
  else if b.lowerForCentralBank || b.lowerForRegionalAuthority then .refer
  else if b.writtenByBank || b.writtenByGovernment || b.designated then .exceptionApplies
  else .immune

theorem central_property_iff (o) :
    centralProperty o = true ↔ o = .foreignCentralBank ∨ o = .regionalCentralBank ∨
      o = .foreignMonetaryAuthority ∨ o = .regionalMonetaryAuthority := by
  cases o <;> decide

theorem commercial_route_iff (p s) :
    commercialRoute p s = true ↔
      s.enforceEffectiveChineseRuling = true ∧ s.inChina = true ∧ s.commercialUse = true ∧
      s.connectedWithSuit = true ∧ excluded p = false := by
  simp [commercialRoute, and_assoc]

theorem sale_scope (p : Property) (h : p.offeredForSale || p.intendedForSale) :
    excluded p = (p.missionOfficial || p.military || centralProperty p.owner ||
      p.otherCourtExclusion) := by
  simp only [Bool.or_eq_true] at h
  rcases h with h | h <;> simp [excluded, h]

theorem no_sale_exclusion (p : Property) (kind : p.heritageOrArchive || p.valuedExhibit)
    (h₁ : p.offeredForSale = false) (h₂ : p.intendedForSale = false) (s) :
    commercialRoute p s = false := by
  simp [commercialRoute, excluded, h₁, h₂, kind]

theorem state_outside_iff (p s) :
    stateRule p s = .outside ↔ s.stateProperty = false := by
  simp [stateRule] <;> grind

theorem state_refer_iff (p s) :
    stateRule p s = .refer ↔ s.stateProperty = true ∧
      (s.applicableTreatyDiffers = true ∨ s.lowerTreatment = true) := by
  simp [stateRule] <;> grind

theorem state_exception_iff (p s) :
    stateRule p s = .exceptionApplies ↔
      s.stateProperty = true ∧ s.applicableTreatyDiffers = false ∧ s.lowerTreatment = false ∧
      (s.expressWaiver = true ∨ s.earmarkedOrAllocated = true ∨ commercialRoute p s = true) := by
  simp [stateRule] <;> grind

theorem jurisdiction_alone (p s accepted) :
    stateRule p { s with submittedToJurisdiction := accepted } = stateRule p s := by
  rfl

theorem central_blocks_only_commercial (p s) (c : centralProperty p.owner = true) :
    commercialRoute p s = false ∧
    (stateRule p s = .exceptionApplies ↔
       s.stateProperty = true ∧ s.applicableTreatyDiffers = false ∧ s.lowerTreatment = false ∧
       (s.expressWaiver = true ∨ s.earmarkedOrAllocated = true)) := by
  simp [state_exception_iff, commercialRoute, excluded, c]

theorem bank_outside_iff (p b) :
    bankRule p b = .outside ↔ p.owner = .other := by
  cases h : p.owner <;> simp [bankRule, h, centralProperty] <;> grind

theorem bank_refer_iff (p b) :
    bankRule p b = .refer ↔ centralProperty p.owner = true ∧
      (b.lowerForCentralBank = true ∨ b.lowerForRegionalAuthority = true) := by
  simp [bankRule] <;> grind

theorem bank_exception_iff (p b) :
    bankRule p b = .exceptionApplies ↔
      centralProperty p.owner = true ∧ b.lowerForCentralBank = false ∧
      b.lowerForRegionalAuthority = false ∧
      (b.writtenByBank = true ∨ b.writtenByGovernment = true ∨ b.designated = true) := by
  simp [bankRule] <;> grind

/-- 对两法同时覆盖的财产，在无条约或对等转介时，精确定位两路结果不一致的条件。 -/
theorem overlap_agreement (p : Property) (s : StateFacts) (b : BankFacts)
    (c : centralProperty p.owner = true) (hs : s.stateProperty = true)
    (ht : s.applicableTreatyDiffers = false) (hl : s.lowerTreatment = false)
    (hc : b.lowerForCentralBank = false) (hr : b.lowerForRegionalAuthority = false) :
    stateRule p s = bankRule p b ↔
      (s.expressWaiver || s.earmarkedOrAllocated) =
      (b.writtenByBank || b.writtenByGovernment || b.designated) := by
  have hj := (central_blocks_only_commercial p s c).1
  simp only [stateRule, bankRule, c, hs, ht, hl, hc, hr, hj, Bool.or_false]
  cases (s.expressWaiver || s.earmarkedOrAllocated) <;>
    cases (b.writtenByBank || b.writtenByGovernment || b.designated) <;> decide

private def ordinary : Property := { owner := .other }
private def reserve : Property := { owner := .foreignCentralBank }
private def execute : StateFacts :=
  { stateProperty := true, enforceEffectiveChineseRuling := true, inChina := true,
    commercialUse := true, connectedWithSuit := true }

example : stateRule ordinary { stateProperty := true, submittedToJurisdiction := true } =
    .immune := by decide
example : stateRule ordinary execute = .exceptionApplies := by decide
example : stateRule ordinary { execute with inChina := false } = .immune := by decide
example : stateRule ordinary { execute with connectedWithSuit := false } = .immune := by decide
example : stateRule ordinary { execute with enforceEffectiveChineseRuling := false } =
    .immune := by decide
example : stateRule { ordinary with heritageOrArchive := true } execute = .immune := by decide
example : stateRule { ordinary with valuedExhibit := true, intendedForSale := true } execute =
    .exceptionApplies := by decide
example : stateRule { ordinary with missionOfficial := true, offeredForSale := true } execute =
    .immune := by decide
example : stateRule reserve execute = .immune ∧ bankRule reserve {} = .immune := by decide
example : stateRule reserve { execute with earmarkedOrAllocated := true } =
    .exceptionApplies := by decide
example : bankRule reserve { writtenByBank := true } = .exceptionApplies ∧
    stateRule reserve execute = .immune := by decide
example : bankRule reserve { writtenByGovernment := true } = .exceptionApplies := by decide
example : bankRule { owner := .regionalMonetaryAuthority } { designated := true } =
    .exceptionApplies := by decide
example : bankRule ordinary { designated := true } = .outside := by decide
example : bankRule reserve { lowerForRegionalAuthority := true } = .refer := by decide
example : stateRule reserve { execute with applicableTreatyDiffers := true } = .refer := by decide
example : stateRule reserve { execute with lowerTreatment := true } = .refer := by decide

end CnLaw.Semantics.StateProperty
