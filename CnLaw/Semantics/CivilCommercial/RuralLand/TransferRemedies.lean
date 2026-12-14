import CnLaw.Kernel.Interpretation
import CnLawNational.S.CivilCommercial.S017

/-!
# 家庭承包土地经营权流转中的解除、终止请求与再流转

《农村土地承包法》（2018 年修正，2019-01-01 施行）第 42、46、64 条，
《农村土地经营权流转管理办法》（农业农村部令 2021 年第 1 号，2021-03-01 施行）
第 12、20 条。限受让方即相应土地经营权人、适用这两份文本的家庭承包耕地。
这里只判别条文所列的事由，未裁判合同是否已解除或终止。
-/
namespace CnLaw.Semantics.RuralLand.TransferRemedies

open CnLawNational.S.CivilCommercial.S017

theorem sources_live :
    ([⟨s_42, "1", some 0⟩, ⟨s_46, "1", some 0⟩, ⟨s_64, "1", some 0⟩] :
      List Loc).all Loc.inForce = true := by decide

/-- 各次弃耕抛荒分别记录已经核定的连续满年数。相邻记录之间已有复耕等中断。
零表示不足一年，空表表示未发生。严重性、擅自性和期间起止由外部认定。 -/
structure Conduct where
  changedAgriculturalUseWithoutAuthority : Bool
  idleSpells : List Nat
  seriousLandDamage : Bool
  seriousEcologicalDamage : Bool
  otherSeriousBreach : Bool

def longIdle (spells : List Nat) : Bool :=
  spells.any fun years => decide (2 ≤ years)

theorem longIdle_iff (spells : List Nat) :
    longIdle spells = true ↔ ∃ n ∈ spells, 2 ≤ n := by
  simp [longIdle]

/-- 即使累计多年，只要每次连续期间均不足两年，仍不符合本项。 -/
theorem no_aggregation (spells : List Nat) :
    longIdle spells = false ↔ ∀ n ∈ spells, n < 2 := by
  simp [longIdle]

theorem interrupted (xs ys : List Nat) :
    longIdle (xs ++ ys) = (longIdle xs || longIdle ys) := by
  simp [longIdle]

theorem reaching_second_year (xs ys : List Nat)
    (hx : longIdle xs = false) (hy : longIdle ys = false) :
    longIdle (xs ++ 1 :: ys) = false ∧ longIdle (xs ++ 2 :: ys) = true := by
  rw [interrupted, interrupted, hx]
  unfold longIdle at hy ⊢
  simp [hy]

/-- 第 64 条明列事由，同时也是第 42 条前三项。 -/
def listed (c : Conduct) : Bool :=
  c.changedAgriculturalUseWithoutAuthority || longIdle c.idleSpells ||
    c.seriousLandDamage || c.seriousEcologicalDamage

/-- 第 42 条，承包方单方解除禁令的例外，含第四项。 -/
def contractorException (c : Conduct) : Bool :=
  listed c || c.otherSeriousBreach

theorem contractor_iff (c : Conduct) :
    contractorException c = true ↔
    c.changedAgriculturalUseWithoutAuthority = true ∨ (∃ n ∈ c.idleSpells, 2 ≤ n) ∨
      c.seriousLandDamage = true ∨ c.seriousEcologicalDamage = true ∨
      c.otherSeriousBreach = true := by
  simp [contractorException, listed, longIdle_iff, or_assoc]

/-- 只判断发包方的终止请求。第 64 条列举与办法第 20 条“有以上情形”分列。
none 表示在有相应事由的情况下，合理期限内未解除这一事实仍待认定。 -/
def request (ground : Bool) (inaction : Option Bool) : Option Bool :=
  if ground then inaction else some false

def statutoryRequest (c : Conduct) := request (listed c)
def measuresRequest (c : Conduct) := request (contractorException c)

theorem request_unknown_iff (g t) :
    request g t = none ↔ g = true ∧ t = none := by cases g <;> simp [request]

theorem statutory_iff (c t) :
    statutoryRequest c t = some true ↔
      (c.changedAgriculturalUseWithoutAuthority = true ∨ (∃ n ∈ c.idleSpells, 2 ≤ n) ∨
        c.seriousLandDamage = true ∨ c.seriousEcologicalDamage = true) ∧
      t = some true := by
  have hg : listed c = true ↔
      c.changedAgriculturalUseWithoutAuthority = true ∨ (∃ n ∈ c.idleSpells, 2 ≤ n) ∨
      c.seriousLandDamage = true ∨ c.seriousEcologicalDamage = true := by
    simp [listed, longIdle_iff, or_assoc]
  rw [← hg]
  cases hl : listed c <;> simp [statutoryRequest, request, hl]

theorem measures_iff (c t) :
    measuresRequest c t = some true ↔ contractorException c = true ∧ t = some true := by
  unfold measuresRequest request
  split <;> simp_all

theorem statutory_implies_measures (c t) (h : statutoryRequest c t = some true) :
    measuresRequest c t = some true := by
  unfold statutoryRequest request at h
  split at h
  · simp_all [measures_iff, contractorException]
  · contradiction

/-- 比较两个文本的肯定分支。待核不等于否定，另由 pending_difference 刻画。 -/
theorem measures_only_iff (c t) :
    measuresRequest c t = some true ∧ statutoryRequest c t = some false ↔
      c.otherSeriousBreach = true ∧ listed c = false ∧ t = some true := by
  cases hl : listed c <;> simp [measures_iff, statutoryRequest, request, contractorException, hl]
  grind

theorem pending_difference (c) :
    measuresRequest c none = none ∧ statutoryRequest c none = some false ↔
      c.otherSeriousBreach = true ∧ listed c = false := by
  cases hl : listed c <;> simp [measuresRequest, statutoryRequest, request, contractorException, hl]

/-- 《农村土地承包法》第 64 条列举的事由，与配套规章回指前款全文时的范围有别。
固定承包方在合理期限内未解除，比较回指按全文读与依上位法限缩两种读法。
第 20 条第 2 款属于《农村土地经营权流转管理办法》，不作为同一法律内部冲突入库。
分歧见证随第 64 条登记，交民商法队列 #443 复核，不对裁判应采口径作决定。 -/
theorem scope_divergence :
    Interpretation.DisagreeOn (fun c : Conduct => contractorException c = true)
      (fun c => measuresRequest c (some true) = some true)
      (fun c => statutoryRequest c (some true) = some true) := by
  exact ⟨⟨false, [], false, false, true⟩, rfl, Or.inl ⟨rfl, by decide⟩⟩

/-- 仅核再流转的书面同意和备案。两种备案对象分别取证，可以实际重合。
区分事先取得、再流转当时才取得和届时未取得。这里只比对明示要件，不推定合同效力。 -/
inductive WrittenConsent where
  | prior | atTransfer | missingAtTransfer
  deriving DecidableEq

structure ReTransfer where
  consent : WrittenConsent
  collectiveFiled : Bool
  awardingPartyFiled : Bool

def statute46 (r : ReTransfer) : Bool :=
  decide (r.consent ≠ .missingAtTransfer) && r.collectiveFiled

def measures12 (r : ReTransfer) : Bool :=
  decide (r.consent = .prior) && r.awardingPartyFiled

theorem statute46_iff (r : ReTransfer) :
    statute46 r = true ↔
      (r.consent = .prior ∨ r.consent = .atTransfer) ∧ r.collectiveFiled = true := by
  cases r with
  | mk c f a => cases c <;> simp [statute46]

theorem both_filings_iff (r : ReTransfer) :
    statute46 r = true ∧ measures12 r = true ↔
      r.consent = .prior ∧ r.collectiveFiled = true ∧ r.awardingPartyFiled = true := by
  cases r with
  | mk c f a => cases c <;> simp [statute46, measures12]

private def onlyIdle (ys : List Nat) : Conduct := ⟨false, ys, false, false, false⟩

example : contractorException (onlyIdle []) = false := by decide
example : contractorException (onlyIdle [1, 0, 1, 1]) = false := by decide
example : statutoryRequest (onlyIdle [0, 2]) (some true) = some true := by decide
example : statutoryRequest (onlyIdle [2]) none = none := by decide
example : measuresRequest (onlyIdle [2]) (some false) = some false := by decide
example : contractorException ⟨false, [], false, true, false⟩ = true := by decide
example : statutoryRequest ⟨true, [], false, false, false⟩ (some true) = some true := by decide
example : measuresRequest ⟨false, [], false, false, true⟩ (some true) = some true := by decide
example : statutoryRequest ⟨false, [], false, false, true⟩ (some true) = some false := by decide
example : statute46 ⟨.prior, false, true⟩ = false := by decide
example : measures12 ⟨.atTransfer, true, true⟩ = false := by decide
example : statute46 ⟨.missingAtTransfer, true, true⟩ = false := by decide
example : measures12 ⟨.prior, true, false⟩ = false := by decide

end CnLaw.Semantics.RuralLand.TransferRemedies
