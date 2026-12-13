import CnLawNormVerify.Pilot
import CnLaw.Kernel.InterpretiveAuthority
import CnLaw.Semantics.Constitutional.Organization.Authority
import CnLaw.Semantics.Shared.OpenEnumeration

/-! Advisory witnesses for the Constitution as amended on 2018-03-11. The snapshot stores
enumerated powers in one paragraph; each reviewed item's full quotation identifies it. -/
namespace NormSemanticsPilot.ConstitutionAuthority

open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.ComparisonConditions (Residual)

private def itemPower (article : Nat) (index : Nat) : Option (String × String × String) :=
  let p : Provision := ⟨"cn_01_001", "2018-03-11", ⟨article, 0⟩, "1"⟩
  match lookup p constitution with
  | .found rules => do
    let r ← rules[index]?
    guard (r.kind == .power)
    pure (r.who, r.what, r.quote)
  | _ => none

private def constitutionPower := itemPower 67 0
private def statutePower := itemPower 67 3
private def additionalPower := itemPower 89 17

private theorem identifiedPowers :
    constitutionPower = some ("全国人民代表大会常务委员会", "解释宪法，监督宪法的实施", "（一）解释宪法，监督宪法的实施；") ∧
    statutePower = some ("全国人民代表大会常务委员会", "解释法律", "（四）解释法律；") ∧
    additionalPower = some ("国务院", "全国人民代表大会和全国人民代表大会常务委员会授予的其他职权", "（十八）全国人民代表大会和全国人民代表大会常务委员会授予的其他职权。") := by
  simp only [constitutionPower, statutePower, additionalPower, itemPower, lookup, constitution,
    CnLawNational.N.Constitution.S001.items, List.filter_append]
  exact ⟨rfl, rfl, rfl⟩

-- Only item 4 maps to the kernel's statutory-interpretation matter. Item 1 also includes
-- constitutional supervision; keep its source meaning intact.
private def statutoryMatter : Option (String × String × String) → Option InterpretiveAuthority.InterpretiveMatter
  | some ("全国人民代表大会常务委员会", "解释法律", _) => some .statuteMeaning
  | _ => none

example : statutoryMatter constitutionPower = none ∧ statutoryMatter statutePower = some .statuteMeaning := by
  rw [identifiedPowers.1, identifiedPowers.2.1]
  decide

example (a : InterpretiveAuthority.InterpretiveAuthorization) :
    (statutoryMatter statutePower).map (fun matter =>
      InterpretiveAuthority.competentOn { a with issuer := .npcStanding, matter := matter }) =
      some .established := by
  rw [identifiedPowers.2.1]
  rfl

-- Art. 89(18): the separately recorded 2021-04-29 NPCSC decision supplies the grant for this
-- particular matter, territory and term. The constitutional clause alone supplies none of them.
private def adjustmentEvidence (inZone : FactStatus) : FactStatus :=
  match evaluateProvisionWithAdjustments (fun _ => false) [] accountingLawEmpiricalWindows
      empiricalOrgs empiricalTerritories empiricalTerritoryRelations
      [(ftzAccounting2017Adj, ⟨20220501, "bookkeeping_agency_approval", inZone, []⟩)]
      "accounting_law_2017" ⟨36, 0⟩ [1] 20220501 with
  | .temporarilyAdjusted adj false =>
    if adj.adjustmentId == ftzAccounting2017Adj.adjustmentId && adj.grantor == npcscOrgId && adj.grantee == stateCouncilOrgId
    then .established else .undetermined
  | _ => .undetermined

private def otherPower (evidence : Option FactStatus) : FactStatus :=
  let residual : Residual (Option FactStatus) := .explicit (fun e => e.getD .undetermined)
  match additionalPower, resolveOrgAt empiricalOrgs ftzAccounting2017Adj.grantee 20220501 with
  | some (who, _, _), .active org =>
    if who == org.name then residual.assess .negated evidence else .undetermined
  | _, _ => .undetermined

example : otherPower (some (adjustmentEvidence .established)) = .established := by
  unfold otherPower
  rw [identifiedPowers.2.2]
  unfold adjustmentEvidence
  rw [ftz_2021_empirical_accounting_two_editions_and_isolation.2.2.2.2.2.1]
  rfl
example : otherPower (some (adjustmentEvidence .undetermined)) = .undetermined := by
  unfold otherPower
  rw [identifiedPowers.2.2]
  decide
example : otherPower none = .undetermined := by
  unfold otherPower
  rw [identifiedPowers.2.2]
  rfl

end NormSemanticsPilot.ConstitutionAuthority
