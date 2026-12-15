import CnLaw.Generated.CivilCommercial.NormVerify

/-! Advisory lookup diagnostics for M3.3. A candidate is not a proof of
semantic equivalence, conflict, or legal validity. -/
namespace NormSemanticsPilot

open CnLaw CnLaw.LawSource

/-- Preserve every lookup failure and distinguish empty from nonempty results. -/
def pairingReason (result : Lookup) : String :=
  match result with
  | .unregisteredLaw => "unregisteredLaw"
  | .unavailableEdition => "unavailableEdition"
  | .missingPosition => "missingPosition"
  | .ambiguousPosition => "ambiguousPosition"
  | .unreadPosition => "unreadPosition"
  | .found [] => "emptyRules"
  | .found (_ :: _) => "candidates"
  | .foundThroughParent _ [] => "emptyParentRules"
  | .foundThroughParent _ (_ :: _) => "parentItemCandidates"

/-- Candidates exist exactly when lookup returned a nonempty rule list. -/
theorem pairingReason_candidates_iff (result : Lookup) :
    pairingReason result = "candidates" ↔
      (match result with
       | .found (_ :: _) => True
       | _ => False) := by
  cases result with
  | unregisteredLaw => decide
  | unavailableEdition => decide
  | missingPosition => decide
  | ambiguousPosition => decide
  | unreadPosition => decide
  | found rules => cases rules <;> simp only [pairingReason] <;> decide
  | foundThroughParent _ rules => cases rules <;> simp only [pairingReason] <;> decide

/-- Empty rules are distinct from all lookup failures. -/
theorem pairingReason_emptyRules_iff (result : Lookup) :
    pairingReason result = "emptyRules" ↔
      (match result with
       | .found [] => True
       | _ => False) := by
  cases result with
  | unregisteredLaw => decide
  | unavailableEdition => decide
  | missingPosition => decide
  | ambiguousPosition => decide
  | unreadPosition => decide
  | found rules => cases rules <;> simp only [pairingReason] <;> decide
  | foundThroughParent _ rules => cases rules <;> simp only [pairingReason] <;> decide

/-- Equal diagnostic labels do not even imply equal candidate lists. -/
theorem pairingReason_same_label_different_rules (r : Norm) :
    pairingReason (.found [r]) = pairingReason (.found [r, r]) ∧
      ([r] : List Norm) ≠ [r, r] := by
  constructor
  · rfl
  · intro h
    have hlen : (1 : Nat) = 2 := congrArg List.length h
    cases hlen

-- Actual pilot lookups, using the existing dataset and provision identifiers.
-- The resource settings are scoped to individual dataset checks.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
example : pairingReason (lookup art192p1 civilCode) = "candidates" := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
example : pairingReason (lookup art192p2 civilCode) = "candidates" := by decide

example : pairingReason
    (lookup { art192p1 with edition := "missing-edition" } civilCode) =
      "unavailableEdition" := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
example : pairingReason
    (lookup { art192p1 with paragraph := "222" } civilCode) =
      "missingPosition" := by decide

-- Synthetic fixtures exercise the remaining lookup branches without changing
-- any legal dataset or attributing a rule to an official provision.
private def pairingFixtureItem : Item :=
  let s : Sec := { id := "pairing-fixture-1", lawId := "pairing-fixture",
                   articleNo := 1, status := .inForce,
                   subs := [("1", .inForce)] }
  ⟨⟨s, "1", some 0⟩, [], true⟩

private def pairingFixtureProvision : Provision :=
  ⟨.registered "pairing-fixture", "test-edition", ⟨1, 0⟩, "1"⟩

private def pairingFixtureSnapshot (items : List Item) : Snapshot :=
  { law := "pairing-fixture", edition := "test-edition", items := items }

example : pairingReason (lookup pairingFixtureProvision
    (pairingFixtureSnapshot [pairingFixtureItem])) = "emptyRules" := by decide

example : pairingReason (lookup
    { pairingFixtureProvision with law := .pending "pairing-fixture" "Synthetic law" }
    (pairingFixtureSnapshot [pairingFixtureItem])) = "unregisteredLaw" := by decide

example : pairingReason (lookup pairingFixtureProvision
    (pairingFixtureSnapshot [{ pairingFixtureItem with read := false }])) =
      "unreadPosition" := by decide

example : pairingReason (lookup pairingFixtureProvision
    (pairingFixtureSnapshot [pairingFixtureItem,
      { pairingFixtureItem with read := false }])) =
      "ambiguousPosition" := by decide

end NormSemanticsPilot
