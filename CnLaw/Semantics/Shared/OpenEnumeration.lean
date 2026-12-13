import CnLaw.Kernel.Organization

/-! Case-specific evidence for the residual of an enumeration. -/
namespace CnLaw.Semantics.ComparisonConditions

open CnLaw.Organization (FactStatus)

/-- A residual declaration carries a case-specific assessment, not a free-standing result.
If there is no competent assessment, provide .undetermined rather than .negated. -/
inductive Residual (Facts : Type) where
  | closed
  | explicit (assessResidual : Facts → FactStatus)
  | unresolved

/-- Preserve the kernel's epistemic semantics, including unknown listed membership. -/
def Residual.assess (r : Residual Facts) (listed : FactStatus) (facts : Facts) :
    FactStatus :=
  let other :=
    match r with
    | .closed => FactStatus.negated
    | .explicit assessResidual => assessResidual facts
    | .unresolved => .undetermined
  listed.or other

end CnLaw.Semantics.ComparisonConditions
