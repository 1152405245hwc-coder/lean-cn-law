import Lean
import CnLaw.Kernel.LegalModel

/-!
Optional IO extraction for review_bindings.py. Not imported by the library root.
Reads compiled LegalModel values only; no source registration, completeness
decision, or independent Norm verification is performed here. Repr names for
methods and support roles are preserved without interpreting their meaning.
-/

namespace CnLawNormVerify.ReviewReadings

private def strings (items : List String) : Lean.Json :=
  Lean.Json.arr (items.toArray.map Lean.Json.str)

/-- One named, single-line JSON record. Python pairs supports with discovery
sources in their original order, before either list is sorted. -/
def emit {α : Type} (declaration : String) (binding : CnLaw.LegalModel α) : IO Unit := do
  let reading := CnLaw.LegalModel.reading binding
  let supports := reading.supporting.map fun support =>
    Lean.Json.mkObj [
      ("role", Lean.Json.str (reprStr support.role)),
      ("scopeNote", Lean.Json.str support.scopeNote)
    ]
  let detail := Lean.Json.mkObj [
    ("methods", strings (reading.methods.map fun method => reprStr method)),
    ("conclusion", Lean.Json.str reading.conclusion),
    ("scopeNote", Lean.Json.str reading.scopeNote),
    ("assumptions", strings reading.assumptions),
    ("externalFacts", strings reading.externalFacts),
    ("supports", Lean.Json.arr supports.toArray)
  ]
  let record := Lean.Json.mkObj [
    ("declaration", Lean.Json.str declaration),
    ("readingDetail", detail)
  ]
  IO.println ("review-readings-v1:" ++ record.compress)

end CnLawNormVerify.ReviewReadings
