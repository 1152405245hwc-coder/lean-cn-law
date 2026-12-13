import CnLaw.Kernel.LegalModel.Attributes
import Lean

open Lean CnLaw CnLaw.LawSource CnLaw.LegalModel

private def validAnchor (p : Provision) (quote : String) : Bool :=
  (match p.law with
    | .registered id => !id.trimAscii.isEmpty
    | .pending key title => !key.trimAscii.isEmpty && !title.trimAscii.isEmpty) &&
  !p.edition.trimAscii.isEmpty && !p.paragraph.trimAscii.isEmpty && !quote.trimAscii.isEmpty

private def ordinary (m : String) : Bool := m.startsWith "CnLaw.Semantics."

private def moduleOf (env : Environment) (n : Name) : String :=
  (env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i]!.toString) |>.getD ""

private def dependencies (env : Environment) (roots : Array Name) : Std.HashSet Name := Id.run do
  let mut todo := roots
  let mut seen : Std.HashSet Name := {}
  let mut i := 0
  while i < todo.size do
    let n := todo[i]!
    i := i + 1
    if seen.contains n || !ordinary (moduleOf env n) then continue
    seen := seen.insert n
    if let some c := env.find? n then
      todo := todo ++ c.type.getUsedConstants ++ (c.value?.map (·.getUsedConstants) |>.getD #[])
      match c with
      | .inductInfo d => todo := todo ++ d.ctors.toArray
      | .ctorInfo d => todo := todo.push d.induct
      | _ => pure ()
  return seen

unsafe def auditSemantics (modules : List String) (sourceRoot : String := ".") (advisory : Bool := false) : MetaM Unit := do
  let env ← getEnv
  let mut errors : Array String := #[]
  let mut roots : Array Name := #[]
  let mut incomplete : Std.HashMap String (Array String) := {}
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!.toString
    if !ordinary m then continue
    for decl in modelTag.ext.getModuleEntries env i do
      let c ← getConstInfo decl
      unless c.type.isAppOf ``LegalModel do continue
      let p ← Meta.evalExpr Provision (mkConst ``Provision) (← Meta.mkAppM ``LegalModel.provision #[mkConst decl])
      let q ← Meta.evalExpr String (mkConst ``String) (← Meta.mkAppM ``LegalModel.quotation #[mkConst decl])
      let support ← Meta.evalExpr (List SourceText) (mkApp (mkConst ``List [0]) (mkConst ``SourceText))
        (← Meta.mkAppM ``LegalModel.supporting #[mkConst decl])
      let complete ← Meta.evalExpr (Option Bool) (mkApp (mkConst ``Option [0]) (mkConst ``Bool))
        (← Meta.mkAppM ``LegalModel.readingCompleteness #[mkConst decl])
      if complete == some true && validAnchor p q && support.all (fun s => validAnchor s.provision s.quotation) then
        roots := roots.push decl
      else if modules.contains m then
        incomplete := incomplete.insert m ((incomplete.getD m #[]).push s!"{decl}: incomplete interpretation/source")
  let covered := dependencies env roots
  let mut byModule : Std.HashMap String (Array (Name × ConstantInfo)) := {}
  for (n, c) in env.constants.toList do
    let m := moduleOf env n
    if modules.contains m then
      byModule := byModule.insert m ((byModule.getD m #[]).push (n, c))
  for m in modules do
    let before := errors.size
    errors := errors ++ incomplete.getD m #[]
    -- Follow the actual per-module import DAG, not the union across unrelated
    -- modules in a full inventory.
    let mut imports := env.header.moduleNames.filter (fun n => n.toString == m)
    let mut visited : Std.HashSet Name := {}
    let mut j := 0
    while j < imports.size do
      let dep := imports[j]!
      j := j + 1
      if visited.contains dep then continue
      visited := visited.insert dep
      let s := dep.toString
      if s == "CnLawNational" || s.startsWith "CnLawNational." ||
         s == "CnLawNormVerify" || s.startsWith "CnLawNormVerify." ||
         (s.startsWith "CnLaw.Generated." && s.endsWith ".NormVerify") then
        errors := errors.push s!"{m}: forbidden dependency: {s}"
      if let some idx := env.getModuleIdx? dep then
        imports := imports ++ (env.header.moduleData[idx]!.imports.map (·.module))

    let src ← IO.FS.readFile (sourceRoot ++ "/" ++ m.replace "." "/" ++ ".lean")
    let fmap := src.toFileMap
    for (n, c) in byModule.getD m #[] do
      unless (match c with | .defnInfo _ | .inductInfo _ | .opaqueInfo _ => true | _ => false) do continue
      if env.isProjectionFn n then continue
      let some r ← findDeclarationRangesCore? n | continue
      let selected := String.Pos.Raw.extract src (fmap.ofPosition r.selectionRange.pos) (fmap.ofPosition r.selectionRange.endPos)
      -- The compiler supplies the original identifier range; generated deriving
      -- declarations have a different name from that range.
      let authored := n.toString == selected || n.toString.endsWith ("." ++ selected)
      unless authored do continue
      let model := modelTag.hasTag env n
      let source := sourceTag.hasTag env n
      let auxiliary := (auxiliaryTag.getParam? env n).isSome
      let result ← Meta.forallTelescope c.type fun _ t => pure t
      let reading := result.isAppOf ``Interpretation.Reading
      if (model && (source || auxiliary)) || (source && auxiliary) ||
          (auxiliary && (reading || result.isAppOf ``LegalModel || result.isConstOf ``SourceText)) then
        errors := errors.push s!"{n}: incompatible classification"
      else if model then
        unless covered.contains n do
          errors := errors.push s!"{n}: no complete LegalModel association"
      else if source then
        let s ← Meta.evalExpr SourceText (mkConst ``SourceText) (mkConst n)
        unless validAnchor s.provision s.quotation do
          errors := errors.push s!"{n}: incomplete source anchor"
      else if auxiliary then
        IO.println s!"REVIEW auxiliary {n}: {(auxiliaryTag.getParam? env n).getD ""}"
      else if reading && covered.contains n then pure ()
      else
        errors := errors.push s!"{n}: unclassified authored declaration"
    IO.println s!"ARCHITECTURE {if errors.size == before then "PASS" else "REVIEW"} {m}: {errors.size - before} issue(s)"
  for e in errors do IO.println s!"ERROR {e}"
  unless errors.isEmpty || advisory do throwError "{errors.size} structural conformance errors"
  IO.println s!"Semantics architecture: {modules.length} module(s), {errors.size} structural issue(s) (not a legal verdict)"
