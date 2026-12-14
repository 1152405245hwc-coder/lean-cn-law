import CnLaw.Kernel.LegalModel.Attributes
import Lean

/-! 仅供生成器使用：从已编译的模型环境取得标记声明，不分析 Lean 源文件。 -/
open Lean CnLaw CnLaw.LawSource CnLaw.LegalModel

private def identityFields : LawIdentity → List (String × Json)
  | .registered id => [("registration", toJson "registered"), ("law", toJson id), ("title", toJson "")]
  | .pending key title => [("registration", toJson "pending"), ("law", toJson key), ("title", toJson title)]

/-- Keep old numeric JSON for ordinary/inserted identifiers. Dotted identifiers
use the full printed string, so a legacy numeric reader cannot treat them
as ordinary or inserted articles. -/
def articleJson (id : ArticleId) : Json :=
  match id.numberedParts? with
  | some (base, _) => toJson base
  | none => toJson id.key

def articleSuffixJson (id : ArticleId) : Json :=
  toJson (id.numberedParts?.map Prod.snd |>.getD 0)


/-- 消去实际可计算的字段投影，但不展开法律计算本身。版本参数从
(Reading × parameters).2 取得时，不应将被丢弃的 Reading 计为判断依赖。 -/
private partial def judgmentReferences (value : Expr) : MetaM (Array Name) := do
  let projected := match value with
    | .proj .. => true
    | _ => value.getAppFn.constName?.any fun name =>
      name == ``Prod.snd || name == ``LegalModel.Versioned.EditionCase.parameters
  if projected && !value.hasLooseBVars then
    let reduced ← Meta.whnf value
    if reduced != value then return ← judgmentReferences reduced
  match value with
  | .app f a => return (← judgmentReferences f) ++ (← judgmentReferences a)
  | .lam _ t b _ | .forallE _ t b _ =>
    return (← judgmentReferences t) ++ (← judgmentReferences b)
  | .letE _ t v b _ =>
    return (← judgmentReferences t) ++ (← judgmentReferences v) ++ (← judgmentReferences b)
  | .mdata _ e | .proj _ _ e => judgmentReferences e
  | _ => return value.getUsedConstants

/-- 取实际 LegalModel 构造的 expected 字段；不抽取 Reading 的依赖。 -/
private def expectedReferences (value : Expr) : MetaM (Array Name) := do
  if value.isAppOf ``LegalModel.Versioned.caseAt then
    let args := value.getAppArgs
    -- The trailing membership proof may retain the elaborated source data.
    -- Only the actual versioned rule argument is a judgment dependency.
    return args[args.size - 3]!.getUsedConstants
  if value.constName?.isSome then return value.getUsedConstants
  let body ← Meta.whnf value
  if body.isAppOf ``LegalModel.mk then
    return ← judgmentReferences body.getAppArgs.back!
  return #[]

/-- 解释引用另一模型的原文不等于复用其法律判断。
直接绑定和每一版本的实际规则均只从 expected 取得判断依赖；
版本化投影及直接模型别名仍保留实际规则来源。 -/
def modelMeaningReferences (info : ConstantInfo) : MetaM (Array Name) := do
  let typeRefs := info.type.getUsedConstants
  let some value := info.value? | return typeRefs
  let ty ← Meta.whnf info.type
  if ty.isAppOf ``LegalModel.Versioned then
    let expr := mkConst info.name
    let count ← Meta.whnf (← Meta.mkAppM ``LegalModel.Versioned.ruleCount #[expr])
    let .lit (.natVal n) := count | return typeRefs
    let mut rules ← Meta.mkAppM ``LegalModel.Versioned.rules #[expr]
    let mut refs := typeRefs
    for _ in [:n] do
      let row ← Meta.whnf rules
      unless row.isAppOf ``List.cons do return refs
      let args := row.getAppArgs
      refs := refs ++ (← expectedReferences args[1]!)
      rules := args[2]!
    return refs
  if ty.isAppOf ``LegalModel then
    return (← expectedReferences value) ++ typeRefs
  return value.getUsedConstants ++ typeRefs

unsafe def discoverNormVerify : MetaM Unit := do
  let env ← getEnv
  for i in [:env.header.moduleNames.size] do
    for decl in editionFamilyTag.ext.getModuleEntries env i do
      let names ← Meta.evalExpr (List CnLaw.Edition.NamedReference)
        (mkApp (mkConst ``List [0]) (mkConst ``CnLaw.Edition.NamedReference))
        (← Meta.mkAppM ``CnLaw.Edition.Family.namedReferences #[mkConst decl])
      let rows := names.map (fun n => Json.mkObj [("law", toJson n.reference.instrument),
        ("edition", toJson n.reference.key), ("title", toJson n.title)])
      IO.println (Json.mkObj [("module", toJson env.header.moduleNames[i]!.toString),
        ("declaration", toJson decl.toString), ("kind", toJson "edition_family"),
        ("names", toJson rows)]).compress
    let mut directModels : Array Name := #[]
    let mut mappings : Array (Name × Name) := #[]
    let mut projections : Array (Name × Name) := #[]
    let mut organizationActors : Array (Name × Name) := #[]
    let mut mappedText : Array (Name × Json) := #[]
    for decl in modelTag.ext.getModuleEntries env i do
      let info ← getConstInfo decl
      let ty ← Meta.whnf info.type
      if ty.isAppOf ``LegalModel then
        directModels := directModels.push decl
        continue
      if ty.isAppOf ``LegalModel.Versioned then
        let lineage ← Meta.evalExpr (List ReviewedProvisionChange)
          (mkApp (mkConst ``List [0]) (mkConst ``ReviewedProvisionChange))
          (← Meta.mkAppM ``LegalModel.Versioned.lineage #[mkConst decl])
        let endpoint := fun (p : PositionedSource) =>
          Json.mkObj (identityFields p.source.provision.law ++ [
            ("edition", toJson p.source.provision.edition),
            ("corpus", toJson p.position.corpusId), ("sha256", toJson p.position.sha256),
            ("article", articleJson p.position.article), ("suffix", articleSuffixJson p.position.article),
            ("path", toJson p.position.path), ("quotation", toJson p.source.quotation)])
        let changes := lineage.map fun change => Json.mkObj [
          ("event", toJson change.event.id), ("before", toJson (change.before.map endpoint)),
          ("after", toJson (change.after.map endpoint))]
        IO.println (Json.mkObj [("module", toJson env.header.moduleNames[i]!.toString),
          ("declaration", toJson decl.toString), ("kind", toJson "versioned_lineage"),
          ("changes", toJson changes)]).compress
      if ty.isAppOf ``LegalModel.EnumerationMapping then
        if let some target := ty.getAppArgs.back?.bind Expr.constName? then
          mappings := mappings.push (target, decl)
          let terms ← Meta.evalExpr (List String) (mkApp (mkConst ``List [0]) (mkConst ``String))
            (← Meta.mkAppM ``LegalModel.EnumerationMapping.terms #[mkConst decl])
          mappedText := mappedText.push (target, Json.mkObj [("mapping",toJson decl.toString),
            ("kind",toJson "enumeration"),("terms",toJson terms)])
        continue

      if ty.isAppOf ``CnLaw.Organization.IdentityNames ||
          ty.isAppOf ``CnLaw.Organization.OrganizationReferences ||
          ty.isAppOf ``CnLaw.Organization.IdentityDistinction then
        let kind := if ty.isAppOf ``CnLaw.Organization.IdentityNames then "organization_mapping"
          else if ty.isAppOf ``CnLaw.Organization.OrganizationReferences then "organization_reference"
          else "organization_distinction"
        let target := ty.getAppArgs.back?.bind Expr.constName?
        if ty.isAppOf ``CnLaw.Organization.IdentityNames then
          if let some name := target then
            let terms ← Meta.evalExpr (List String) (mkApp (mkConst ``List [0]) (mkConst ``String))
              (← Meta.mkAppM ``CnLaw.Organization.IdentityNames.textTerms #[mkConst decl])
            mappedText := mappedText.push (name, Json.mkObj [("mapping",toJson decl.toString),
              ("kind",toJson "organization"),("terms",toJson terms)])
        IO.println (Json.mkObj [("module",toJson env.header.moduleNames[i]!.toString),
          ("declaration",toJson decl.toString),("kind",toJson kind),
          ("target",toJson (target.map Name.toString))]).compress
        continue

      let kind := match info with | .inductInfo _ => "model_type" | _ => "model"
      let row := Json.mkObj [("module", toJson env.header.moduleNames[i]!.toString),
        ("declaration", toJson decl.toString), ("kind", toJson kind)]
      IO.println row.compress
    for decl in organizationTag.ext.getModuleEntries env i do
      let ty ← Meta.whnf (← getConstInfo decl).type
      if ty.isAppOf ``CnLaw.Organization.IdentityNames then
        if let some target := ty.getAppArgs.back?.bind Expr.constName? then
          let actor ← Meta.evalExpr Bool (mkConst ``Bool)
            (← Meta.mkAppM ``CnLaw.Organization.IdentityNames.sourceSubject #[mkConst decl])
          if actor then organizationActors := organizationActors.push (target, decl)
    for decl in projectionTag.ext.getModuleEntries env i do
      let ty ← Meta.whnf (← getConstInfo decl).type
      if ty.isConstOf ``LegalModel.HistoricalQuotationProjection then
        let sources ← Meta.evalExpr (List SourceText)
          (mkApp (mkConst ``List [0]) (mkConst ``SourceText))
          (← Meta.mkAppM ``LegalModel.HistoricalQuotationProjection.sources #[mkConst decl])
        let anchors := sources.map fun source =>
          let p := source.provision
          Json.mkObj (identityFields p.law ++ [("edition",toJson p.edition),
            ("article",articleJson p.article),("suffix",articleSuffixJson p.article),
            ("paragraph",toJson p.paragraph),("quotation",toJson source.quotation)])
        IO.println (Json.mkObj [("module",toJson env.header.moduleNames[i]!.toString),
          ("declaration",toJson decl.toString),("kind",toJson "historical_projection"),
          ("sources",toJson anchors)]).compress
        continue
      if ty.isAppOf ``LegalModel.EnumerationProjection then
        if let some target := ty.getAppArgs.back?.bind Expr.constName? then
          projections := projections.push (target, decl)
    for decl in sourceTag.ext.getModuleEntries env i do
      let source ← Meta.evalExpr SourceText (mkConst ``SourceText) (mkConst decl)
      let p := source.provision
      let row := Json.mkObj (identityFields p.law ++ [("module", toJson env.header.moduleNames[i]!.toString),
        ("declaration", toJson decl.toString), ("kind", toJson "source"),
        ("edition", toJson p.edition), ("article", articleJson p.article),
        ("suffix", articleSuffixJson p.article), ("paragraph", toJson p.paragraph), ("quotation", toJson source.quotation)])
      IO.println row.compress
    for decl in directModels do
      let info ← getConstInfo decl
      let direct := true
      -- A direct list-valued model has the same comparison shape as a former scope binding.
      -- Classify by inferred type, not its declaration name or legal domain.
      let ty ← Meta.whnf info.type
      let meaning ← Meta.whnf ty.getAppArgs[0]!
      let listModel := meaning.isAppOf ``List
      -- Normalize type aliases even under List and qualify names so duplicate
      -- detection cannot be bypassed by a new spelling of the same type.
      let normalized ← Meta.reduceAll meaning
      let meaningType := (← withOptions (fun o => o.setBool `pp.fullNames true) (Meta.ppExpr normalized)).pretty
      let provisionProjection := ``LegalModel.provision
      let quotationProjection := ``LegalModel.quotation
      let p ← Meta.evalExpr Provision (mkConst ``Provision) (← Meta.mkAppM provisionProjection #[mkConst decl])
      let q ← Meta.evalExpr String (mkConst ``String) (← Meta.mkAppM quotationProjection #[mkConst decl])
      let supportingProjection := ``LegalModel.supporting
      let supporting ← Meta.evalExpr (List SourceText) (mkApp (mkConst ``List [0]) (mkConst ``SourceText))
          (← Meta.mkAppM supportingProjection #[mkConst decl])
      let completenessProjection := ``LegalModel.readingCompleteness
      let completeness ← Meta.evalExpr (Option Bool) (mkApp (mkConst ``Option [0]) (mkConst ``Bool))
          (← Meta.mkAppM completenessProjection #[mkConst decl])
      let readingState := match completeness with
        | none => "missing"
        | some false => "incomplete"
        | some true => "declared"
      let supportingJson := supporting.map fun source =>
        let p := source.provision
        Json.mkObj (identityFields p.law ++ [("module", toJson env.header.moduleNames[i]!.toString),
          ("edition", toJson p.edition), ("article", articleJson p.article), ("suffix", articleSuffixJson p.article),
          ("paragraph", toJson p.paragraph), ("quotation", toJson source.quotation)])
      -- Only the actual normative model body/type supplies legal coverage.
      -- An auxiliary review descriptor may contain arbitrary test inputs.
      let used ← modelMeaningReferences info
      let mut modelRefs : Array Name := #[]
      let mut typeRefs : Array Name := #[]
      for ref in used do
        match env.find? ref with
        | some (.inductInfo _) =>
          if modelTag.hasTag env ref && !typeRefs.contains ref then
            typeRefs := typeRefs.push ref
        | some (.ctorInfo c) =>
          if modelTag.hasTag env c.induct && !typeRefs.contains c.induct then
            typeRefs := typeRefs.push c.induct
        | some (.defnInfo d) =>
          if modelTag.hasTag env ref && !modelRefs.contains ref then
            modelRefs := modelRefs.push ref
            for t in d.type.getUsedConstants do
              if modelTag.hasTag env t &&
                  (match env.find? t with | some (.inductInfo _) => true | _ => false) &&
                  !typeRefs.contains t then
                typeRefs := typeRefs.push t
        | _ => pure ()
      -- Marked record/inductive fields are part of the representation too.
      -- Follow only marked types, never treat a shared type as a duplicate judgment.
      let mut typeIndex := 0
      while typeIndex < typeRefs.size do
        let name := typeRefs[typeIndex]!
        if let some (.inductInfo induct) := env.find? name then
          for ctor in induct.ctors do
            if let some (.ctorInfo c) := env.find? ctor then
              for t in c.type.getUsedConstants do
                if modelTag.hasTag env t &&
                    (match env.find? t with | some (.inductInfo _) => true | _ => false) &&
                    !typeRefs.contains t then
                  typeRefs := typeRefs.push t
        typeIndex := typeIndex + 1
      -- A direct model may define its judgment inline, without a separately named function.
      if direct && modelRefs.isEmpty then
        modelRefs := #[decl]
        IO.println (Json.mkObj [("module", toJson env.header.moduleNames[i]!.toString),
          ("declaration", toJson decl.toString), ("kind", toJson "model")]).compress
      let mut coveredRefs := modelRefs
      let mut ci := 0
      while ci < coveredRefs.size do
        let ref := coveredRefs[ci]!
        ci := ci + 1
        if let some d := env.find? ref then
          for r in ← modelMeaningReferences d do
            if modelTag.hasTag env r && !coveredRefs.contains r then
              if let some j := env.getModuleIdxFor? r then
                if env.header.moduleNames[j]! == env.header.moduleNames[i]! then
                  coveredRefs := coveredRefs.push r
      let row := Json.mkObj (identityFields p.law ++ [("coveredModels", toJson (coveredRefs.map Name.toString)), ("directModel", toJson direct), ("mappedText", toJson ((mappedText.filter (fun m => m.1 == decl)).map Prod.snd)), ("validityEvent", toJson (validityEventTag.hasTag env decl)), ("meaningType", toJson meaningType), ("reading", toJson readingState), ("normDeferralRequest", toJson (normVerificationDeferralTag.getParam? env decl)), ("models", toJson (modelRefs.map Name.toString)), ("enumerationMappings", toJson ((mappings.filter (fun m => m.1 == decl)).map (fun m => m.2.toString))), ("enumerationProjections", toJson ((projections.filter (fun m => m.1 == decl)).map (fun m => m.2.toString))), ("organizationActorProjections", toJson ((organizationActors.filter (fun m => m.1 == decl)).map (fun m => m.2.toString))), ("modelTypes", toJson (typeRefs.map Name.toString)), ("supporting", toJson supportingJson), ("module", toJson env.header.moduleNames[i]!.toString),
        ("declaration", toJson decl.toString), ("kind", toJson (if listModel then "scope" else "value")),
        ("edition", toJson p.edition), ("article", articleJson p.article),
        ("suffix", articleSuffixJson p.article), ("paragraph", toJson p.paragraph), ("quotation", toJson q)])
      IO.println row.compress
