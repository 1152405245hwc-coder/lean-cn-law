import CnLaw.Kernel.Norm
import CnLaw.Kernel.LawSource

/-! Law-independent advisory comparison of versioned extracted Norms with a reviewed
projection of a public Semantics model. A decoder must return none outside its scope. -/
namespace NormSemanticsPilot
open CnLaw CnLaw.LawSource

structure Snapshot where
  law : String
  edition : String
  items : List Item

/-- 对照快照的来源校验：骨架的法律标识、施行日及抽取记录的定位须匹配。
通过日由审核登记另行提供，不从施行日反推。空快照不得通过。 -/
def snapshotMatchesSource (s : Snapshot) (statute : Statute) (effective : String) : Bool :=
  s.law == statute.id && statute.effectiveDate == effective && !s.items.isEmpty &&
    s.items.all (fun i => i.loc.valid && i.loc.sec.lawId == statute.id)

inductive Lookup where
  | unregisteredLaw
  | unavailableEdition
  | missingPosition
  | ambiguousPosition
  | unreadPosition
  | found (rules : List Norm)
  deriving DecidableEq, Repr

def lookup (p : Provision) (s : Snapshot) : Lookup :=
  match p.law with
  | .pending .. => .unregisteredLaw
  | .registered law =>
    if law != s.law || p.edition != s.edition then .unavailableEdition
    else
      match s.items.filter (fun i =>
        i.loc.valid && i.loc.sec.lawId == law &&
        i.loc.sec.articleId == p.article && i.loc.path == p.paragraph) with
      | [] => .missingPosition
      | [i] => if i.read then .found i.rules else .unreadPosition
      | _ => .ambiguousPosition

def Lookup.decode (result : Lookup) (review : List Norm → Option α) : Option α :=
  match result with
  | .found rules => review rules
  | _ => none

/-- Some true/false records agreement/disagreement on the reviewed projection only.
Unavailable source positions and unsupported extractions yield no comparison. -/
def Lookup.agreesWith [DecidableEq α] (result : Lookup) (review : List Norm → Option α)
    (modeled : α) : Option Bool :=
  (result.decode review).map (fun extracted => decide (extracted = modeled))

theorem unavailableEdition_agreesWith [DecidableEq α] (review : List Norm → Option α)
    (modeled : α) : Lookup.unavailableEdition.agreesWith review modeled = none := rfl

end NormSemanticsPilot

-- Public imports for law adapters. The historical pilot names remain usable.
namespace CnLawNormVerify
export NormSemanticsPilot (Snapshot Lookup lookup snapshotMatchesSource)
/-- 名称和独立版别字段联合识别，不把名称本身当作版本。
未知名称、缺版别或不唯一证据均待定。 -/
def compareEditionName (expected : CnLaw.Edition.Reference)
    (names : List CnLaw.Edition.NamedReference) (title : String) (key : Option String) : Option Bool :=
  (CnLaw.Edition.resolveNamed names title key).map (fun actual => actual == expected)

/-- 用真实全国快照的法律身份、独立版别键及骨架法名对照作者的版别名称映射。
这不是抽取规则内容或个案适用的一致性结论。 -/
def editionNameRegressions (family : CnLaw.Edition.Family α) (snapshot : Snapshot)
    (statute : CnLaw.Statute) : List Bool :=
  let expected : CnLaw.Edition.Reference := ⟨snapshot.law, snapshot.edition⟩
  let names := family.namedReferences
  let compare := compareEditionName expected names statute.titleZh
  let alternate := names.find? (fun n =>
    n.reference.key != snapshot.edition && n.title == statute.titleZh)
  [statute.id == snapshot.law, compare (some snapshot.edition) == some true, compare none == none,
    compareEditionName expected names (statute.titleZh ++ "（未核对称谓）") (some snapshot.edition) == none] ++
    (alternate.map (fun n => [compare (some n.reference.key) == some false])).getD []

end CnLawNormVerify
