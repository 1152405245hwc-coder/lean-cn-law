import CnLaw.Kernel.Basic
import CnLaw.Kernel.TemporalValidity

namespace CnLaw

/-- Stable logical identity of a provision across editions.
Intentionally separate from verbatim text hashes and mutable printed numbering. -/
structure ProvisionId where
  key : String
  deriving DecidableEq, Repr, Inhabited

/-- Edition-local structural address: text edition, printed article number,
and arbitrary-depth 1-based structural path (without binding a text digest). -/
structure ProvisionAddr where
  corpusId : String
  article : ArticleId
  path : StructuralPath
  deriving DecidableEq, Repr, Inhabited

/-- Generic, versionable codec interface for mapping edition-local addresses
to and from external coding schemes (for example, independently formalized
versioned standards such as GB/T 47277-2026 or external URIs), without
hardcoding any specific standard in the kernel. -/
structure ExternalCodeScheme (Code : Type) where
  schemeId : String
  encode : ProvisionAddr → Option Code
  decode : Code → Option ProvisionAddr

def ExternalCodeScheme.RoundTrip {Code : Type} (s : ExternalCodeScheme Code)
    (a : ProvisionAddr) : Prop :=
  ∀ c, s.encode a = some c → s.decode c = some a

/-- A reference into a particular corpus snapshot. The digest is the SHA-256
recorded by the corpus manifest. The empty path denotes the article itself;
a component is the one-based ordinal of a child in its source structure. -/
structure TextPosition where
  corpusId : String
  sha256 : String
  article : ArticleId
  path : StructuralPath
  deriving DecidableEq, Repr

/-- A citation whose site and target are arbitrary-depth pinned positions
in verified corpus snapshots. -/
structure PinnedRef where
  site : TextPosition
  target : TextPosition
  words : String
  deriving DecidableEq, Repr

namespace TextPosition

/-- Project out the edition-local structural address without the verbatim hash. -/
def addr (p : TextPosition) : ProvisionAddr :=
  ⟨p.corpusId, p.article, p.path⟩

/-- Pin a valid article or numbered paragraph from the skeleton loaded with
this digest index. Historical (repealed) paragraphs have valid locations too. -/
def ofLoc? (digestFor : String → Option String) (l : Loc) : Option TextPosition := do
  let path ← l.structuralPath?
  let digest ← digestFor l.sec.lawId
  return ⟨l.sec.lawId, digest, l.sec.articleId, path⟩

/-- Validate an article-relative arbitrary-depth path against the edition's actual source structure. -/
def ofPath? (digestFor : String → Option String) (sec : Sec) (path : StructuralPath) :
    Option TextPosition :=
  if sec.hasPath path then
    match digestFor sec.lawId with
    | some digest => some ⟨sec.lawId, digest, sec.articleId, path⟩
    | none => none
  else
    none

/-- Check whether `p` structurally exists in one of the loaded statutes
(independent of whether its digest matches). -/
def existsInStatutes (statutes : List Statute) (p : TextPosition) : Bool :=
  statutes.any (fun st =>
    st.id == p.corpusId &&
      st.sections.any (fun sec => sec.articleId == p.article && sec.hasPath p.path))

/-- Check both verbatim text digest verification and structural existence in `statutes`. -/
def verifiedIn (digestFor : String → Option String) (statutes : List Statute)
    (p : TextPosition) : Bool :=
  (digestFor p.corpusId == some p.sha256) && p.existsInStatutes statutes

/-- Unified provision-level text validity query for arbitrary-depth positions with an
independently verified boundary-exception layer (`verify`, `exceptions`).
Verifies the snapshot digest and structural existence first, then resolves validity
via `TemporalValidity.resolveProvisionWith` without silently degrading to parent scopes. -/
def resolveValidityWith (digestFor : String → Option String) (statutes : List Statute)
    (verify : TemporalValidity.BoundaryException → Bool)
    (exceptions : List TemporalValidity.BoundaryException)
    (rows : List TemporalValidity.ProvisionWindow) (p : TextPosition)
    (d : TemporalValidity.Day) : TemporalValidity.ValidityAnswer :=
  if digestFor p.corpusId != some p.sha256 then
    .unknown .unverifiedDigest
  else if !p.existsInStatutes statutes then
    .unknown .nonexistentPosition
  else
    TemporalValidity.resolveProvisionWith verify exceptions rows p.corpusId p.article p.path d

/-- Unified provision-level text validity query with no boundary exceptions. -/
def resolveValidity (digestFor : String → Option String) (statutes : List Statute)
    (rows : List TemporalValidity.ProvisionWindow) (p : TextPosition)
    (d : TemporalValidity.Day) : TemporalValidity.ValidityAnswer :=
  p.resolveValidityWith digestFor statutes (fun _ => false) [] rows d

/-- Adapt a position to the legacy article/paragraph window lookup.
A different text, a deeper path, and an invalid paragraph cannot fall back
to a nearby row. A legacy target uses paragraph zero for the article root. -/
def datedTarget? (digestFor : String → Option String) (p : TextPosition) :
    Option TemporalValidity.Target := do
  guard (digestFor p.corpusId == some p.sha256)
  let paragraph ← match p.path with
    | [] => some 0
    | [n + 1] => some (n + 1)
    | _ => none
  let (base, suffix) ← p.article.numberedParts?
  return ⟨p.corpusId, base, suffix, paragraph⟩

theorem other_snapshot_not_resolved (digestFor : String → Option String) (p : TextPosition)
    (h : digestFor p.corpusId ≠ some p.sha256) : datedTarget? digestFor p = none := by
  simp [datedTarget?, h, guard]

theorem ofLoc_hasPath {digestFor : String → Option String} {l : Loc} {p : TextPosition}
    (h : ofLoc? digestFor l = some p) :
    l.sec.hasPath p.path = true ∧ digestFor p.corpusId = some p.sha256 := by
  unfold ofLoc? at h
  cases hpath : l.structuralPath? with
  | none => simp [hpath] at h
  | some path =>
    cases hdig : digestFor l.sec.lawId with
    | none => simp [hpath, hdig] at h
    | some digest =>
      simp [hpath, hdig] at h
      subst h
      exact ⟨Loc.structuralPath_hasPath hpath, hdig⟩

theorem ofPath_hasPath {digestFor : String → Option String} {sec : Sec}
    {path : StructuralPath} {p : TextPosition}
    (h : ofPath? digestFor sec path = some p) :
    sec.hasPath p.path = true ∧ digestFor p.corpusId = some p.sha256 := by
  unfold ofPath? at h
  cases hp : sec.hasPath path with
  | false => simp [hp] at h
  | true =>
    cases hdig : digestFor sec.lawId with
    | none => simp [hp, hdig] at h
    | some digest =>
      simp [hp, hdig] at h
      subst h
      exact ⟨hp, hdig⟩

theorem resolveValidity_unverified_digest (digestFor : String → Option String)
    (statutes : List Statute) (rows : List TemporalValidity.ProvisionWindow)
    (p : TextPosition) (d : TemporalValidity.Day)
    (h : digestFor p.corpusId ≠ some p.sha256) :
    p.resolveValidity digestFor statutes rows d = .unknown .unverifiedDigest := by
  unfold resolveValidity resolveValidityWith
  have hne : (digestFor p.corpusId != some p.sha256) = true := by
    simp [bne, h]
  simp [hne]

theorem resolveValidity_nonexistent_position (digestFor : String → Option String)
    (statutes : List Statute) (rows : List TemporalValidity.ProvisionWindow)
    (p : TextPosition) (d : TemporalValidity.Day)
    (hdig : digestFor p.corpusId = some p.sha256)
    (hmiss : p.existsInStatutes statutes = false) :
    p.resolveValidity digestFor statutes rows d = .unknown .nonexistentPosition := by
  unfold resolveValidity resolveValidityWith
  simp [hdig, hmiss]

theorem resolveValidityWith_determined_sound
    {digestFor : String → Option String} {statutes : List Statute}
    {verify : TemporalValidity.BoundaryException → Bool}
    {exceptions : List TemporalValidity.BoundaryException}
    {rows : List TemporalValidity.ProvisionWindow} {p : TextPosition}
    {d : TemporalValidity.Day} {st : TemporalValidity.ValidityStatus}
    {basis : TemporalValidity.ValidityBasis}
    (h : p.resolveValidityWith digestFor statutes verify exceptions rows d = .determined st basis) :
    digestFor p.corpusId = some p.sha256 ∧
    (∃ statute ∈ statutes, statute.id = p.corpusId ∧
      ∃ sec ∈ statute.sections, sec.articleId = p.article ∧ sec.hasPath p.path = true) ∧
    basis.window ∈ rows ∧
    basis.window.scope.covers p.corpusId p.article p.path = true ∧
    basis.window.statusAt d = st ∧
    basis.isDirect = basis.window.scope.isExact p.corpusId p.article p.path := by
  unfold resolveValidityWith at h
  cases hdig : (digestFor p.corpusId != some p.sha256) with
  | true => simp [hdig] at h
  | false =>
    cases hex : p.existsInStatutes statutes with
    | false => simp [hdig, hex] at h
    | true =>
      simp only [hdig, hex, Bool.false_eq_true, Bool.not_true, ↓reduceIte] at h
      have hdigEq : digestFor p.corpusId = some p.sha256 := by
        simpa [bne] using hdig
      have hexStruct :
          ∃ statute ∈ statutes, statute.id = p.corpusId ∧
            ∃ sec ∈ statute.sections, sec.articleId = p.article ∧ sec.hasPath p.path = true := by
        unfold existsInStatutes at hex
        simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hex
        rcases hex with ⟨statute, hstMem, hstId, sec, hsecMem, hsecArt, hsecPath⟩
        exact ⟨statute, hstMem, hstId, sec, hsecMem, hsecArt, hsecPath⟩
      have hprov := TemporalValidity.resolveProvisionWith_determined_sound h
      exact ⟨hdigEq, hexStruct, hprov.1, hprov.2.1, hprov.2.2.1, hprov.2.2.2⟩

theorem resolveValidity_determined_sound
    {digestFor : String → Option String} {statutes : List Statute}
    {rows : List TemporalValidity.ProvisionWindow} {p : TextPosition}
    {d : TemporalValidity.Day} {st : TemporalValidity.ValidityStatus}
    {basis : TemporalValidity.ValidityBasis}
    (h : p.resolveValidity digestFor statutes rows d = .determined st basis) :
    digestFor p.corpusId = some p.sha256 ∧
    (∃ statute ∈ statutes, statute.id = p.corpusId ∧
      ∃ sec ∈ statute.sections, sec.articleId = p.article ∧ sec.hasPath p.path = true) ∧
    basis.window ∈ rows ∧
    basis.window.scope.covers p.corpusId p.article p.path = true ∧
    basis.window.statusAt d = st ∧
    basis.isDirect = basis.window.scope.isExact p.corpusId p.article p.path :=
  resolveValidityWith_determined_sound h

theorem resolveValidityWith_inForce_ancestors_authorized
    {digestFor : String → Option String} {statutes : List Statute}
    {verify : TemporalValidity.BoundaryException → Bool}
    {exceptions : List TemporalValidity.BoundaryException}
    {rows : List TemporalValidity.ProvisionWindow} {p : TextPosition}
    {d : TemporalValidity.Day} {basis : TemporalValidity.ValidityBasis}
    (h : p.resolveValidityWith digestFor statutes verify exceptions rows d = .determined .inForce basis) :
    ∀ anc ∈ rows, anc.scope.covers p.corpusId p.article p.path = true →
      ∃ a ∈ rows, a.scope = anc.scope ∧ (a.statusAt d = .inForce ∨
        ∃ ex ∈ exceptions, ex.authorizes verify a p.corpusId p.article p.path d = true) := by
  unfold resolveValidityWith at h
  cases hdig : (digestFor p.corpusId != some p.sha256) with
  | true => simp [hdig] at h
  | false =>
    cases hex : p.existsInStatutes statutes with
    | false => simp [hdig, hex] at h
    | true =>
      simp only [hdig, hex, Bool.false_eq_true, Bool.not_true, ↓reduceIte] at h
      exact TemporalValidity.resolveProvisionWith_inForce_ancestors_authorized h

theorem resolveValidity_inForce_all_ancestors_inForce
    {digestFor : String → Option String} {statutes : List Statute}
    {rows : List TemporalValidity.ProvisionWindow} {p : TextPosition}
    {d : TemporalValidity.Day} {basis : TemporalValidity.ValidityBasis}
    (h : p.resolveValidity digestFor statutes rows d = .determined .inForce basis) :
    ∀ anc ∈ rows, anc.scope.covers p.corpusId p.article p.path = true →
      ∃ a ∈ rows, a.scope = anc.scope ∧ a.statusAt d = .inForce := by
  intro anc hrow hcov
  obtain ⟨a, ha, hscope, hst | ⟨ex, hmem, _⟩⟩ :=
    resolveValidityWith_inForce_ancestors_authorized h anc hrow hcov
  · exact ⟨a, ha, hscope, hst⟩
  · cases hmem

end TextPosition

namespace PinnedRef

def validIn (digestFor : String → Option String) (statutes : List Statute)
    (r : PinnedRef) : Bool :=
  r.site.verifiedIn digestFor statutes && r.target.verifiedIn digestFor statutes

theorem validIn_sound {digestFor : String → Option String} {statutes : List Statute}
    {r : PinnedRef} (h : r.validIn digestFor statutes = true) :
    r.site.existsInStatutes statutes = true ∧ r.target.existsInStatutes statutes = true := by
  unfold validIn TextPosition.verifiedIn at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.2, h.2.2⟩

end PinnedRef
end CnLaw
