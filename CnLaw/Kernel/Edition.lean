import CnLaw.Kernel.TextPosition

namespace CnLaw.Edition

abbrev Day := TemporalValidity.Day

abbrev EndReason := TemporalValidity.EndReason

/-- 限定规则已经核验的版本集合；不会创建新的法律版本身份。 -/
abbrev Selection {α : Type} (editions : List α) := { e : α // e ∈ editions }

/-- 统一构造已绑定版别输入；成员证明不可省略为运行时默认版本。 -/
def select {α : Type} {editions : List α} (edition : α)
    (h : edition ∈ editions := by decide) : Selection editions := ⟨edition, h⟩

/-- 稳定法律版本引用：版别标识与施行日是不同概念。同一版本可有多个正文快照。 -/
structure Reference where
  instrument : String
  key : String
  deriving DecidableEq, Repr

/-- 已核对的法律名称与稳定版别引用。名称不替代版别键，
不同版本可以具有同一正式法律名称。 -/
structure NamedReference where
  reference : Reference
  title : String
  deriving DecidableEq, Repr

/-- 仅在名称和独立给出的版别键唯一对应时返回已登记身份。
不因名称唯一或相近而推定最新版本，也不自动承认别名。 -/
def resolveNamed (rows : List NamedReference) (title : String) (key : Option String) :
    Option Reference := do
  let key ← key
  let [row] := rows.filter (fun r => r.title == title && r.reference.key == key) | none
  return row.reference

structure Version where
  instrument : String
  corpusId : String
  sha256 : String
  firstDay : Day
  ending : Option (Day × EndReason)
  deriving Repr, DecidableEq

/-- 固定文本证据的版别键独立于该文本的施行日。 -/
structure PinnedVersion where
  reference : Reference
  text : Version
  deriving DecidableEq, Repr

/-- 同一法律的专题共享一种版别身份。列出的登记键只证明版本身份关联，
不宣称该版正文或个案适用已核验；尚无键的历史身份可留在类型中。 -/
structure Family (α : Type) where
  instrument : String
  registered : List (α × NamedReference)
  nonempty : registered ≠ []
  sameInstrument : registered.all (fun item => item.2.reference.instrument == instrument) = true
  uniqueKeys : (registered.map (fun item => item.2.reference.key)).Nodup
  uniqueValues : (registered.map Prod.fst).Nodup
  /-- 固定正文与整法窗口独立于版别身份；未固定的版别不填写。 -/
  pinnedVersions : List (α × PinnedVersion) := []

/-- 已登记的版别键集合，用于核对专题的明确法源声明。 -/
def Family.keys (family : Family α) : List String :=
  family.registered.map (fun item => item.2.reference.key)

/-- 只查询已登记的关联；不把没有登记键的旧版当作最新版。 -/
def Family.namedReference? [DecidableEq α] (f : Family α) (value : α) : Option NamedReference :=
  (f.registered.find? (fun item => item.1 == value)).map Prod.snd

def Family.reference? [DecidableEq α] (f : Family α) (value : α) : Option Reference :=
  (f.namedReference? value).map (·.reference)

/-- 同一登记对象给出版本名称；未登记别名或版别不猜测。 -/
def Family.namedReferences (family : Family α) : List NamedReference :=
  family.registered.map Prod.snd

/-- 组合已固定版本的摘要与条款地址；地址存在性仍须核验相应正文。 -/
def Version.position (v : Version) (article : ArticleId) (path : StructuralPath) : TextPosition :=
  ⟨v.corpusId, v.sha256, article, path⟩

/-- 整法版本窗口由既有版本数据派生，不在专题里另外重复日期。 -/
def Version.validityWindow (v : Version) : TemporalValidity.ProvisionWindow :=
  ⟨.corpus v.corpusId, v.firstDay, v.ending⟩

inductive State where
  | notYetInForce | inForce | ended (reason : EndReason)
  deriving Repr, DecidableEq

def Version.stateAt (v : Version) (day : Day) : State :=
  if day < v.firstDay then .notYetInForce
  else match v.ending with
  | some (stop, reason) => if day < stop then .inForce else .ended reason
  | none => .inForce

inductive Lookup where
  | unknownInstrument | outsideRecordedPeriods | unique (v : Version) | conflictingVersions | incompleteEvidence
  deriving Repr, DecidableEq

/-- Text in force on a date. Facts and any case-specific transitional rule are separate. -/
def lookup (versions : List Version) (instrument : String) (day : Day) : Lookup :=
  let known := versions.filter (·.instrument == instrument)
  match known.filter (fun v => v.stateAt day == .inForce) with
  | [v] => .unique v
  | [] => if known.isEmpty then .unknownInstrument else .outsideRecordedPeriods
  | _ => .conflictingVersions

/-- 检查正文证据确实属于已登记的同法版别，并拒绝重复绑定。 -/
def Family.pinnedEvidenceValid [DecidableEq α] (family : Family α) : Bool :=
  decide ((family.pinnedVersions.map Prod.fst).Nodup) &&
    family.pinnedVersions.all (fun (edition, evidence) =>
      family.reference? edition == some evidence.reference &&
        evidence.text.instrument == family.instrument)

/-- 已登记身份不等于已有固定正文；重复或错法证据也不静默选一个。 -/
def Family.pinnedText [DecidableEq α] (family : Family α) (edition : α) : Option Version := do
  let reference ← family.reference? edition
  let [row] := family.pinnedVersions.filter (fun item => item.1 == edition) | none
  if row.2.reference == reference && row.2.text.instrument == family.instrument then some row.2.text else none

/-- 只取专题明确列出的已固定正文，仍不决定个案适用。 -/
def Family.scopedVersions [DecidableEq α] (family : Family α) (editions : List α) : List Version :=
  editions.eraseDups.filterMap family.pinnedText

/-- 选定的任一版缺固定窗口时报告证据不足；不能把缺失解释为未生效。 -/
def Family.textAt [DecidableEq α] (family : Family α)
    (editions : List α) (day : Day) : Lookup :=
  if editions.any (fun e => (family.pinnedText e).isNone) then .incompleteEvidence
  else
    let windows := family.scopedVersions editions
    if windows.isEmpty then .outsideRecordedPeriods
    else lookup windows family.instrument day

/-- 唯一有效正文再映回专题的同一版别身份；冲突或未知不选版。 -/
def Family.identityAt [DecidableEq α] (family : Family α)
    (editions : List α) (day : Day) : Option α := do
  let .unique version := family.textAt editions day | none
  let [item] := editions.eraseDups.filter (fun e => family.pinnedText e == some version) | none
  return item

inductive EventKind where
  | enactment | amendment | codification | repeal | expiry
  deriving Repr, DecidableEq

/-- Separate lists support insertions, removals, splits and mergers without inventing counterparts. -/
structure Change where
  before : List TextPosition
  after : List TextPosition
  deriving Repr, DecidableEq

structure Event where
  id : String
  kind : EventKind
  decided : Day
  effective : Day
  source : String
  authority : Option TextPosition := none
  /-- Editions explicitly ended by this event. -/
  oldEditions : List String
  /-- Other instruments supplying source provisions without asserting their termination. -/
  sourceEditions : List String := []
  newEditions : List String
  changes : List Change
  deriving Repr, DecidableEq

def Event.successors (event : Event) (p : TextPosition) : List TextPosition :=
  (event.changes.filter (fun c => c.before.contains p)).flatMap Change.after

/-- Reverse lookup along the same explicit provision changes. -/
def Event.predecessors (event : Event) (p : TextPosition) : List TextPosition :=
  (event.changes.filter (fun c => c.after.contains p)).flatMap Change.before

theorem predecessor_iff_successor (event : Event) (old new : TextPosition) :
    old ∈ event.predecessors new ↔ new ∈ event.successors old := by
  simp only [Event.predecessors, Event.successors, List.mem_flatMap,
    List.mem_filter, List.contains_iff_mem]
  constructor <;> rintro ⟨change, ⟨present, matched⟩, linked⟩ <;>
    exact ⟨change, ⟨present, linked⟩, matched⟩

/-- Unlike the legacy list lookup, a missing source and an explicit removal have
different results. Existing callers of `successors` retain the flattened list. -/
def Event.successors? (event : Event) (source : TextPosition) : Option (List TextPosition) :=
  match event.changes.filter (fun c => c.before.contains source) with
  | [] => none
  | c :: cs => some (c.after ++ cs.flatMap Change.after)

theorem successors?_agrees (event : Event) (p : TextPosition) :
    (event.successors? p).getD [] = event.successors p := by
  unfold Event.successors? Event.successors
  cases event.changes.filter (fun c => c.before.contains p) <;> rfl

theorem recorded_removal (event : Event) (p : TextPosition) (c : Change)
    (h : event.changes.filter (fun row => row.before.contains p) = [c]) (removed : c.after = []) :
    event.successors? p = some [] := by
  unfold Event.successors?
  rw [h]
  simp [removed]

/-- An unrecorded destination is unknown. A recorded insertion has a known empty origin list. -/
def Event.origins? (event : Event) (target : TextPosition) : Option (List TextPosition) :=
  match event.changes.filter (fun c => c.after.contains target) with
  | [] => none
  | c :: cs => some (c.before ++ cs.flatMap Change.before)

/-- A unique result is an edition of the requested law that was in force that day. -/
theorem unique_sound {vs : List Version} {law : String} {day : Day} {v : Version}
    (h : lookup vs law day = .unique v) :
    v ∈ vs ∧ v.instrument = law ∧ v.stateAt day = .inForce := by
  let known := vs.filter (·.instrument == law)
  have hf : known.filter (fun row => row.stateAt day == .inForce) = [v] := by
    simp only [lookup] at h
    split at h
    · rename_i w he
      cases h
      exact he
    · split at h <;> contradiction
    · contradiction
  have hm : v ∈ known.filter (fun row => row.stateAt day == .inForce) := by rw [hf]; simp
  obtain ⟨hk, hs⟩ := List.mem_filter.mp hm
  obtain ⟨hv, hl⟩ := List.mem_filter.mp hk
  exact ⟨hv, beq_iff_eq.mp hl, beq_iff_eq.mp hs⟩

/-- A single matching input row suffices, independent of the order of all unrelated rows. -/
theorem unique_of_singleton {vs : List Version} {law : String} {day : Day} {v : Version}
    (h : (vs.filter (·.instrument == law)).filter (fun row => row.stateAt day == .inForce) = [v]) :
    lookup vs law day = .unique v := by simp [lookup, h]

/-- An arc requires an explicit source and destination in the same recorded change. -/
theorem successor_iff (event : Event) (p q : TextPosition) :
    q ∈ event.successors p ↔ ∃ change ∈ event.changes, p ∈ change.before ∧ q ∈ change.after := by
  simp only [Event.successors, List.mem_flatMap, List.mem_filter, List.contains_iff_mem]
  constructor
  · rintro ⟨c, ⟨hc, hp⟩, hq⟩
    exact ⟨c, hc, hp, hq⟩
  · rintro ⟨c, hc, hp, hq⟩
    exact ⟨c, ⟨hc, hp⟩, hq⟩

/-- Projecting the evidence-aware query gives the original predecessor list. -/
theorem origins?_agrees (event : Event) (p : TextPosition) :
    (event.origins? p).getD [] = event.predecessors p := by
  unfold Event.origins? Event.predecessors
  cases event.changes.filter (fun c => c.after.contains p) <;> rfl

theorem successor_iff_origin (event : Event) (p q : TextPosition) :
    q ∈ event.successors p ↔ p ∈ (event.origins? q).getD [] := by
  rw [origins?_agrees]
  exact (predecessor_iff_successor event p q).symm

/-- The end date is excluded from a nonempty historical version interval. -/
theorem end_date_excluded (v : Version) (day : Day) (reason : EndReason)
    (h : v.ending = some (day, reason)) (hstart : v.firstDay ≤ day) :
    v.stateAt day = .ended reason := by
  simp [Version.stateAt, h, Nat.not_lt.mpr hstart]

/-- 合成法典化回归：一个原法律明示废止、另一行政法规继续有效；
两者的条文都可以成为新法典明示登记的多个条文前身。不表示任何真实法律沿革。 -/
example :
    let lawA : Version := ⟨"synthetic-law", "synthetic-law-v1", "digest-a", 1, some (3,.repealed)⟩
    let regulationB : Version := ⟨"synthetic-regulation", "synthetic-reg-v1", "digest-b", 2, none⟩
    let code : Version := ⟨"synthetic-code", "synthetic-code-v1", "digest-c", 3, none⟩
    let a := lawA.position ⟨1,0⟩ [1]
    let b := regulationB.position ⟨1,0⟩ [1]
    let combined := code.position ⟨10,0⟩ [1]
    let next := code.position ⟨11,0⟩ [1]
    let event : Event :=
      { id := "synthetic-codification", kind := .codification, decided := 2, effective := 3
        source := "synthetic fixture, not legal evidence"
        oldEditions := [lawA.corpusId]
        sourceEditions := [regulationB.corpusId]
        newEditions := [code.corpusId]
        changes := [⟨[a,b], [combined,next]⟩] }
    lookup [lawA, regulationB, code] "synthetic-law" 2 = .unique lawA ∧
    lookup [lawA, regulationB, code] "synthetic-regulation" 3 = .unique regulationB ∧
    lookup [lawA, regulationB, code] "synthetic-code" 3 = .unique code ∧
    event.origins? combined = some [a,b] ∧
    event.successors? b = some [combined,next] ∧
    event.origins? (code.position ⟨1,0⟩ [1]) = none := by decide

end CnLaw.Edition
