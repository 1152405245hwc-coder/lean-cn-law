import CnLaw.Kernel.Organization
import CnLaw.Kernel.LawSource

/-!
# 有日期与依据的人员任职

只提供人员、具体职位及任职记录，不列举任何国家的机关或职务。
`OfficeId` 是一个具体职位席位，不是可有多人同时担任的职务类别。
日期复用既有已验证日期键和半开区间；任职依据、资格认定与本次行为授权
分开。姓名相同、知道职称或记录存在，都不能代替已核实的任职资格。
-/
namespace CnLaw.OfficeHolding

open CnLaw.Organization
abbrev Day := CnLaw.TemporalValidity.Day

structure PersonId where
  key : String
  deriving DecidableEq, Repr

structure OfficeId where
  key : String
  deriving DecidableEq, Repr

structure Holding where
  person : PersonId
  office : OfficeId
  begins : Day
  ending : Option Day
  basis : CnLaw.LawSource.SourceText
  confirmed : FactStatus := .undetermined
  deriving DecidableEq

def Holding.validInterval (r : Holding) : Bool := intervalValid r.begins r.ending

def Holding.covers (r : Holding) (office : OfficeId) (day : Day) : Bool :=
  decide (r.office = office) && intervalContains r.begins r.ending day

inductive Lookup where
  | unknownOffice | outsideRecordedPeriods | invalidEvidence
  | unique (record : Holding)
  | conflict (records : List Holding)
  deriving DecidableEq

/-- 不从重复、冲突或非法期间中挑一个任职者。缺记录和超出已记期间分别保留。 -/
def lookup (rows : List Holding) (office : OfficeId) (day : Day) : Lookup :=
  let known := rows.filter (fun r => decide (r.office = office))
  if known.any (fun r => !r.validInterval) then .invalidEvidence else
  match rows.filter (fun r => r.covers office day) with
  | [] => if known.isEmpty then .unknownOffice else .outsideRecordedPeriods
  | [r] => .unique r
  | rs => .conflict rs

/-- 仅核验“以该职位任职者身份实施本次行为”这一依据链。
任职未证实、任职档案冲突或期间缺证时待定；本次授权须由调用法律另核。
否定结果不排除可能存在的其他职务、代理或授权依据。 -/
def assessAct (rows : List Holding) (person : PersonId) (office : OfficeId)
    (day : Day) (actAuthority : FactStatus) : FactStatus :=
  match lookup rows office day with
  | .unique r =>
      if r.confirmed = .established then
        if r.person = person then actAuthority else .negated
      else .undetermined
  | _ => .undetermined

theorem exact_end_excluded (r : Holding) (day : Day) (h : r.ending = some day) :
    r.covers r.office day = false := by
  simp [Holding.covers,intervalContains,h]

/-- 任期首日计入；具体期间必须已经有效，不能由此修补倒置日期。 -/
theorem at_beginning (r : Holding) : r.covers r.office r.begins = r.validInterval := by
  cases ending : r.ending <;>
    simp [Holding.covers,Holding.validInterval,intervalValid,intervalContains,ending]

theorem lookup_single (r : Holding) (day : Day)
    (valid : r.validInterval = true) (active : r.covers r.office day = true) :
    lookup [r] r.office day = .unique r := by
  simp [lookup,valid,active]

/-- 同一职位在交接日只取新任记录，旧任的结束日不再计入。
这是对给定档案的查询性质，不证明现实中的任命或继任已经发生。 -/
theorem lookup_handoff (old newer : Holding) (day : Day)
    (office : old.office = newer.office) (ending : old.ending = some day)
    (beginning : newer.begins = day)
    (oldValid : old.validInterval = true) (newValid : newer.validInterval = true) :
    lookup [old,newer] newer.office day = .unique newer := by
  have oldInactive : old.covers newer.office day = false := by
    simpa only [office] using exact_end_excluded old day ending
  have newActive : newer.covers newer.office day = true := by
    have h := at_beginning newer
    rw [beginning,newValid] at h
    exact h
  simp [lookup,office,oldValid,newValid,oldInactive,newActive]

theorem lookup_unique_sound (rows : List Holding) (office : OfficeId) (day : Day) (r : Holding)
    (h : lookup rows office day = .unique r) : r ∈ rows ∧ r.covers office day = true := by
  have filtered : rows.filter (fun row => row.covers office day) = [r] := by
    by_cases invalid : ((rows.filter (fun record => decide (record.office = office))).any
        (fun record => !record.validInterval)) = true
    · simp [lookup,invalid] at h
    · simp only [lookup,ite_eq_right invalid] at h
      split at h
      · split at h <;> contradiction
      · rename_i record he
        cases h
        exact he
      · contradiction
  have member : r ∈ rows.filter (fun row => row.covers office day) := by rw [filtered]; simp
  exact List.mem_filter.mp member

theorem missing_record_is_undetermined (person : PersonId) (office : OfficeId)
    (day : Day) (authority : FactStatus) : assessAct [] person office day authority = .undetermined := rfl

theorem known_holder_preserves_authority (rows : List Holding) (office : OfficeId)
    (day : Day) (r : Holding) (authority : FactStatus)
    (h : lookup rows office day = .unique r) (confirmed : r.confirmed = .established) :
    assessAct rows r.person office day authority = authority := by
  simp [assessAct,h,confirmed]

theorem unconfirmed_holder_is_undetermined (rows : List Holding) (person : PersonId)
    (office : OfficeId) (day : Day) (r : Holding) (authority : FactStatus)
    (h : lookup rows office day = .unique r) (pending : r.confirmed ≠ .established) :
    assessAct rows person office day authority = .undetermined := by
  simp [assessAct,h,pending]

theorem conflicting_holders_are_undetermined (rows conflicting : List Holding)
    (person : PersonId) (office : OfficeId) (day : Day) (authority : FactStatus)
    (h : lookup rows office day = .conflict conflicting) :
    assessAct rows person office day authority = .undetermined := by
  simp [assessAct,h]

end CnLaw.OfficeHolding
