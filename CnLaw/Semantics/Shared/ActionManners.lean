import CnLaw.Semantics.Shared.ActionVocabulary
import CnLaw.Kernel.Organization

/-!
# 行为方式限定

自由、自主、独立、模范、密切和尽力是不同的方式标签，不能互换。
标签不自带某个法律的解释；调用方以 LegalModel 绑定具体规则，给出
修饰的动作及适用认定。缺少规则不得默认“自由地”就是没有其他条件。
本模块没有解释采纳状态，仍复用 Interpretation/Candidate 的既有机制。
-/
namespace CnLaw.Semantics.Shared.ActionManners

open CnLaw.Organization CnLaw.Semantics.Shared.ActionVocabulary

@[legal_auxiliary "行为方式词汇，不提供全局法律解释"]
inductive Manner where
  | free | autonomous | independent | exemplary | closeContact | effort
  deriving DecidableEq, Repr

/-- 限定标签及其外部认定由调用方解释。泛型标签允许表示程度，
但公共层不设“重大”“充分”等词的统一刻度，也不默认不同法域同名同义。 -/
@[legal_auxiliary "通用动作限定结构，不决定具体程度或方式的法律解释"]
structure ModifierRule (Qualifier Facts : Type) where
  action : Action
  qualifier : Qualifier
  assess : Facts → FactStatus

@[legal_auxiliary "方式限定复用统一组合结构"]
abbrev MannerRule (Facts : Type) := ModifierRule Manner Facts

@[legal_auxiliary "程度限定的类型和认定由调用法律解释提供，不限于数值"]
abbrev DegreeRule (Degree Facts : Type) := ModifierRule Degree Facts

/-- 程度和方式共用组合方法，保留原动作的条件；缺失或限定对象不符时未决。
仅数量型程度应复用 QuantityCriteria 的单位、口径及精确界值工具。 -/
@[legal_auxiliary "组合动作前提与显式限定，不将词汇标签作为当然授权"]
def qualifyModifier [DecidableEq Qualifier] (rule : Option (ModifierRule Qualifier Facts))
    (action : Action) (qualifier : Qualifier) (base : FactStatus) (facts : Facts) : FactStatus :=
  match rule with
  | none => .undetermined
  | some r =>
      if r.action = action ∧ r.qualifier = qualifier then base.and (r.assess facts) else .undetermined

@[legal_auxiliary "具体方式调用统一动作限定接口"]
def qualify (rule : Option (MannerRule Facts)) (action : Action) (manner : Manner)
    (base : FactStatus) (facts : Facts) : FactStatus :=
  qualifyModifier rule action manner base facts

@[legal_auxiliary "具体程度调用统一动作限定接口，不自动提供法律刻度"]
def qualifyDegree [DecidableEq Degree] (rule : Option (DegreeRule Degree Facts))
    (action : Action) (degree : Degree) (base : FactStatus) (facts : Facts) : FactStatus :=
  qualifyModifier rule action degree base facts

/-- 只核对决定归属与行为主体的身份；不由此解释某个词或取得自主权。
调用方仅在同一事项的归属已唯一核实时提供 some，缺失或冲突均用 none。 -/
@[legal_auxiliary "通用决定归属身份核对，不提供法定自主权"]
def ownerMatches [DecidableEq Actor] (facts : Actor × Option Actor) : FactStatus :=
  match facts.2 with
  | none => .undetermined
  | some owner => .ofBool (decide (owner = facts.1))

@[legal_auxiliary "通用限定组合的性质，不决定具体法定方式或程度"]
theorem missing_rule (action : Action) (manner : Manner) (base : FactStatus) (facts : Facts) :
    qualify none action manner base facts = .undetermined := rfl

@[legal_auxiliary "通用限定组合的性质，不决定具体法定方式或程度"]
theorem matched_rule (r : MannerRule Facts) (base : FactStatus) (facts : Facts) :
    qualify (some r) r.action r.qualifier base facts = base.and (r.assess facts) := by
  simp [qualify,qualifyModifier]

@[legal_auxiliary "通用限定组合的性质，不决定具体法定方式或程度"]
theorem mismatched_rule (r : MannerRule Facts) (action : Action) (manner : Manner)
    (base : FactStatus) (facts : Facts) (wrong : r.action ≠ action ∨ r.qualifier ≠ manner) :
    qualify (some r) action manner base facts = .undetermined := by
  rcases wrong with wrong | wrong <;> simp [qualify,qualifyModifier,wrong]

/-- 任意类型的程度认定不能绕过动作原有的必要条件。 -/
@[legal_auxiliary "通用限定组合的性质，不决定具体法定方式或程度"]
theorem matched_degree [DecidableEq Degree] (r : DegreeRule Degree Facts)
    (base : FactStatus) (facts : Facts) :
    qualifyDegree (some r) r.action r.qualifier base facts = base.and (r.assess facts) := by
  simp [qualifyDegree,qualifyModifier]

end CnLaw.Semantics.Shared.ActionManners
