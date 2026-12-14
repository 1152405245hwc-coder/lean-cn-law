import CnLaw.Kernel.Organization
import CnLaw.Kernel.LegalModel.Attributes

/-!
# 关系限定的组合

“互相”不只是显示文字：同一对主体的正向、反向关系须分别核验。
调用方仍决定具体关系、主体范围、适用条件和法源；双向配合或制约不表示
双方职权相同、可以互相代行，亦不表示整个关系在所有主体上全局对称。
-/
namespace CnLaw.Semantics.Shared.Relations

open CnLaw.Organization

@[legal_auxiliary "关系的方向组合，不决定任何具体法律义务"]
inductive Direction where
  | oneWay | mutual
  deriving DecidableEq, Repr

@[legal_auxiliary "按调用方明确的方向核验关系，复用三态合取"]
def assessRelation (direction : Direction) (relation : Actor → Actor → FactStatus)
    (a b : Actor) : FactStatus :=
  match direction with
  | .oneWay => relation a b
  | .mutual => (relation a b).and (relation b a)

@[legal_auxiliary "纯三态关系合取性质，不声明法定义务"]
theorem mutual_established_iff (relation : Actor → Actor → FactStatus) (a b : Actor) :
    assessRelation .mutual relation a b = .established ↔
      relation a b = .established ∧ relation b a = .established :=
  FactStatus.and_eq_established_iff _ _

end CnLaw.Semantics.Shared.Relations
