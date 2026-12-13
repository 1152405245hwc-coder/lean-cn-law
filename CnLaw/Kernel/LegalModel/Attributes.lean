import CnLaw.Kernel.LegalModel
import Lean.Attributes

/-! 模型作者声明的法源绑定属性。仅标记已有类型化绑定，不加载抽取数据。 -/
namespace CnLaw.LawSource
open Lean

/-- 明确声明待形式化的法源；此标记不要求已有 Norm 或已完成模型。 -/
initialize sourceTag : TagAttribute ←
  registerTagAttribute `legal_source "标记原文法源对象" fun decl => do
    let info ← getConstInfo decl
    unless info.type.isConstOf ``SourceText do
      throwError "@[legal_source] requires SourceText: {decl}"

end CnLaw.LawSource

namespace CnLaw.LegalModel
open Lean

/-- 实质法律模型的作者声明。LegalModel 类型直接携带解释和法源，发现器自动识别关联；实际参与法律表述或对照的归纳类型及其他实质定义同样供覆盖审计。 -/
initialize modelTag : TagAttribute ←
  registerTagAttribute `legal_model "标记待绑定法源的实质法律模型" fun decl => do
    let info ← getConstInfo decl
    unless (match info with | .defnInfo _ | .inductInfo _ => true | _ => false) do
      throwError "@[legal_model] requires a model definition or inductive model type: {decl}"

/-- 明确分类不承载具体法律判断的辅助定义，并保留人工可审阅的理由。
不能用此标记将实质法律模型排除在法源及解释关联之外。 -/
syntax (name := legal_auxiliary) "legal_auxiliary " str : attr

initialize auxiliaryTag : ParametricAttribute String ←
  registerParametricAttribute {
    name := `legal_auxiliary
    descr := "标记非实质法律模型的辅助定义及分类理由"
    getParam := fun decl stx => do
      let info ← getConstInfo decl
      unless (match info with | .defnInfo _ | .inductInfo _ => true | _ => false) do
        throwError "@[legal_auxiliary] requires a definition or inductive type: {decl}"
      match stx with
      | `(attr| legal_auxiliary $reason:str) =>
        let explanation := reason.getString
        if explanation.trimAscii.isEmpty then
          throwError "@[legal_auxiliary] requires a nonempty reason: {decl}"
        return explanation
      | _ => throwError "expected @[legal_auxiliary \"reason\"]"
  }

end CnLaw.LegalModel
