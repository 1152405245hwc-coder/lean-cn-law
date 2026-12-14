import CnLaw.Kernel.Organization
import CnLaw.Kernel.LegalModel

/-!
# 组织身份与原文名称

机关的稳定身份、原文表述及具体授权是不同对象。内核不登记任何机关名称；
专题在有版别的解释绑定旁声明名称映射。名称匹配不产生职权。
-/

namespace CnLaw.Organization

/-- 一项身份的法定名称及经解释确认的别称。允许多个名称指向同一身份，
不把别称当作独立机关。每个名称须在这次绑定的同版原文中有依据。 -/
structure IdentityNames {α : Type} (model : CnLaw.LegalModel α) where
  names : List String
  nonempty : !names.isEmpty = true
  distinct : names.Nodup
  termsPresent : names.all (fun name => !(name == "")) = true
  /-- 主法源明示该机关为规范主体，而不只是被列举或设立的对象。
  这一语义标记可驱动主体名称对照，不自动声明整个规范已一致。 -/
  sourceSubject : Bool := false
  /-- 原文以并列省略方式共用名称的一部分时，显式登记完整名称及原文片段。
  片段证据只验证书写依据，不由内核猜测语法、身份或权限。 -/
  composedNames : List (String × List String) := []

/-- 原文可核验性与名称解码分开，核验层对真实固定原文另行确认。 -/
def IdentityNames.sourceTermsPresent {α : Type} {model : CnLaw.LegalModel α}
    (mapping : IdentityNames model) : Bool :=
  let quotations := model.quotation :: (model.supporting.filter fun source =>
    source.provision.law == model.provision.law &&
    source.provision.edition == model.provision.edition).map (·.quotation)
  mapping.names.all fun name =>
    !(name == "") && quotations.any fun quote =>
      quote.contains name || mapping.composedNames.any fun (full, parts) =>
        full == name && parts.length > 1 && String.join parts == name &&
          parts.all (fun part => !(part == "") && quote.contains part)

/-- 文本覆盖审阅既保留明示名称，也保留经登记的并列省略组成片段。
这些词项可能来自同版辅助法源；核验端不得把它们默认为主引文中的覆盖。 -/
def IdentityNames.textTerms {α : Type} {model : CnLaw.LegalModel α}
    (mapping : IdentityNames model) : List String :=
  (mapping.names ++ mapping.composedNames.flatMap Prod.snd).eraseDups

/-- 仅做显式名称解码；没有映射的名称保持未知，不猜测同名机构的权限。 -/
def IdentityNames.decode {α : Type} {model : CnLaw.LegalModel α}
    (mapping : IdentityNames model) (name : String) : Option α :=
  if mapping.names.contains name then some model.expected else none

/-- 具体专题以有限表示类型表达法律角色时，从其既有原文映射引用共同机关。
这一关联复用同一模型和原文，不新增平行名称表；未识别或非机关角色返回 none。 -/
structure OrganizationReferences {α : Type} {model : CnLaw.LegalModel (List α)}
    (mapping : CnLaw.LegalModel.EnumerationMapping model) where
  referent : α → Option OrgRef

/-- 同一具名机构名称在不同历史或地域法源下确实指不同机关时，
必须独立绑定该区别的法律依据与解释，不由字符串匹配自动合并。 -/
structure IdentityDistinction (model : CnLaw.LegalModel (OrgId × OrgId)) where
  different : model.expected.1 ≠ model.expected.2

end CnLaw.Organization
