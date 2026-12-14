import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Kernel.LegalModel.Attributes

/-!
# 审计法2021年修正文本第7条：审计署的组织身份

全国人大常委会2021年10月23日修正，2022年1月1日施行。正文使用仓库全国语料
`lexifina/china-law@8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f`
的《审计法》第007条，与其版本出处记录核对；官方全文：
https://www.npc.gov.cn/wxzlhgb/c27214/gb2021/202112/P020230313536853665851.pdf
第7条提供宪法第91条所称设立审计机关的具体机构名称；不倒推旧版审计法。
-/
namespace CnLaw.Semantics.Economic.Audit
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

inductive Edition where | amended2021 deriving DecidableEq, Repr

/-- 已核对的版别身份；全国骨架记录施行日，未在此另造正文效力档案。 -/
@[legal_edition_family] def auditFamily : CnLaw.Edition.Family Edition :=
  { instrument := "cn_05_021"
    registered := [(.amended2021, ⟨⟨"cn_05_021","2021-10-23"⟩,"中华人民共和国审计法"⟩)]
    nonempty := by decide
    sameInstrument := by decide
    uniqueKeys := by decide
    uniqueValues := by decide }

@[legal_model] def nationalAuditIdentity : LegalModel OrgId :=
  ⟨{ source := auditFamily.source .amended2021 7 "1" "国务院设立审计署，在国务院总理领导下，主管全国的审计工作。审计长是审计署的行政首长。"
     methods := [.literal]
     conclusion := "2021年修正审计法明示国务院设立审计署，主管全国审计。"
     scopeNote := "复用既有审计署组织键；不把部门名称推成任意审计权限，不倒推旧版身份。" }, naoOrgId⟩

@[legal_model, legal_organization] def nationalAuditNames : IdentityNames nationalAuditIdentity :=
  ⟨["审计署"], by decide, by decide, by decide, false, []⟩

/-- 审计署是有明文具体组织依据的宪法第91条国务院审计机关。
具体行权的法定条件及所属时间范围仍须按适用版本核实。 -/
@[legal_model] def nationalAuditRole : LegalModel (OrgId × OrgType) :=
  ⟨{ source := nationalAuditIdentity.reading.source
     methods := [.systematic,.literal]
     conclusion := "审计法第7条给出宪法第91条中央审计机关的具体组织身份。"
     scopeNote := "本关联以2021年修正的审计法适用为前提；不将总理领导解释为任意干涉个案审计。"
     supporting := [⟨nationalAuditClass.reading.source,.relatedProvision,"宪法中的国务院审计机关类别。"⟩] },
    (naoOrgId,nationalAuditType)⟩

end CnLaw.Semantics.Economic.Audit
