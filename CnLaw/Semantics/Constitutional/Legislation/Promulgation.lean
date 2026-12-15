import CnLaw.Semantics.Constitutional.Legislation.Editions
import CnLaw.Semantics.Constitution.StateInstitutions.Presidency

/-!
# 法律签署公布与任职身份（2023年立法法第28、47条；2018年宪法第79、80条）

区分人大／常委会通过法律、国家主席签署主席令以及公布法律。
职务权限从宪法及立法法取得，签署者是否确为当日有资格的任职者则须
另有任职档案。没有现实任职资料时保持待定，不在本文件编造人员名单。
只覆盖上述已绑定版本；其他版别、个案适用及代理资格不得自动套用。
-/
namespace CnLaw.Semantics.Constitutional.Legislation.Promulgation

open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitutional.Legislation.Editions
open CnLaw.Semantics.Shared.ActionVocabulary
open CnLaw.Semantics.Constitution

@[legal_model] def plenaryStages : LegalModel (List (Action × OrgId)) :=
  ⟨{ source := legislationFamily.source .amended2023 28 "1"
      "全国人民代表大会通过的法律由国家主席签署主席令予以公布。"
     methods := [.literal,.systematic]
     conclusion := "全国人大通过后由国家主席签署主席令公布，签署与公布分列。"
     scopeNote := "不把通过法律与签署混同；职位定义复用宪法，个案身份和适用性另核。"
     supporting := [⟨Presidency.presidentialActionsModelBinding.reading.source,.relatedProvision,
       "2018年宪法第80条的适用决定与公布行为。"⟩] },[(.pass,npcOrgId),(.sign,presidencyOrgId),(.publish,presidencyOrgId)]⟩

@[legal_model] def plenaryStagesMapping : LegalModel.EnumerationMapping plenaryStages :=
  { entries := [("全国人民代表大会通过的法律",[(.pass,npcOrgId)]),
      ("由国家主席签署主席令",[(.sign,presidencyOrgId)]),
      ("予以公布",[(.publish,presidencyOrgId)])] }

@[norm_projection] def plenaryStagesProjection : LegalModel.EnumerationProjection plenaryStages :=
  { relation := .procedure,actor := "国家主席",prerequisites := ["全国人民代表大会通过的法律"]
    decode := fun text => do
      let rest ← text.dropPrefix? "签署主席令"
      let enactment ← plenaryStagesMapping.decode "全国人民代表大会通过的法律"
      let signature ← plenaryStagesMapping.decode "由国家主席签署主席令"
      let publication ← plenaryStagesMapping.decode rest.toString
      return enactment ++ signature ++ publication
    auditModelOmissions := true }

@[legal_model] def committeeStages : LegalModel (List (Action × OrgId)) :=
  ⟨{ plenaryStages.reading with
      source := legislationFamily.source .amended2023 47 "1"
        "常务委员会通过的法律由国家主席签署主席令予以公布。"
      conclusion := "常委会通过后由国家主席签署主席令公布，与人大通过路径分别定位。" },
    [(.pass,npcscOrgId),(.sign,presidencyOrgId),(.publish,presidencyOrgId)]⟩

@[legal_model] def committeeStagesMapping : LegalModel.EnumerationMapping committeeStages :=
  { entries := [("常务委员会通过的法律",[(.pass,npcscOrgId)]),
      ("由国家主席签署主席令",[(.sign,presidencyOrgId)]),
      ("予以公布",[(.publish,presidencyOrgId)])] }

/- 第47条暂不登记严格自动投影：全国库 S035 i_77 的 quote 缺末句号。
模型与映射保留完整官方引句，结构字段已另用真实快照诊断；
这不计入严格自动通过，须待抽取修复后补接。 -/

/-- 凭国家主席职位签署的依据链：适用规则、有权机关的具体决定、当日
已确认任职身份均不能省略。规则适用性由统一版本设施及个案规则提供，
本文件不另写施行日期常量或局部选版器，也不把在职等同于有权签署任何文件。 -/
@[legal_model] def signPromulgation (rows : List CnLaw.OfficeHolding.Holding)
    (person : CnLaw.OfficeHolding.PersonId) (day : CnLaw.OfficeHolding.Day)
    (issuer : OrgId) (sourceApplicable : FactStatus)
    (decision : OrgId → Presidency.Act → FactStatus) : FactStatus :=
  CnLaw.OfficeHolding.assessAct rows person Presidency.presidentOffice.expected day
    (sourceApplicable.and (Presidency.exercise .president .promulgate issuer decision))

@[legal_model] def signPromulgationBinding : LegalModel
    (List CnLaw.OfficeHolding.Holding → CnLaw.OfficeHolding.PersonId → CnLaw.OfficeHolding.Day →
      OrgId → FactStatus → (OrgId → Presidency.Act → FactStatus) → FactStatus) :=
  ⟨{ plenaryStages.reading with
      conclusion := "两种通过路径均需法定签署权限及本次签署者当日任职证据。"
      supporting := plenaryStages.reading.supporting ++
        [⟨committeeStages.reading.source,.relatedProvision,"2023年立法法第47条的常委会路径。"⟩,
         ⟨Presidency.presidentOffice.reading.source,.relatedProvision,"2018年宪法第79条的职位依据。"⟩]
      externalFacts := ["本案适用的版别及规则；决定机关针对本法律的决定；签署者当日任职与代理资格。"] },
    signPromulgation⟩

/-- 一项一般性质覆盖两条法定决定路径及全部三态适用／决定证据。
已确认任职也不能把缺少适用依据或决定的请求变成授权成立。 -/
example (rows : List CnLaw.OfficeHolding.Holding) (record : CnLaw.OfficeHolding.Holding)
    (day : CnLaw.OfficeHolding.Day) (issuer : OrgId) (applicable decision : FactStatus)
    (route : issuer = npcOrgId ∨ issuer = npcscOrgId)
    (holder : CnLaw.OfficeHolding.lookup rows Presidency.presidentOffice.expected day = .unique record)
    (confirmed : record.confirmed = .established) :
    signPromulgation rows record.person day issuer applicable (fun _ _ => decision) =
      applicable.and decision := by
  unfold signPromulgation
  rw [CnLaw.OfficeHolding.known_holder_preserves_authority _ _ _ _ _ holder confirmed]
  rcases route with rfl | rfl <;> cases applicable <;> cases decision <;> rfl

end CnLaw.Semantics.Constitutional.Legislation.Promulgation
