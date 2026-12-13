import CnLawNormVerify.Pilot
import CnLaw.Semantics.Constitutional.Organization.Authority

/-! 2018年宪法修正案第52条的局部条号沿革。旧版以外部版本地址标注；
2018年版另从全国抽取数据回读。法源、手工核对范围及未决问题见专题说明。 -/
namespace NormSemanticsPilot.SupervisionCommissionHistory

open CnLaw CnLaw.DatedReference CnLaw.Semantics.OrganizationAuthority

private def before2018 : ExternalEdition :=
  ⟨"constitution", "constitution_2004", 20040314, some (20180311, .superseded),
    "https://www.gjxfj.gov.cn/gjxfj/fgwj/flfg/webinfo/2004/03/1601761496924922.htm"⟩

private def after2018 : ExternalEdition :=
  ⟨"constitution", "constitution_2018", 20180311, none,
    "https://www.cac.gov.cn/2018-03/22/c_1122572643.htm"⟩

private def firstParagraph (edition : ExternalEdition) (article : Nat) : ProvisionAddr :=
  ⟨edition.editionId, ⟨article, 0⟩, [1]⟩

private def amendment : ExternalAmendmentEvent :=
  { id := "constitution-2018-amendment-52", decided := 20180311, effective := 20180311
    source := "https://www.cac.gov.cn/2018-03/11/c_1122521245.htm"
    oldEdition := before2018.editionId, newEdition := after2018.editionId
    changes := [⟨[firstParagraph before2018 124], [firstParagraph after2018 129]⟩,
                ⟨[], [firstParagraph after2018 124]⟩] }

example : ExternalEdition.lookup [before2018, after2018] "constitution" 20180310 = some before2018 ∧
    ExternalEdition.lookup [before2018, after2018] "constitution" 20180311 = some after2018 := by decide

example : amendment.successors (firstParagraph before2018 124) = [firstParagraph after2018 129] ∧
    amendment.predecessors (firstParagraph after2018 124) = [] := by decide

-- An empty predecessor lookup also succeeds when the addition record is missing.
example : ⟨[], [firstParagraph after2018 124]⟩ ∈ amendment.changes := by decide

private def sourceText (article : Nat) (path : String) : Option String :=
  match lookup ⟨"cn_01_001", "2018-03-11", ⟨article, 0⟩, path⟩ constitution with
  | .found [r] => some r.quote
  | _ => none

-- 路径 "7" 是全国数据的定位键，包含逐项拆分的列表行。
example : sourceText 124 "1" = some "中华人民共和国设立国家监察委员会和地方各级监察委员会。" ∧
    sourceText 124 "7" = some "监察委员会的组织和职权由法律规定。" ∧
    sourceText 129 "1" = some "中华人民共和国设立最高人民法院、地方各级人民法院和军事法院等专门人民法院。" := by
  simp only [sourceText, lookup, constitution, CnLawNational.N.Constitution.S001.items, List.filter_append]
  exact ⟨rfl, rfl, rfl⟩

end NormSemanticsPilot.SupervisionCommissionHistory
