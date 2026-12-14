-- Generated from existing manifest/catalog effect anchors; do not edit.
import CnLaw.Kernel.Edition
import CnLaw.Kernel.LegalModel

namespace CnLaw.Generated.ValidityEvents
open CnLaw.LawSource CnLaw.TemporalValidity CnLaw.LegalModel

def nationalVersions : List CnLaw.Edition.Version := [
  ⟨"cn_02_055", "cn_02_055", "74b54ce64f52e540a1d684998aaf25ceb81d5a2ea650d97faccd7b2fbc0a45fd", 20260701, none⟩
]

-- Only the explicitly pinned national article fragments, not the whole statutes.
def checkedNationalFragments : List CnLaw.Statute := [
  { id := "cn_02_055", titleZh := "中华人民共和国民族团结进步促进法", titleEn := "中华人民共和国民族团结进步促进法", level := .nationalLaw, enactedDate := "2026-03-12", effectiveDate := "2026-07-01", chinaLawPath := "法律/民族团结进步促进法", expectedStartArticle := 65, sections := [⟨"cn_02_055#art65", "cn_02_055", 65, .inForce, [("1", .inForce)], [], "法律/民族团结进步促进法/第065条.md", 3, 0, []⟩] },
]

def edition_cn_02_055_2026_03_12 : CnLaw.Edition.Reference := ⟨"cn_02_055", "2026-03-12"⟩

def edition_labor_dispute_interp2_2025_07_31 : CnLaw.Edition.Reference := ⟨"labor_dispute_interp2", "2025-07-31"⟩

def knownEditions : List CnLaw.Edition.Reference := [
  edition_cn_02_055_2026_03_12,
  edition_labor_dispute_interp2_2025_07_31
]

def review_cn_02_055_2026_03_12_65_1 : ReviewedValidity :=
  ⟨(SourceText.inEdition edition_cn_02_055_2026_03_12 ⟨65, 0⟩ "1" "本法自2026年7月1日起施行。"), ⟨[⟨.corpus "cn_02_055", 20260701, .commencement⟩]⟩, true⟩

def review_labor_dispute_interp2_2025_07_31_21_1 : ReviewedValidity :=
  ⟨(SourceText.inEdition edition_labor_dispute_interp2_2025_07_31 ⟨21, 0⟩ "1" "本解释自2025年9月1日起施行。《最高人民法院关于审理劳动争议案件适用法律问题的解释（一）》（法释〔2020〕26号）第三十二条第一款同时废止。最高人民法院此前发布的司法解释与本解释不一致的，以本解释为准。"), ⟨[⟨.provision "labor_dispute_interp1" ⟨32, 0⟩ [1], 20250901, .ending .repealed⟩, ⟨.corpus "labor_dispute_interp2", 20250901, .commencement⟩]⟩, false⟩

def reviewed : List ReviewedValidity := [
  review_cn_02_055_2026_03_12_65_1,
  review_labor_dispute_interp2_2025_07_31_21_1
]

end CnLaw.Generated.ValidityEvents
