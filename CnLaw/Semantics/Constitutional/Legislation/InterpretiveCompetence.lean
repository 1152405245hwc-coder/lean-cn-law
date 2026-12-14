import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Constitutional.Legislation.Editions
import CnLaw.Kernel.InterpretiveAuthority

/-!
# 法律解释的机关权限（2023年立法法第48、119条）

本模型只判断上述条文明示的解释机关与解释对象。机关身份复用宪法中的法源绑定，
不在内核枚举。指导案例、登记规范、规章解释需要各自的专项法源；
未取得证据的事项不得沿用一张泛化机关权限表。
-/

namespace CnLaw.Semantics.Constitutional.Legislation.InterpretiveCompetence

open CnLaw CnLaw.InterpretiveAuthority CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitutional.Legislation.Editions

/-- 2023年立法法第48条第一款将法律解释权归属全国人大常委会。
未知身份不等于明确的不同机关。 -/
@[legal_model] def statutoryCompetence (actor : IssuerRef) : Finding :=
  match actor with
  | .unidentified => .undetermined
  | .organization id => if id == npcscIdentity.expected then .established else .negated
  | .organizationType _ => .undetermined

@[legal_model] def statutoryCompetenceBinding : LegalModel (IssuerRef → Finding) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 48) "1" "法律解释权属于全国人民代表大会常务委员会。"
     methods := [.literal]
     conclusion := "法律解释权属于全国人大常委会，不属于不同的具名机关。"
     scopeNote := "身份未知或仅提供机关类别时保持待定；遗留的程序与效力由独立证据判断。"
     supporting := [⟨npcscIdentity.reading.source,.relatedProvision,"常委会的统一组织身份。 "⟩] },
    statutoryCompetence⟩

/-- 第119条：最高法与最高检分别在审判、检察工作中解释具体应用问题。
已识别的地方审判、检察机关不具有本条所述解释权限。 -/
@[legal_model] def applicationCompetence (actor : IssuerRef) (matter : InterpretiveMatter) : Finding :=
  match actor, matter with
  | .organization id, .trialApplication =>
      if id == supremeCourtIdentity.expected then .established
      else if id == supremeProcuratorateIdentity.expected then .negated else .undetermined
  | .organization id, .procuratorateApplication =>
      if id == supremeProcuratorateIdentity.expected then .established
      else if id == supremeCourtIdentity.expected then .negated else .undetermined
  | .organizationType ty, .trialApplication
  | .organizationType ty, .procuratorateApplication =>
      if ty == localCourtIdentity.expected || ty == localProcuratorateIdentity.expected then .negated
      else .undetermined
  | _, _ => .undetermined

@[legal_model] def applicationCompetenceBinding : LegalModel (IssuerRef → InterpretiveMatter → Finding) :=
  ⟨{ source := legislationFamily.source .amended2023 (.ordinary 119) "1" "最高人民法院、最高人民检察院作出的属于审判、检察工作中具体应用法律的解释，应当主要针对具体的法律条文，并符合立法的目的、原则和原意。遇有本法第四十八条第二款规定情况的，应当向全国人民代表大会常务委员会提出法律解释的要求或者提出制定、修改有关法律的议案。"
     methods := [.literal,.systematic]
     conclusion := "两高分别在审判、检察工作中具体应用法律；其他审判、检察机关不得作出该种解释。"
     scopeNote := "只核机关与事项；具体文件的内容、通过、公布和备案另查。"
     supporting := [⟨legislationFamily.source .amended2023 (.ordinary 119) "3" "最高人民法院、最高人民检察院以外的审判机关和检察机关，不得作出具体应用法律的解释。", .relatedProvision, "明文禁止其他审判、检察机关作此解释。"⟩,
      ⟨supremeCourtIdentity.reading.source,.relatedProvision,"最高人民法院的组织身份。 "⟩,
      ⟨supremeProcuratorateIdentity.reading.source,.relatedProvision,"最高人民检察院的组织身份。 "⟩,
      ⟨localCourtIdentity.reading.source,.relatedProvision,"地方人民法院类别。 "⟩,
      ⟨localProcuratorateIdentity.reading.source,.relatedProvision,"地方人民检察院类别。 "⟩] },
    applicationCompetence⟩

/-- 必须选择适用的法源政策。这里只组合本文件已绑定的两种规则，
不把其他解释事项的证据缺失变成否定或授权。 -/
@[legal_model] def competence : CompetencePolicy := fun issuer matter =>
  match matter with
  | .statuteMeaning => statutoryCompetence issuer
  | .trialApplication | .procuratorateApplication => applicationCompetence issuer matter
  | _ => .undetermined

@[legal_model] def competenceBinding : LegalModel CompetencePolicy :=
  ⟨{ source := statutoryCompetenceBinding.reading.source
     methods := [.systematic]
     conclusion := "按解释事项分别调用第48条或第119条；其他事项尚未在本模型获得授权证据。"
     scopeNote := "只适用于已核对的2023年修正文本，不替代个案选版。"
     supporting := [⟨applicationCompetenceBinding.reading.source,.relatedProvision,"两高权限。 "⟩,
      ⟨legislationFamily.source .amended2023 (.ordinary 119) "3" "最高人民法院、最高人民检察院以外的审判机关和检察机关，不得作出具体应用法律的解释。",.relatedProvision,"其他审判、检察机关的限制。 "⟩,
      ⟨npcscIdentity.reading.source,.relatedProvision,"常委会的统一组织身份。 "⟩,
      ⟨supremeCourtIdentity.reading.source,.relatedProvision,"最高人民法院的组织身份。 "⟩,
      ⟨supremeProcuratorateIdentity.reading.source,.relatedProvision,"最高人民检察院的组织身份。 "⟩,
      ⟨localCourtIdentity.reading.source,.relatedProvision,"地方人民法院类别。 "⟩,
      ⟨localProcuratorateIdentity.reading.source,.relatedProvision,"地方人民检察院类别。 "⟩] },
    competence⟩

example : competence (.organization npcscOrgId) .statuteMeaning = .established := by decide
example : competence (.organization supremeCourtOrgId) .procuratorateApplication = .negated := by decide
example : competence (.organizationType localCourtType) .trialApplication = .negated := by decide
example : competence .unidentified .trialApplication = .undetermined := by decide
example : competence (.organization supremeCourtOrgId) .guidingPoint = .undetermined := by decide

end CnLaw.Semantics.Constitutional.Legislation.InterpretiveCompetence

/-! ## 既有授权程序回归（含明确标注的合成授权） -/

/-! v3 回归：出处字段约束、发布/施行/备案分离、Candidate 组合入口。 -/
namespace CnLaw.AuthorityTests

open CnLaw.Interpretation
open CnLaw.InterpretiveAuthority
open CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitutional.Legislation.InterpretiveCompetence

example : True := by
  let spc : IssuerRef := .organization supremeCourtIdentity.expected
  let spp : IssuerRef := .organization supremeProcuratorateIdentity.expected
  let localCourt : IssuerRef := .organizationType localCourtIdentity.expected
  -- This is a synthetic input to test the procedure outside the verified authority
  -- sources of Articles 48/119. It is not a registry entry for a real named organ.
  let adminFixtureId : CnLaw.Organization.OrgId := ⟨"synthetic-registration-authority"⟩
  let adminFixture : IssuerRef := .organization adminFixtureId

  let supplementedPolicy : CompetencePolicy := fun issuer matter =>
    if (issuer == adminFixture && matter == .otherLawApplication) ||
       (issuer == spc && matter == .guidingPoint) then .established
    else competence issuer matter


  let verified (b : AuthorityBasis) (iss : IssuerRef) (m : InterpretiveMatter)
      (p : ProcedureMarks) (pub : PublicationRecord) (sc : ScopeInput) : InterpretiveAuthorization :=
    { basis := b, issuer := iss, matter := m, procedure := p, publication := pub, scope := sc
      issuerVerified := .established, textVerified := .established, factsVerified := .established }

  -- 法释〔2025〕12号：2025-08-01 发布，2025-09-01 施行；备案自发布起 30 日，deadline=20250831
  let spcBasis : AuthorityBasis :=
    { kind := .judicialInterpretation, sourceTitle := "劳动争议解释（二）"
      documentNumber := "法释〔2025〕12号", effectiveDate := some 20250901 }
  let spcProc : ProcedureMarks :=
    { passedJudicialCommittee := true, publishedAsOfficialGazette := true
      documentNumber := "法释〔2025〕12号", documentNumberIssuer := some supremeCourtIdentity.expected,
      numberMatchesForm := true, formIsRecognized := true }
  let spcPubWith (e : Option Nat) : PublicationRecord :=
    { publishedOn := 20250801, effectiveOn := 20250901, filingDeadlineOn := 20250831, evidenceKnownOn := e }

  -- 场景 1：三轴分离 —— 9/2 已过发布后 30 日窗口，不能仍按期内
  let scJudgment := verified spcBasis spc .trialApplication spcProc (spcPubWith (some 20250820)) {}
  have : authorize supplementedPolicy scJudgment 20250902 = .authorized := by decide
  -- 类别不是具体发文机关；即便合成权限策略明示成立，也不能证明具体授权。
  let categoryOnly := {scJudgment with issuer := localCourt}
  have : authorize (fun _ _ => .established) categoryOnly 20250902 = .pendingVerification := by decide
  let issuerMissing := {scJudgment with procedure := {spcProc with documentNumberIssuer := none}}
  have : authorize supplementedPolicy issuerMissing 20250902 = .pendingVerification := by decide
  let wrongIssuer := {scJudgment with procedure :=
    {spcProc with documentNumberIssuer := some supremeProcuratorateIdentity.expected}}
  have : authorize supplementedPolicy wrongIssuer 20250902 = .unauthorized .documentNumberMismatch := by decide

  have : filingStateAt scJudgment 20250902 = .evidenceFiled := by decide
  have : authorize supplementedPolicy scJudgment 20250815 = .unauthorized .beforeEffective := by decide

  -- 场景 1a【维护者反例】：证据 8/20 可知，查询 8/10 → 尚未取得证据，不得返回 evidenceFiled
  have : filingStateAt scJudgment 20250810 = .withinWindowNoEvidence := by decide

  -- 场景 1b【维护者反例】：证据 9/3 可知，查询 9/4 → 已取得证据但晚获知，不得返回 overdueNoEvidence
  let scLateEvidence := verified spcBasis spc .trialApplication spcProc
    { publishedOn := 20250801, effectiveOn := 20250901, filingDeadlineOn := 20250831, evidenceKnownOn := some 20250903 } {}
  have : filingStateAt scLateEvidence 20250904 = .evidenceAvailableUnknownTiming := by decide
  have : authorize supplementedPolicy scLateEvidence 20250904 = .authorizedPendingFiling := by decide

  let scOverdue := verified spcBasis spc .trialApplication spcProc (spcPubWith none) {}
  have : filingStateAt scOverdue 20250902 = .overdueNoEvidence := by decide
  have : authorize supplementedPolicy scOverdue 20250902 = .authorizedPendingFiling := by decide
  have : effectOf scOverdue (authorize supplementedPolicy scOverdue 20250902) = .binding := by decide

  let scWithin := verified spcBasis spc .trialApplication spcProc
    { publishedOn := 20250901, effectiveOn := 20250901, filingDeadlineOn := 20250930, evidenceKnownOn := none } {}
  have : authorize supplementedPolicy scWithin 20250902 = .authorizedPendingFiling := by decide

  -- 场景 2【反例 A】：载体换成草案 → 不得同一结果
  let draftCarrier : InterpretiveAuthorization :=
    { scJudgment with basis := { spcBasis with kind := .counterfactualOrDraft } }
  have : authorize supplementedPolicy draftCarrier 20250902 = .unauthorized .carrierMismatch := by decide
  have : effectOf draftCarrier (authorize supplementedPolicy draftCarrier 20250902) = .none := by decide

  -- 场景 3【反例 B】：最高法样本填最高检文号 → 不得同一结果
  let wrongDoc : InterpretiveAuthorization :=
    { scJudgment with procedure := { spcProc with documentNumber := "高检发释字〔2021〕1号" } }
  have : authorize supplementedPolicy wrongDoc 20250902 = .unauthorized .documentNumberMismatch := by decide

  -- 场景 4：最高检解释（文号与机关匹配）
  let sppBasis : AuthorityBasis :=
    { kind := .judicialInterpretation, sourceTitle := "检察司法解释"
      documentNumber := "高检发释字〔2021〕1号", effectiveDate := some 20210801 }
  let sppProc : ProcedureMarks :=
    { passedJudicialCommittee := true, publishedAsOfficialGazette := true
      documentNumber := "高检发释字〔2021〕1号", documentNumberIssuer := some supremeProcuratorateIdentity.expected,
      numberMatchesForm := true, formIsRecognized := true }
  let sppJudgment := verified sppBasis spp .procuratorateApplication sppProc
    { publishedOn := 20210626, effectiveOn := 20210801, filingDeadlineOn := 20210726, evidenceKnownOn := none } {}
  have : authorize supplementedPolicy sppJudgment 20260802 = .authorizedPendingFiling := by decide

  -- 场景 5：登记规范须登记程序适用域输入（合成授权；法定授权另核）
  let samrBasis : AuthorityBasis :=
    { kind := .adminNormative, sourceTitle := "经营主体登记提交材料规范（2026年版）附件2"
      documentNumber := "国市监注发〔2026〕5号", effectiveDate := some 20260501
      scopeNote := "市场监管登记程序" }
  let samrProc : ProcedureMarks :=
    { documentNumber := "国市监注发〔2026〕5号", documentNumberIssuer := some adminFixtureId,
      numberMatchesForm := true }
  let samrPub : PublicationRecord :=
    { publishedOn := 20260106, effectiveOn := 20260501, filingDeadlineOn := 20260205, evidenceKnownOn := none }
  let samrOK := verified samrBasis adminFixture .otherLawApplication samrProc samrPub
    { registrationProcedure := true }
  let samrNoScope := verified samrBasis adminFixture .otherLawApplication samrProc samrPub {}
  have : authorize competence samrOK 20260502 = .pendingVerification := by decide
  have : authorize supplementedPolicy samrOK 20260502 = .authorized := by decide
  have : authorize supplementedPolicy samrNoScope 20260502 = .pendingVerification := by decide
  have : effectOf samrNoScope (authorize supplementedPolicy samrNoScope 20260502) = .none := by decide

  -- 场景 6：指导性案例须类案事实 + 业务范围
  let guideBasis : AuthorityBasis :=
    { kind := .guidingCase, sourceTitle := "指导案例24号", documentNumber := "指导案例24号", effectiveDate := some 20140101 }
  let guideProc : ProcedureMarks :=
    { passedJudicialCommittee := true, publishedAsOfficialGazette := true
      documentNumber := "指导案例24号", documentNumberIssuer := some supremeCourtIdentity.expected
      numberMatchesForm := true }
  let guidePub : PublicationRecord :=
    { publishedOn := 20140101, effectiveOn := 20140101, filingDeadlineOn := 20140131, evidenceKnownOn := none }
  let guideOK := verified guideBasis spc .guidingPoint guideProc guidePub
    { verifiedClassCase := true, businessCovered := true }
  let guideNoScope := verified guideBasis spc .guidingPoint guideProc guidePub
    { verifiedClassCase := true, businessCovered := false }
  have : authorize competence guideOK 20150101 = .pendingVerification := by decide
  have : authorize supplementedPolicy guideOK 20150101 = .authorized := by decide
  have : effectOf guideOK (authorize supplementedPolicy guideOK 20150101) = .mandatoryReference := by decide
  have : authorize supplementedPolicy guideNoScope 20150101 = .pendingVerification := by decide
  have : bindingForConclusion supplementedPolicy guideOK 20150101 = false := by decide

  -- 场景 7【#239 组合入口】：劳动续签 Candidate 受授权结论约束
  let laborCandidate : Candidate Bool :=
    { id := "art14-renew", provisionId := "劳动合同法第14条第2款第3项"
      methods := [.systematic], basis := spcBasis, status := .activeAuthoritative
      applies := fun _ => True, holds := fun x => x }
  let authorizedLabor : AuthorizedCandidate Bool :=
    { authorization := scJudgment, candidate := laborCandidate }
  let draftLabor : AuthorizedCandidate Bool :=
    { authorization := draftCarrier, candidate := laborCandidate }
  have : effectOf scJudgment (authorize supplementedPolicy scJudgment 20250902) = .binding := by decide
  have : bindingForConclusion supplementedPolicy scJudgment 20250902 = true := by decide
  have : authorizedLabor.authorizedForConclusion supplementedPolicy 20250902 = true := by decide
  have : draftLabor.authorizedForConclusion supplementedPolicy 20250902 = false := by decide
  have candidateEligible : laborCandidate.eligibleAt 20250902 true := by
    simp [Candidate.eligibleAt, Candidate.isCurrent, CandidateStatus.inCurrentRuleSet,
          AuthorityBasis.activeOn, laborCandidate, spcBasis]

  have : authorizedLabor.eligibleAt supplementedPolicy 20250902 true := by
    constructor
    · rfl
    constructor
    · exact candidateEligible
    · change bindingForConclusion supplementedPolicy authorizedLabor.authorization 20250902 = true
      exact by decide

  -- 场景 7a【维护者反例】：核准依据绑定到被审查候选 —— 混配不同依据不得通过
  let mixedBasisCandidate : Candidate Bool :=
    { id := "art14-renew-mixed", provisionId := "劳动合同法第14条第2款第3项"
      methods := [.systematic]
      basis := { kind := .counterfactualOrDraft, sourceTitle := "另一标题的草案"
                 documentNumber := "草案〔2026〕1号", effectiveDate := some 20250101 }
      status := .activeAuthoritative
      applies := fun _ => True, holds := fun x => x }
  let mixedBasisLabor : AuthorizedCandidate Bool :=
    { authorization := scJudgment, candidate := mixedBasisCandidate }
  have : mixedBasisLabor.authorizedForConclusion supplementedPolicy 20250902 = false := by decide
  have : ¬ mixedBasisLabor.eligibleAt supplementedPolicy 20250902 true := by
    intro h
    have hne : mixedBasisLabor.candidate.basis ≠ mixedBasisLabor.authorization.basis := by decide
    exact hne h.1

  have : AuthorizedConclusionAt supplementedPolicy [authorizedLabor] 20250902 true True := by
    constructor
    · refine ⟨authorizedLabor, by simp, ?_, ?_⟩
      · change bindingForConclusion supplementedPolicy authorizedLabor.authorization 20250902 = true
        exact by decide
      · exact candidateEligible
    · intro ac hmem _ helig
      simp only [List.mem_singleton] at hmem
      subst hmem
      change (laborCandidate.holds true) ↔ True
      simp [laborCandidate]

  -- 场景 8：地方审判机关意见 → 无权
  let localBasis : AuthorityBasis :=
    { kind := .judicialInterpretation, sourceTitle := "某高院劳动争议指导意见", effectiveDate := some 20250101
      documentNumber := "法释〔2025〕1号" }
  let localJudgment := verified localBasis localCourt .trialApplication spcProc
    { publishedOn := 20250101, effectiveOn := 20250101, filingDeadlineOn := 20250131, evidenceKnownOn := none } {}
  have : authorize supplementedPolicy localJudgment 20250101 = .unauthorized .incompetentIssuer := by decide

  trivial
end CnLaw.AuthorityTests


/-! ## 合成解释冲突的组合入口回归
原有合成例与真实法律权限分开，不使用全国 Norm 或将合成结论视为法学解释。 -/

namespace CnLaw.AuthoritySyntheticFixtures
open CnLaw.Interpretation CnLaw.InterpretiveAuthority
-- Synthetic only: two expressly stipulated, equally admissible readings, with
-- distinct fixture source tags. Neither is asserted as an interpretation of Art. 59.
example : True := by
  let reading (tag : String) (threshold : Nat) : Candidate Nat :=
    { id := tag, provisionId := "fixture:threshold", methods := [.literal],
      basis := {kind := .doctrinalOpinion, sourceTitle := tag, effectiveDate := some 20200101,
                scopeNote := "synthetic only"}, status := .admissibleOpen,
      applies := fun _ => True, holds := fun seats => threshold ≤ seats }

  let loose := reading "synthetic-source-A" 1
  let strict := reading "synthetic-source-B" 2

  have diverge : loose.holds 1 ∧ ¬ strict.holds 1 := by
    simp [loose, strict, reading]
  have noConsensus (outcome : Prop) : ¬ ConclusionAt [loose, strict] 20201018 1 outcome := by
    intro h
    have a := h.2 loose (by simp) (by exact ⟨rfl, rfl, trivial⟩)
    have b := h.2 strict (by simp) (by exact ⟨rfl, rfl, trivial⟩)
    exact diverge.2 (b.mpr (a.mp diverge.1))

  -- Separate synthetic statute, not authority for constitutional representation quotas.
  let fixtureIssuerId : CnLaw.Organization.OrgId := ⟨"synthetic-interpretation-issuer"⟩
  let fixtureIssuer : IssuerRef := .organization fixtureIssuerId
  let fixturePolicy : CompetencePolicy := fun issuer matter =>
    if issuer == fixtureIssuer && matter == .statuteMeaning then .established else .undetermined
  let instrument : InterpretiveAuthorization :=
    { basis := {kind := .legislativeInterpretation, sourceTitle := "synthetic statute instrument",
                documentNumber := "fixture-A", effectiveDate := some 20201018}
      issuer := fixtureIssuer, matter := .statuteMeaning
      procedure := {publishedAsOfficialGazette := true, formIsRecognized := true, documentNumber := "fixture-A", documentNumberIssuer := some fixtureIssuerId, numberMatchesForm := true}
      publication := ⟨20201018, 20201018, 20201018, none⟩
      issuerVerified := .established, textVerified := .established, factsVerified := .established }

  let bindingChoices (proof : Option InterpretiveAuthorization) (day : Nat) : List String := Id.run do
    let some a := proof | return []
    let bound := {loose with basis := instrument.basis}
    return ([bound, strict].filter fun c =>
      (AuthorizedCandidate.mk a c).authorizedForConclusion fixturePolicy day).map Candidate.id

  have : bindingChoices (some instrument) 20201018 = [loose.id] := by decide
  have : bindingChoices none 20201018 = [] := by decide
  have : bindingChoices (some {instrument with issuerVerified := .undetermined}) 20201018 = [] := by decide
  have : bindingChoices (some instrument) 20201017 = [] := by decide

  let boundReading : AuthorizedCandidate Nat :=
    ⟨instrument, {loose with basis := instrument.basis}⟩
  let otherReading : AuthorizedCandidate Nat := ⟨instrument, strict⟩

  -- The authorized-conclusion API also checks eligibility in this case.
  have : AuthorizedConclusionAt fixturePolicy [boundReading, otherReading] 20201018 1 True := by
    constructor
    · exact ⟨boundReading, by simp, rfl, ⟨rfl, rfl, trivial⟩⟩
    · intro ac hmem hbinding _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact ⟨fun _ => trivial, fun _ => diverge.1⟩
      · contradiction


  trivial
end CnLaw.AuthoritySyntheticFixtures
