import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《生成式人工智能服务管理暂行办法》可执行语义模型

国家互联网信息办公室等七部门令第15号，2023年7月10日公布，2023年8月15日施行，共24条。
官方公开来源：https://www.gov.cn/zhengce/zhengceku/202307/content_6891752.htm

本模块依2023年8月15日施行文本，使用待登记法源键 `cac-genai-2023` 定位，
不伪造全国法律骨架编号或 `cn_` 标识。仅对可判定的规则结构建模：
第2条适用范围、第7条训练数据合法性、第8条数据标注、第9条提供者责任分流、
第10条服务说明与未成年人保护、第11条个人信息保护与查阅复制等请求、
第12条生成内容标识、第14条两类违法情形处置、第15条投诉举报机制、
第17条安全评估与算法备案、第21条法律责任衔接、第23条行政许可与外商投资。

政策倡导条款（第3、5、6条）及开放标准、机关分工、纯程序配置等未在本模块
制造确定规则；第1、4、13、16、18、19、20、22、24条未逐条建模。所有事实输入
使用 FactStatus 三值，未核定事实保留为 undetermined，不推定为合规或已违反。
本模块为正面规则核验，不主张发现立法缺陷；具体适用争议待法学复核。
-/
namespace CnLaw.Semantics.Economic.ArtificialIntelligence

open CnLaw CnLaw.Organization

/-! ## 共用三值逻辑辅助性质 -/

@[legal_auxiliary "三值逻辑否定的等式换算，供各条模型证明使用"]
theorem factStatus_not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值逻辑析取为肯定的充要条件，供责任与处置模型证明使用"]
theorem factStatus_or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-! ## 第2条：适用范围、特别规定与未向境内公众提供服务的排除 -/

@[legal_source] def art2p1 : LawSource.SourceText where
  provision := ⟨.pending "cac-genai-2023" "生成式人工智能服务管理暂行办法",
    "2023-08-15", ArticleId.ordinary 2, "1"⟩
  quotation := "利用生成式人工智能技术向中华人民共和国境内公众提供生成文本、图片、音频、视频等内容的服务（以下称生成式人工智能服务），适用本办法。"

@[legal_source] def art2p2 : LawSource.SourceText where
  provision := ⟨.pending "cac-genai-2023" "生成式人工智能服务管理暂行办法",
    "2023-08-15", ArticleId.ordinary 2, "2"⟩
  quotation := "国家对利用生成式人工智能服务从事新闻出版、影视制作、文艺创作等活动另有规定的，从其规定。"

@[legal_source] def art2p3 : LawSource.SourceText where
  provision := ⟨.pending "cac-genai-2023" "生成式人工智能服务管理暂行办法",
    "2023-08-15", ArticleId.ordinary 2, "3"⟩
  quotation := "行业组织、企业、教育和科研机构、公共文化机构、有关专业机构等研发、应用生成式人工智能技术，未向境内公众提供生成式人工智能服务的，不适用本办法的规定。"

@[legal_model] structure ScopeFacts where
  /-- 该活动利用生成式人工智能技术。 -/
  usesGenerativeAI : FactStatus
  /-- 向中华人民共和国境内公众提供生成文本、图片、音频、视频等内容的服务。 -/
  providesContentToDomesticPublic : FactStatus
  /-- 国家对该办法规定的新闻出版、影视制作、文艺创作等活动另有规定。 -/
  specialRulesApply : FactStatus
  /-- 主体属于第3款所列行业组织、企业、教育和科研机构等类别。 -/
  listedSubject : FactStatus
  /-- 该主体研发、应用生成式人工智能技术。 -/
  developsOrApplies : FactStatus

@[legal_model] structure ScopeAssessment where
  /-- 第1款规定的生成式人工智能服务范围成立。 -/
  inScope : FactStatus
  /-- 在范围内且国家另有规定，就该活动优先适用特别规定。 -/
  specialRulesGovern : FactStatus
  /-- 第3款明确排除的研发、应用但未向境内公众提供服务的活动。 -/
  excludedByPara3 : FactStatus

@[legal_model] def assessScope (f : ScopeFacts) : ScopeAssessment :=
  let inScope := f.usesGenerativeAI.and f.providesContentToDomesticPublic
  ⟨inScope, inScope.and f.specialRulesApply,
    (f.listedSubject.and f.developsOrApplies).and f.providesContentToDomesticPublic.not⟩

@[legal_model] def scopeModel : LegalModel (ScopeFacts → ScopeAssessment) :=
  LegalModel.mk
    { source := art2p1
      methods := [.literal, .systematic]
      supporting := [
        ⟨art2p2, .relatedProvision,
          "第2款在服务范围已成立时指引特别规定优先，不等同于第3款的不适用。"⟩,
        ⟨art2p3, .relatedProvision,
          "第3款仅排除研发、应用技术而未向境内公众提供生成式人工智能服务的活动。"⟩]
      conclusion := "第1款以利用生成式人工智能技术并向境内公众提供所列内容服务为适用范围；第2款仅在范围内就特定活动指引特别规定优先；第3款对未向境内公众提供服务的研发应用明确排除。"
      scopeNote := "不判断具体活动是否属于新闻出版、影视制作、文艺创作，也不判断其他法律是否另有规定；特别规定优先不等于整部办法不适用。"
      externalFacts := ["技术属性、服务对象地域与内容形式、主体类别、研发应用事实及特别规定是否存在。"] }
    assessScope

theorem scope_iff (f : ScopeFacts) :
    (assessScope f).inScope = .established ↔
      f.usesGenerativeAI = .established ∧ f.providesContentToDomesticPublic = .established := by
  simp [assessScope, FactStatus.and_eq_established_iff]

theorem specialRules_iff (f : ScopeFacts) :
    (assessScope f).specialRulesGovern = .established ↔
      f.usesGenerativeAI = .established ∧ f.providesContentToDomesticPublic = .established ∧
      f.specialRulesApply = .established := by
  simp [assessScope, FactStatus.and_eq_established_iff, and_assoc]

theorem excluded_iff (f : ScopeFacts) :
    (assessScope f).excludedByPara3 = .established ↔
      f.listedSubject = .established ∧ f.developsOrApplies = .established ∧
      f.providesContentToDomesticPublic = .negated := by
  simp [assessScope, FactStatus.and_eq_established_iff,
    factStatus_not_eq_established_iff, and_assoc]

theorem scope_service_undetermined (f : ScopeFacts)
    (h : f.providesContentToDomesticPublic = .undetermined) :
    (assessScope f).inScope ≠ .established ∧
    (assessScope f).specialRulesGovern ≠ .established := by
  constructor
  · intro hc
    have hs := (scope_iff f).mp hc
    rw [h] at hs
    simp at hs
  · intro hc
    have hs := (specialRules_iff f).mp hc
    rw [h] at hs
    simp at hs

theorem specialRules_preserve_scope (f : ScopeFacts)
    (h : (assessScope f).specialRulesGovern = .established) :
    (assessScope f).inScope = .established ∧
    (assessScope f).excludedByPara3 ≠ .established := by
  have hs := (specialRules_iff f).mp h
  have hin := (scope_iff f).mpr ⟨hs.1, hs.2.1⟩
  refine ⟨hin, ?_⟩
  intro hex
  have hpub := (scope_iff f).mp hin
  have hneg := ((excluded_iff f).mp hex).2.2
  rw [hpub.2] at hneg
  simp at hneg

/-! ## 第7条：训练数据处理活动的五项法定条件 -/

@[legal_source] def art7Lead : LawSource.SourceText where
  provision := ⟨.pending "cac-genai-2023" "生成式人工智能服务管理暂行办法",
    "2023-08-15", ArticleId.ordinary 7, "1"⟩
  quotation := "生成式人工智能服务提供者（以下称提供者）应当依法开展预训练、优化训练等训练数据处理活动，遵守以下规定："

@[legal_source] def art7Item1 : LawSource.SourceText where
  provision := ⟨.pending "cac-genai-2023" "生成式人工智能服务管理暂行办法",
    "2023-08-15", ArticleId.ordinary 7, "1.1"⟩
  quotation := "（一）使用具有合法来源的数据和基础模型；"

@[legal_source] def art7Item2 : LawSource.SourceText where
  provision := ⟨.pending "cac-genai-2023" "生成式人工智能服务管理暂行办法",
    "2023-08-15", ArticleId.ordinary 7, "1.2"⟩
  quotation := "（二）涉及知识产权的，不得侵害他人依法享有的知识产权；"

@[legal_source] def art7Item3 : LawSource.SourceText where
  provision := ⟨.pending "cac-genai-2023" "生成式人工智能服务管理暂行办法",
    "2023-08-15", ArticleId.ordinary 7, "1.3"⟩
  quotation := "（三）涉及个人信息的，应当取得个人同意或者符合法律、行政法规规定的其他情形；"

@[legal_source] def art7Item4 : LawSource.SourceText where
  provision := ⟨.pending "cac-genai-2023" "生成式人工智能服务管理暂行办法",
    "2023-08-15", ArticleId.ordinary 7, "1.4"⟩
  quotation := "（四）采取有效措施提高训练数据质量，增强训练数据的真实性、准确性、客观性、多样性；"

@[legal_source] def art7Item5 : LawSource.SourceText where
  provision := ⟨.pending "cac-genai-2023" "生成式人工智能服务管理暂行办法",
    "2023-08-15", ArticleId.ordinary 7, "1.5"⟩
  quotation := "（五）《中华人民共和国网络安全法》、《中华人民共和国数据安全法》、《中华人民共和国个人信息保护法》等法律、行政法规的其他有关规定和有关主管部门的相关监管要求。"

/-- 第7条五项条件各自是否满足。涉及知识产权/个人信息时，字段表示该项法定
条件已满足（不涉及或已按本项取得依据）；这不是跨法统一的“个人信息合法性”概念。 -/
@[legal_model] structure TrainingFacts where
  /-- 第（一）项：训练数据及基础模型具有合法来源。 -/
  legalDataSource : FactStatus
  /-- 第（二）项：涉及知识产权时不侵害他人依法享有的知识产权。 -/
  intellectualPropertyCleared : FactStatus
  /-- 第（三）项：涉及个人信息时取得个人同意或符合其他法定情形。 -/
  personalInformationBasis : FactStatus
  /-- 第（四）项：已采取有效措施提高训练数据质量。 -/
  qualityMeasures : FactStatus
  /-- 第（五）项：符合网络安全法、数据安全法、个人信息保护法等法律、
  行政法规其他有关规定和有关主管部门监管要求。 -/
  otherLegalRequirements : FactStatus

@[legal_model] def lawfulTraining (f : TrainingFacts) : FactStatus :=
  FactStatus.all [f.legalDataSource, f.intellectualPropertyCleared,
    f.personalInformationBasis, f.qualityMeasures, f.otherLegalRequirements]

@[legal_model] def trainingModel : LegalModel (TrainingFacts → FactStatus) :=
  LegalModel.mk
    { source := art7Lead
      methods := [.literal, .systematic]
      supporting := [
        ⟨art7Item1, .relatedProvision, "第（一）项要求数据与基础模型来源合法。"⟩,
        ⟨art7Item2, .relatedProvision, "第（二）项要求不侵害他人知识产权。"⟩,
        ⟨art7Item3, .relatedProvision, "第（三）项要求个人信息具备同意或其他法定情形。"⟩,
        ⟨art7Item4, .relatedProvision, "第（四）项要求采取有效措施提高训练数据质量。"⟩,
        ⟨art7Item5, .relatedProvision, "第（五）项转致其他法律、行政法规及主管部门监管要求。"⟩]
      conclusion := "五项并列条件均成立时，训练数据处理才满足本条列明要件；任一条件未核定或已否定均不能确认为合规。"
      scopeNote := "仅核对五项列明要件的合取；不判断技术措施是否充足、数据质量高低，也不把本项个人信息的“同意或其他法定情形”扩张为其他法域的一般标准。"
      assumptions := ["不涉及知识产权或个人信息时，对应条件视为已满足；由外部事实输入核定。"]
      externalFacts := ["数据与基础模型来源、知识产权状态、个人信息同意或其他法定情形、质量措施及主管部门要求。"] }
    lawfulTraining

@[legal_model] def trainingDecision (f : Option TrainingFacts) : FactStatus :=
  match f with
  | none => .undetermined
  | some facts => lawfulTraining facts

@[legal_model] def trainingDecisionModel : LegalModel (Option TrainingFacts → FactStatus) :=
  LegalModel.mk
    { source := art7Lead
      methods := [.literal]
      conclusion := "缺少完整训练处理事实记录时保留未定，不把记录缺失当作合规。"
      scopeNote := "同 trainingModel 的五项列明条件；只处理完整事实记录缺失的防御分支。"
      externalFacts := ["是否存在完整可核的训练处理事实记录。"] }
    trainingDecision

theorem lawfulTraining_iff (f : TrainingFacts) :
    lawfulTraining f = .established ↔
      f.legalDataSource = .established ∧ f.intellectualPropertyCleared = .established ∧
      f.personalInformationBasis = .established ∧ f.qualityMeasures = .established ∧
      f.otherLegalRequirements = .established := by
  simp [lawfulTraining, FactStatus.all, FactStatus.and_eq_established_iff]

theorem lawfulTraining_undetermined (f : TrainingFacts)
    (h : f.personalInformationBasis = .undetermined) :
    lawfulTraining f ≠ .established := by
  intro hc
  have hs := (lawfulTraining_iff f).mp hc
  rw [h] at hs
  simp at hs

theorem trainingDecision_none :
    trainingDecision none = .undetermined := rfl

theorem trainingDecision_some_iff (f : TrainingFacts) :
    trainingDecision (some f) = .established ↔
      f.legalDataSource = .established ∧ f.intellectualPropertyCleared = .established ∧
      f.personalInformationBasis = .established ∧ f.qualityMeasures = .established ∧
      f.otherLegalRequirements = .established :=
  lawfulTraining_iff f

/-! ## 第8条：数据标注的规则、质量评估与人员培训 -/

@[legal_source] def art8 : LawSource.SourceText where
  provision := ⟨.pending "cac-genai-2023" "生成式人工智能服务管理暂行办法",
    "2023-08-15", ArticleId.ordinary 8, "1"⟩
  quotation := "在生成式人工智能技术研发过程中进行数据标注的，提供者应当制定符合本办法要求的清晰、具体、可操作的标注规则；开展数据标注质量评估，抽样核验标注内容的准确性；对标注人员进行必要培训，提升尊法守法意识，监督指导标注人员规范开展标注工作。"

@[legal_model] structure AnnotationFacts where
  /-- 主体为第7条所称提供者。 -/
  isProvider : FactStatus
  /-- 在生成式人工智能技术研发过程中进行数据标注。 -/
  performsDataAnnotation : FactStatus

@[legal_model] structure AnnotationDuties where
  /-- 制定清晰、具体、可操作的标注规则。 -/
  clearOperableRules : FactStatus
  /-- 开展标注质量评估并抽样核验标注内容准确性。 -/
  qualityAssessmentAndSampling : FactStatus
  /-- 对标注人员进行必要培训并监督指导规范标注。 -/
  trainAndSuperviseAnnotators : FactStatus

@[legal_model] def annotationDuties (f : AnnotationFacts) : AnnotationDuties :=
  let triggered := f.isProvider.and f.performsDataAnnotation
  ⟨triggered, triggered, triggered⟩

@[legal_model] def annotationModel : LegalModel (AnnotationFacts → AnnotationDuties) :=
  LegalModel.mk
    { source := art8
      methods := [.literal]
      conclusion := "提供者在研发中进行数据标注时，同时触发标注规则制定、质量评估抽样与人员培训监督三项义务。"
      scopeNote := "仅判断三项义务是否触发；规则内容是否清晰可操作、培训是否必要、抽样是否准确由外部核定。"
      externalFacts := ["提供者身份、研发中的数据标注活动、规则内容、质量评估与培训监督记录。"] }
    annotationDuties

theorem annotationDuties_iff (f : AnnotationFacts) :
    ((annotationDuties f).clearOperableRules = .established ↔
      f.isProvider = .established ∧ f.performsDataAnnotation = .established) ∧
    ((annotationDuties f).qualityAssessmentAndSampling = .established ↔
      f.isProvider = .established ∧ f.performsDataAnnotation = .established) ∧
    ((annotationDuties f).trainAndSuperviseAnnotators = .established ↔
      f.isProvider = .established ∧ f.performsDataAnnotation = .established) := by
  simp [annotationDuties, FactStatus.and_eq_established_iff]

/-! ## 第9条：内容生产者责任、个人信息处理者责任与服务协议 -/

@[legal_source] def art9p1 : LawSource.SourceText where
  provision := ⟨.pending "cac-genai-2023" "生成式人工智能服务管理暂行办法",
    "2023-08-15", ArticleId.ordinary 9, "1"⟩
  quotation := "提供者应当依法承担网络信息内容生产者责任，履行网络信息安全义务。涉及个人信息的，依法承担个人信息处理者责任，履行个人信息保护义务。"

@[legal_source] def art9p2 : LawSource.SourceText where
  provision := ⟨.pending "cac-genai-2023" "生成式人工智能服务管理暂行办法",
    "2023-08-15", ArticleId.ordinary 9, "2"⟩
  quotation := "提供者应当与注册其服务的生成式人工智能服务使用者（以下称使用者）签订服务协议，明确双方权利义务。"

@[legal_model] structure ProviderDutiesFacts where
  /-- 主体为该办法所称提供者。 -/
  isProvider : FactStatus
  /-- 服务涉及个人信息。 -/
  involvesPersonalInformation : FactStatus
  /-- 存在注册其服务的使用者。 -/
  hasRegisteredUsers : FactStatus

@[legal_model] structure ProviderDuties where
  /-- 承担网络信息内容生产者责任。 -/
  contentProducerResponsibility : FactStatus
  /-- 履行网络信息安全义务。 -/
  networkInformationSecurityDuty : FactStatus
  /-- 就涉及个人信息的服务承担个人信息处理者责任并履行保护义务。 -/
  personalInformationProcessorResponsibility : FactStatus
  /-- 与注册其服务的使用者签订服务协议。 -/
  serviceAgreementDuty : FactStatus

@[legal_model] def providerDuties (f : ProviderDutiesFacts) : ProviderDuties :=
  ⟨f.isProvider, f.isProvider,
    f.isProvider.and f.involvesPersonalInformation,
    f.isProvider.and f.hasRegisteredUsers⟩

@[legal_model] def providerDutiesModel : LegalModel (ProviderDutiesFacts → ProviderDuties) :=
  LegalModel.mk
    { source := art9p1
      methods := [.literal, .systematic]
      supporting := [
        ⟨art9p2, .relatedProvision,
          "第2款对注册使用者另设服务协议义务，独立于第1款的两类责任分流。"⟩]
      conclusion := "提供者承担网络信息内容生产者责任和网络信息安全义务；仅涉及个人信息时另承担个人信息处理者责任；存在注册使用者时须签订服务协议。"
      scopeNote := "仅判断责任与协议义务的触发，不判断具体责任内容、协议条款是否完备或实际签约行为。"
      externalFacts := ["提供者身份、服务是否涉及个人信息、是否存在注册使用者。"] }
    providerDuties

theorem providerDuties_iff (f : ProviderDutiesFacts) :
    ((providerDuties f).contentProducerResponsibility = .established ↔
      f.isProvider = .established) ∧
    ((providerDuties f).networkInformationSecurityDuty = .established ↔
      f.isProvider = .established) ∧
    ((providerDuties f).personalInformationProcessorResponsibility = .established ↔
      f.isProvider = .established ∧ f.involvesPersonalInformation = .established) ∧
    ((providerDuties f).serviceAgreementDuty = .established ↔
      f.isProvider = .established ∧ f.hasRegisteredUsers = .established) := by
  simp [providerDuties, FactStatus.and_eq_established_iff]

/-! ## 第10条：服务适用人群、场合、用途公开与未成年人保护 -/

@[legal_source] def art10 : LawSource.SourceText where
  provision := ⟨.pending "cac-genai-2023" "生成式人工智能服务管理暂行办法",
    "2023-08-15", ArticleId.ordinary 10, "1"⟩
  quotation := "提供者应当明确并公开其服务的适用人群、场合、用途，指导使用者科学理性认识和依法使用生成式人工智能技术，采取有效措施防范未成年人用户过度依赖或者沉迷生成式人工智能服务。"

@[legal_model] structure DisclosureFacts where
  /-- 主体为该办法所称提供者。 -/
  isProvider : FactStatus

@[legal_model] structure DisclosureDuties where
  /-- 明确并公开适用人群、场合、用途。 -/
  discloseScopeAndPurpose : FactStatus
  /-- 指导使用者科学理性认识和依法使用。 -/
  guideRationalUse : FactStatus
  /-- 采取有效措施防范未成年人用户过度依赖或沉迷。 -/
  preventMinorAddiction : FactStatus

@[legal_model] def disclosureDuties (f : DisclosureFacts) : DisclosureDuties :=
  ⟨f.isProvider, f.isProvider, f.isProvider⟩

@[legal_model] def disclosureModel : LegalModel (DisclosureFacts → DisclosureDuties) :=
  LegalModel.mk
    { source := art10
      methods := [.literal]
      conclusion := "提供者同时触发公开服务适用范围、指导理性使用与防范未成年人沉迷三项义务。"
      scopeNote := "不判断“明确并公开”“科学理性”“有效措施”的实质充分性，也不推定存在特定年龄用户。"
      externalFacts := ["提供者身份及公开说明、使用指导与未成年人保护措施的实际内容。"] }
    disclosureDuties

theorem disclosureDuties_iff (f : DisclosureFacts) :
    ((disclosureDuties f).discloseScopeAndPurpose = .established ↔
      f.isProvider = .established) ∧
    ((disclosureDuties f).guideRationalUse = .established ↔
      f.isProvider = .established) ∧
    ((disclosureDuties f).preventMinorAddiction = .established ↔
      f.isProvider = .established) := by
  simp [disclosureDuties]

/-! ## 第11条：输入信息和使用记录保护及个人请求处理 -/

@[legal_source] def art11p1 : LawSource.SourceText where
  provision := ⟨.pending "cac-genai-2023" "生成式人工智能服务管理暂行办法",
    "2023-08-15", ArticleId.ordinary 11, "1"⟩
  quotation := "提供者对使用者的输入信息和使用记录应当依法履行保护义务，不得收集非必要个人信息，不得非法留存能够识别使用者身份的输入信息和使用记录，不得非法向他人提供使用者的输入信息和使用记录。"

@[legal_source] def art11p2 : LawSource.SourceText where
  provision := ⟨.pending "cac-genai-2023" "生成式人工智能服务管理暂行办法",
    "2023-08-15", ArticleId.ordinary 11, "2"⟩
  quotation := "提供者应当依法及时受理和处理个人关于查阅、复制、更正、补充、删除其个人信息等的请求。"

@[legal_model] structure PersonalInfoFacts where
  /-- 主体为该办法所称提供者。 -/
  isProvider : FactStatus
  /-- 存在收集非必要个人信息的事实。 -/
  collectsUnnecessaryPersonalInformation : FactStatus
  /-- 存在非法留存可识别使用者身份的输入信息和使用记录的事实。 -/
  unlawfullyRetainsIdentifyingInformation : FactStatus
  /-- 存在非法向他人提供使用者输入信息和使用记录的事实。 -/
  unlawfullyProvidesIdentifyingInformation : FactStatus
  /-- 收到个人提出的查阅、复制、更正、补充、删除等请求。 -/
  requestReceived : FactStatus

@[legal_model] structure PersonalInfoStatus where
  /-- 未收集非必要个人信息的限制得到满足。 -/
  collectionRestrictionMet : FactStatus
  /-- 未非法留存可识别身份信息的限制得到满足。 -/
  retentionRestrictionMet : FactStatus
  /-- 未非法向他人提供信息的限制得到满足。 -/
  provisionRestrictionMet : FactStatus
  /-- 对所列个人请求的受理处理义务已触发。 -/
  requestHandlingDuty : FactStatus

@[legal_model] def personalInfoStatus (f : PersonalInfoFacts) : PersonalInfoStatus :=
  let p := f.isProvider
  ⟨p.and f.collectsUnnecessaryPersonalInformation.not,
   p.and f.unlawfullyRetainsIdentifyingInformation.not,
   p.and f.unlawfullyProvidesIdentifyingInformation.not,
   p.and f.requestReceived⟩

/-- 第11条第2款明列的五类个人请求，属于非动作型法定事项类别。 -/
@[legal_model, legal_non_action] inductive PersonalInfoRequestKind where
  | access
  | copy
  | correct
  | supplement
  | delete
  deriving DecidableEq, Repr

@[legal_model] def coveredRequestKinds : List PersonalInfoRequestKind :=
  [.access, .copy, .correct, .supplement, .delete]

@[legal_model] def coveredRequestKindsModel : LegalModel (List PersonalInfoRequestKind) :=
  LegalModel.mk
    { source := art11p2
      methods := [.literal]
      conclusion := "第2款明列查阅、复制、更正、补充、删除五类个人请求。"
      scopeNote := "仅登记五项明列词项；“等”不在此处擅自扩张为无边界请求类型，其他请求另按原文及适用解释处理。"
      externalFacts := ["个人实际提出请求的类型及是否属于所列五类之一。"] }
    coveredRequestKinds

@[legal_model] def coveredRequestKindsMapping :
    LegalModel.EnumerationMapping coveredRequestKindsModel :=
  { entries := [("查阅", [.access]), ("复制", [.copy]), ("更正", [.correct]),
      ("补充", [.supplement]), ("删除", [.delete])] }

@[legal_model] def personalInfoModel : LegalModel (PersonalInfoFacts → PersonalInfoStatus) :=
  LegalModel.mk
    { source := art11p1
      methods := [.literal, .systematic]
      supporting := [
        ⟨art11p2, .relatedProvision,
          "第2款另设对个人查阅、复制、更正、补充、删除等请求的及时受理处理义务。"⟩]
      conclusion := "提供者仅在未收集非必要个人信息、未非法留存且未非法提供时可确认三项限制满足；收到受列请求时触发第2款受理处理义务。"
      scopeNote := "不判断“必要”“非法”“及时”的实质标准；不推定已实际处理请求或已履行保护义务。"
      externalFacts := ["提供者身份、个人信息收集必要性、留存与对外提供的合法性、请求收悉事实。"] }
    personalInfoStatus

theorem personalInfoStatus_iff (f : PersonalInfoFacts) :
    ((personalInfoStatus f).collectionRestrictionMet = .established ↔
      f.isProvider = .established ∧
      f.collectsUnnecessaryPersonalInformation = .negated) ∧
    ((personalInfoStatus f).retentionRestrictionMet = .established ↔
      f.isProvider = .established ∧
      f.unlawfullyRetainsIdentifyingInformation = .negated) ∧
    ((personalInfoStatus f).provisionRestrictionMet = .established ↔
      f.isProvider = .established ∧
      f.unlawfullyProvidesIdentifyingInformation = .negated) ∧
    ((personalInfoStatus f).requestHandlingDuty = .established ↔
      f.isProvider = .established ∧ f.requestReceived = .established) := by
  simp [personalInfoStatus, FactStatus.and_eq_established_iff,
    factStatus_not_eq_established_iff]

theorem coveredRequestKinds_complete (k : PersonalInfoRequestKind) :
    k ∈ coveredRequestKindsModel.expected := by
  cases k <;> decide

theorem requestHandling_iff (f : PersonalInfoFacts) :
    (personalInfoStatus f).requestHandlingDuty = .established ↔
      f.isProvider = .established ∧ f.requestReceived = .established := by
  exact ((personalInfoStatus_iff f).2.2.2)

/-! ## 第12条：图片、视频等生成内容的标识义务 -/

@[legal_source] def art12 : LawSource.SourceText where
  provision := ⟨.pending "cac-genai-2023" "生成式人工智能服务管理暂行办法",
    "2023-08-15", ArticleId.ordinary 12, "1"⟩
  quotation := "提供者应当按照《互联网信息服务深度合成管理规定》对图片、视频等生成内容进行标识。"

@[legal_model] structure LabelingFacts where
  /-- 主体为该办法所称提供者。 -/
  isProvider : FactStatus
  /-- 相关生成内容属于第12条及深度合成规定要求标识的范围（图片、视频等）。 -/
  hasContentRequiringLabel : FactStatus

@[legal_model] def labelingDuty (f : LabelingFacts) : FactStatus :=
  f.isProvider.and f.hasContentRequiringLabel

@[legal_model] def labelingModel : LegalModel (LabelingFacts → FactStatus) :=
  LegalModel.mk
    { source := art12
      methods := [.literal, .systematic]
      conclusion := "提供者对属于深度合成规定标识范围的图片、视频等生成内容负有标识义务。"
      scopeNote := "仅判断本条标识义务触发；具体标识方式、位置及“等”内容范围转致《互联网信息服务深度合成管理规定》，本模块不复制其规则。"
      externalFacts := ["提供者身份及生成内容是否落入标识范围。"] }
    labelingDuty

theorem labelingDuty_iff (f : LabelingFacts) :
    labelingDuty f = .established ↔
      f.isProvider = .established ∧ f.hasContentRequiringLabel = .established := by
  simp [labelingDuty, FactStatus.and_eq_established_iff]

/-! ## 第14条：违法内容与使用者违法活动的两条处置链 -/

@[legal_source] def art14p1 : LawSource.SourceText where
  provision := ⟨.pending "cac-genai-2023" "生成式人工智能服务管理暂行办法",
    "2023-08-15", ArticleId.ordinary 14, "1"⟩
  quotation := "提供者发现违法内容的，应当及时采取停止生成、停止传输、消除等处置措施，采取模型优化训练等措施进行整改，并向有关主管部门报告。"

@[legal_source] def art14p2 : LawSource.SourceText where
  provision := ⟨.pending "cac-genai-2023" "生成式人工智能服务管理暂行办法",
    "2023-08-15", ArticleId.ordinary 14, "2"⟩
  quotation := "提供者发现使用者利用生成式人工智能服务从事违法活动的，应当依法依约采取警示、限制功能、暂停或者终止向其提供服务等处置措施，保存有关记录，并向有关主管部门报告。"

@[legal_model] structure EnforcementFacts where
  /-- 主体为该办法所称提供者。 -/
  isProvider : FactStatus
  /-- 发现违法内容。 -/
  discoversIllegalContent : FactStatus
  /-- 发现使用者利用服务从事违法活动。 -/
  discoversUserIllegalActivity : FactStatus

@[legal_model] structure ContentResponse where
  /-- 停止生成违法内容。 -/
  stopGeneration : FactStatus
  /-- 停止传输违法内容。 -/
  stopTransmission : FactStatus
  /-- 消除违法内容。 -/
  eliminateContent : FactStatus
  /-- 采取模型优化训练等措施整改。 -/
  rectifyByModelOptimization : FactStatus
  /-- 向有关主管部门报告。 -/
  reportToAuthority : FactStatus

@[legal_model] structure UserResponse where
  /-- 依法依约采取警示、限制功能、暂停或者终止服务等适当处置措施的义务。 -/
  dispositionMeasuresDuty : FactStatus
  /-- 保存有关记录。 -/
  preserveRecords : FactStatus
  /-- 向有关主管部门报告。 -/
  reportToAuthority : FactStatus

@[legal_model] def contentResponse (f : EnforcementFacts) : ContentResponse :=
  let triggered := f.isProvider.and f.discoversIllegalContent
  ⟨triggered, triggered, triggered, triggered, triggered⟩

@[legal_model] def userResponse (f : EnforcementFacts) : UserResponse :=
  let triggered := f.isProvider.and f.discoversUserIllegalActivity
  ⟨triggered, triggered, triggered⟩

@[legal_model] def contentResponseModel : LegalModel (EnforcementFacts → ContentResponse) :=
  LegalModel.mk
    { source := art14p1
      methods := [.literal]
      conclusion := "发现违法内容时，提供者同时触发停止生成、停止传输、消除等处置、模型优化整改与向主管部门报告义务。"
      scopeNote := "仅核对第1款列明义务的触发；“等处置措施”不排斥依法采取其他必要措施，实际及时性与整改充分性另核。"
      externalFacts := ["提供者身份、违法内容的发现及实际处置、整改和报告事实。"] }
    contentResponse

@[legal_model] def userResponseModel : LegalModel (EnforcementFacts → UserResponse) :=
  LegalModel.mk
    { source := art14p2
      methods := [.literal, .systematic]
      conclusion := "发现使用者利用服务从事违法活动时，触发依法依约采取处置措施、保存记录与报告义务。"
      scopeNote := "“警示、限制功能、暂停或者终止”等措施的选择与梯度由法律和协议决定，模型只判断处置义务已触发，不强制同时采取全部措施；报告义务独立于第1款。"
      externalFacts := ["提供者身份、使用者违法活动的发现、依法依约采取的具体措施、记录保存与报告事实。"] }
    userResponse

theorem contentResponse_iff (f : EnforcementFacts) :
    (contentResponse f).stopGeneration = .established ↔
      f.isProvider = .established ∧ f.discoversIllegalContent = .established := by
  simp [contentResponse, FactStatus.and_eq_established_iff]

theorem contentResponse_spec (f : EnforcementFacts) :
    ((contentResponse f).stopGeneration =
      f.isProvider.and f.discoversIllegalContent) ∧
    ((contentResponse f).stopTransmission =
      f.isProvider.and f.discoversIllegalContent) ∧
    ((contentResponse f).eliminateContent =
      f.isProvider.and f.discoversIllegalContent) ∧
    ((contentResponse f).rectifyByModelOptimization =
      f.isProvider.and f.discoversIllegalContent) ∧
    ((contentResponse f).reportToAuthority =
      f.isProvider.and f.discoversIllegalContent) := by
  simp [contentResponse]

theorem userResponse_iff (f : EnforcementFacts) :
    (userResponse f).dispositionMeasuresDuty = .established ↔
      f.isProvider = .established ∧ f.discoversUserIllegalActivity = .established := by
  simp [userResponse, FactStatus.and_eq_established_iff]

theorem userResponse_spec (f : EnforcementFacts) :
    ((userResponse f).dispositionMeasuresDuty =
      f.isProvider.and f.discoversUserIllegalActivity) ∧
    ((userResponse f).preserveRecords =
      f.isProvider.and f.discoversUserIllegalActivity) ∧
    ((userResponse f).reportToAuthority =
      f.isProvider.and f.discoversUserIllegalActivity) := by
  simp [userResponse]

theorem art14_triggers_independent (f : EnforcementFacts)
    (hp : f.isProvider = .established)
    (hc : f.discoversIllegalContent = .established)
    (hu : f.discoversUserIllegalActivity = .negated) :
    (contentResponse f).stopGeneration = .established ∧
    (userResponse f).dispositionMeasuresDuty = .negated := by
  constructor
  · exact (contentResponse_iff f).mpr ⟨hp, hc⟩
  · simp [userResponse, hp, hu, FactStatus.and]

/-! ## 第15条：投诉、举报机制与处理反馈 -/

@[legal_source] def art15 : LawSource.SourceText where
  provision := ⟨.pending "cac-genai-2023" "生成式人工智能服务管理暂行办法",
    "2023-08-15", ArticleId.ordinary 15, "1"⟩
  quotation := "提供者应当建立健全投诉、举报机制，设置便捷的投诉、举报入口，公布处理流程和反馈时限，及时受理、处理公众投诉举报并反馈处理结果。"

@[legal_model] structure ComplaintFacts where
  /-- 主体为该办法所称提供者。 -/
  isProvider : FactStatus
  /-- 收到公众投诉、举报。 -/
  complaintReceived : FactStatus

@[legal_model] structure ComplaintDuties where
  /-- 建立健全投诉、举报机制。 -/
  establishMechanism : FactStatus
  /-- 设置便捷入口。 -/
  convenientEntry : FactStatus
  /-- 公布处理流程和反馈时限。 -/
  publishProcessAndTimeline : FactStatus
  /-- 及时受理、处理并反馈处理结果。 -/
  timelyHandleAndFeedback : FactStatus

@[legal_model] def complaintDuties (f : ComplaintFacts) : ComplaintDuties :=
  let p := f.isProvider
  ⟨p, p, p, p.and f.complaintReceived⟩

@[legal_model] def complaintModel : LegalModel (ComplaintFacts → ComplaintDuties) :=
  LegalModel.mk
    { source := art15
      methods := [.literal]
      conclusion := "提供者须建立机制、设置便捷入口并公布流程时限；收到投诉举报时触发及时受理处理与反馈义务。"
      scopeNote := "不判断入口是否“便捷”、流程时限是否合理或实际反馈是否及时；制度义务与个案处理义务分开。"
      externalFacts := ["提供者身份、机制与入口设置、流程时限公布、投诉举报收悉及实际处理反馈事实。"] }
    complaintDuties

theorem complaintDuties_iff (f : ComplaintFacts) :
    ((complaintDuties f).establishMechanism = .established ↔
      f.isProvider = .established) ∧
    ((complaintDuties f).convenientEntry = .established ↔
      f.isProvider = .established) ∧
    ((complaintDuties f).publishProcessAndTimeline = .established ↔
      f.isProvider = .established) ∧
    ((complaintDuties f).timelyHandleAndFeedback = .established ↔
      f.isProvider = .established ∧ f.complaintReceived = .established) := by
  simp [complaintDuties, FactStatus.and_eq_established_iff]

/-! ## 第17条：安全评估、算法备案及变更注销 -/

@[legal_source] def art17 : LawSource.SourceText where
  provision := ⟨.pending "cac-genai-2023" "生成式人工智能服务管理暂行办法",
    "2023-08-15", ArticleId.ordinary 17, "1"⟩
  quotation := "提供具有舆论属性或者社会动员能力的生成式人工智能服务的，应当按照国家有关规定开展安全评估，并按照《互联网信息服务算法推荐管理规定》履行算法备案和变更、注销备案手续。"

@[legal_model] structure FilingFacts where
  /-- 主体为该办法所称提供者。 -/
  isProvider : FactStatus
  /-- 所提供的生成式人工智能服务具有舆论属性或者社会动员能力。 -/
  publicOpinionOrMobilization : FactStatus
  /-- 发生需要办理变更或注销算法备案的情形。 -/
  requiresFilingChangeOrCancellation : FactStatus

@[legal_model] structure FilingDuties where
  /-- 按国家有关规定开展安全评估。 -/
  securityAssessmentDuty : FactStatus
  /-- 履行算法备案手续。 -/
  algorithmFilingDuty : FactStatus
  /-- 履行算法备案变更或注销手续。 -/
  filingChangeOrCancellationDuty : FactStatus

@[legal_model] def filingDuties (f : FilingFacts) : FilingDuties :=
  let triggered := f.isProvider.and f.publicOpinionOrMobilization
  ⟨triggered, triggered, triggered.and f.requiresFilingChangeOrCancellation⟩

@[legal_model] def filingModel : LegalModel (FilingFacts → FilingDuties) :=
  LegalModel.mk
    { source := art17
      methods := [.literal, .systematic]
      conclusion := "具有舆论属性或社会动员能力的服务同时触发安全评估与算法备案；发生变更、注销情形时另触发相应备案手续。"
      scopeNote := "不判断舆论属性或社会动员能力的认定，也不复制《互联网信息服务算法推荐管理规定》的备案材料和程序；变更、注销以相应情形发生为前提。"
      externalFacts := ["提供者身份、舆论属性或社会动员能力、需变更或注销备案的事件。"] }
    filingDuties

theorem filingDuties_iff (f : FilingFacts) :
    ((filingDuties f).securityAssessmentDuty = .established ↔
      f.isProvider = .established ∧ f.publicOpinionOrMobilization = .established) ∧
    ((filingDuties f).algorithmFilingDuty = .established ↔
      f.isProvider = .established ∧ f.publicOpinionOrMobilization = .established) ∧
    ((filingDuties f).filingChangeOrCancellationDuty = .established ↔
      f.isProvider = .established ∧ f.publicOpinionOrMobilization = .established ∧
      f.requiresFilingChangeOrCancellation = .established) := by
  simp [filingDuties, FactStatus.and_eq_established_iff, and_assoc]

/-! ## 第21条：转致上位法优先、无规定兜底与治安刑事责任分立 -/

@[legal_source] def art21p1 : LawSource.SourceText where
  provision := ⟨.pending "cac-genai-2023" "生成式人工智能服务管理暂行办法",
    "2023-08-15", ArticleId.ordinary 21, "1"⟩
  quotation := "提供者违反本办法规定的，由有关主管部门依照《中华人民共和国网络安全法》、《中华人民共和国数据安全法》、《中华人民共和国个人信息保护法》、《中华人民共和国科学技术进步法》等法律、行政法规的规定予以处罚；法律、行政法规没有规定的，由有关主管部门依据职责予以警告、通报批评，责令限期改正；拒不改正或者情节严重的，责令暂停提供相关服务。"

@[legal_source] def art21p2 : LawSource.SourceText where
  provision := ⟨.pending "cac-genai-2023" "生成式人工智能服务管理暂行办法",
    "2023-08-15", ArticleId.ordinary 21, "2"⟩
  quotation := "构成违反治安管理行为的，依法给予治安管理处罚；构成犯罪的，依法追究刑事责任。"

@[legal_model] structure LiabilityFacts where
  /-- 提供者违反本办法规定。 -/
  violatesThisMeasure : FactStatus
  /-- 法律、行政法规对相关处罚已有规定。 -/
  upperLawProvidesPenalty : FactStatus
  /-- 拒不改正。 -/
  refusesCorrection : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  /-- 构成违反治安管理行为。 -/
  publicSecurityViolation : FactStatus
  /-- 构成犯罪。 -/
  constitutesCrime : FactStatus

@[legal_model] structure LiabilityResponse where
  /-- 依照上位法律、行政法规处罚的转致路径。 -/
  upperLawReferral : FactStatus
  /-- 上位法无规定时的警告、通报批评、责令限期改正兜底路径。 -/
  fallbackWarningAndCorrection : FactStatus
  /-- 兜底路径中拒不改正或情节严重时的暂停服务处置。 -/
  suspensionOrder : FactStatus
  /-- 治安管理处罚路径。 -/
  publicSecurityPunishment : FactStatus
  /-- 刑事责任路径。 -/
  criminalLiability : FactStatus

@[legal_model] def liabilityResponse (f : LiabilityFacts) : LiabilityResponse :=
  let violation := f.violatesThisMeasure
  let referral := violation.and f.upperLawProvidesPenalty
  let fallback := violation.and f.upperLawProvidesPenalty.not
  let suspension := fallback.and (f.refusesCorrection.or f.seriousCircumstances)
  ⟨referral, fallback, suspension,
    violation.and f.publicSecurityViolation,
    violation.and f.constitutesCrime⟩

@[legal_model] def liabilityModel : LegalModel (LiabilityFacts → LiabilityResponse) :=
  LegalModel.mk
    { source := art21p1
      methods := [.literal, .systematic]
      supporting := [
        ⟨art21p2, .relatedProvision,
          "第2款另设治安管理处罚与刑事责任，不并入第1款行政处罚路径。"⟩]
      conclusion := "违反本办法时先按上位法律、行政法规处罚；只有上位法没有规定才进入警告、通报批评、责令限期改正的兜底路径，拒不改正或情节严重才暂停服务；治安与刑事责任独立判断。"
      scopeNote := "仅核对两条行政处罚路径的互斥与触发条件；“法律、行政法规没有规定”“情节严重”及具体处罚幅度由外部核定，不主张实际处罚必然作出。"
      externalFacts := ["违反本办法的事实、上位法律行政法规是否有处罚规定、拒不改正或情节严重、治安违法与犯罪构成。"] }
    liabilityResponse

theorem liabilityResponse_iff (f : LiabilityFacts) :
    ((liabilityResponse f).upperLawReferral = .established ↔
      f.violatesThisMeasure = .established ∧ f.upperLawProvidesPenalty = .established) ∧
    ((liabilityResponse f).fallbackWarningAndCorrection = .established ↔
      f.violatesThisMeasure = .established ∧ f.upperLawProvidesPenalty = .negated) ∧
    ((liabilityResponse f).suspensionOrder = .established ↔
      f.violatesThisMeasure = .established ∧ f.upperLawProvidesPenalty = .negated ∧
      (f.refusesCorrection = .established ∨ f.seriousCircumstances = .established)) ∧
    ((liabilityResponse f).publicSecurityPunishment = .established ↔
      f.violatesThisMeasure = .established ∧ f.publicSecurityViolation = .established) ∧
    ((liabilityResponse f).criminalLiability = .established ↔
      f.violatesThisMeasure = .established ∧ f.constitutesCrime = .established) := by
  simp [liabilityResponse, FactStatus.and_eq_established_iff,
    factStatus_or_eq_established_iff, factStatus_not_eq_established_iff, and_assoc]

theorem referral_fallback_exclusive (f : LiabilityFacts) :
    ¬((liabilityResponse f).upperLawReferral = .established ∧
      (liabilityResponse f).fallbackWarningAndCorrection = .established) := by
  rcases liabilityResponse_iff f with ⟨hUp, hFb, _, _, _⟩
  intro h
  have up := hUp.mp h.1
  have fb := hFb.mp h.2
  rw [up.2] at fb
  simp at fb

theorem suspension_requires_fallback (f : LiabilityFacts)
    (h : (liabilityResponse f).suspensionOrder = .established) :
    (liabilityResponse f).fallbackWarningAndCorrection = .established ∧
    (f.refusesCorrection = .established ∨ f.seriousCircumstances = .established) := by
  rcases liabilityResponse_iff f with ⟨_, hFb, hSusp, _, _⟩
  have hs := hSusp.mp h
  exact ⟨hFb.mpr ⟨hs.1, hs.2.1⟩, hs.2.2⟩

theorem criminal_independent_of_administrative (f : LiabilityFacts) (upper : FactStatus) :
    (liabilityResponse { f with upperLawProvidesPenalty := upper }).criminalLiability =
      (liabilityResponse f).criminalLiability := rfl

theorem publicSecurity_independent_of_administrative (f : LiabilityFacts) (upper : FactStatus) :
    (liabilityResponse { f with upperLawProvidesPenalty := upper }).publicSecurityPunishment =
      (liabilityResponse f).publicSecurityPunishment := rfl

/-! ## 第23条：行政许可前置与外商投资合规 -/

@[legal_source] def art23p1 : LawSource.SourceText where
  provision := ⟨.pending "cac-genai-2023" "生成式人工智能服务管理暂行办法",
    "2023-08-15", ArticleId.ordinary 23, "1"⟩
  quotation := "法律、行政法规规定提供生成式人工智能服务应当取得相关行政许可的，提供者应当依法取得许可。"

@[legal_source] def art23p2 : LawSource.SourceText where
  provision := ⟨.pending "cac-genai-2023" "生成式人工智能服务管理暂行办法",
    "2023-08-15", ArticleId.ordinary 23, "2"⟩
  quotation := "外商投资生成式人工智能服务，应当符合外商投资相关法律、行政法规的规定。"

@[legal_model] structure LicensingFacts where
  /-- 主体为该办法所称提供者。 -/
  isProvider : FactStatus
  /-- 法律、行政法规规定提供生成式人工智能服务应取得相关行政许可。 -/
  requiresAdministrativeLicense : FactStatus
  /-- 已依法取得该相关行政许可。 -/
  licenseHeld : FactStatus
  /-- 属于外商投资生成式人工智能服务。 -/
  foreignInvested : FactStatus
  /-- 符合外商投资相关法律、行政法规的规定。 -/
  foreignInvestmentCompliant : FactStatus

@[legal_model] structure LicensingStatus where
  /-- 第1款行政许可义务已触发。 -/
  licenseObligation : FactStatus
  /-- 应取得许可而未取得（违反行政许可前置要求）。 -/
  licenseBreach : FactStatus
  /-- 第2款外商投资合规义务已触发。 -/
  foreignInvestmentObligation : FactStatus
  /-- 外商投资合规义务已违反（不符合相关法律、行政法规）。 -/
  foreignInvestmentBreach : FactStatus

@[legal_model] def licensingStatus (f : LicensingFacts) : LicensingStatus :=
  let licenseObligation := f.isProvider.and f.requiresAdministrativeLicense
  let foreignObligation := f.isProvider.and f.foreignInvested
  ⟨licenseObligation,
   licenseObligation.and f.licenseHeld.not,
   foreignObligation,
   foreignObligation.and f.foreignInvestmentCompliant.not⟩

@[legal_model] def licensingModel : LegalModel (LicensingFacts → LicensingStatus) :=
  LegalModel.mk
    { source := art23p1
      methods := [.literal, .systematic]
      supporting := [
        ⟨art23p2, .relatedProvision,
          "第2款对外商投资服务另设合规要求，不以第1款行政许可要求为前提。"⟩]
      conclusion := "法律、行政法规要求行政许可时，提供者取得许可的义务与违反状态分别对应；外商投资合规义务独立触发，两项条件互不替代。"
      scopeNote := "仅判断许可义务与外商投资合规义务的触发和明显违反状态；何种许可由其他法律、行政法规规定，合规实质由外部核定。"
      externalFacts := ["提供者身份、行政许可设定依据、是否取得许可、外商投资身份及合规情况。"] }
    licensingStatus

theorem licensingStatus_iff (f : LicensingFacts) :
    ((licensingStatus f).licenseObligation = .established ↔
      f.isProvider = .established ∧ f.requiresAdministrativeLicense = .established) ∧
    ((licensingStatus f).licenseBreach = .established ↔
      f.isProvider = .established ∧ f.requiresAdministrativeLicense = .established ∧
      f.licenseHeld = .negated) ∧
    ((licensingStatus f).foreignInvestmentObligation = .established ↔
      f.isProvider = .established ∧ f.foreignInvested = .established) ∧
    ((licensingStatus f).foreignInvestmentBreach = .established ↔
      f.isProvider = .established ∧ f.foreignInvested = .established ∧
      f.foreignInvestmentCompliant = .negated) := by
  simp [licensingStatus, FactStatus.and_eq_established_iff,
    factStatus_not_eq_established_iff, and_assoc]

theorem license_breach_requires_unheld (f : LicensingFacts) :
    (licensingStatus f).licenseBreach = .established →
      (licensingStatus f).licenseObligation = .established := by
  intro h
  rcases licensingStatus_iff f with ⟨hOb, hBr, _, _⟩
  have hb := hBr.mp h
  exact hOb.mpr ⟨hb.1, hb.2.1⟩

theorem license_undetermined_not_breach (f : LicensingFacts)
    (h : f.licenseHeld = .undetermined) :
    (licensingStatus f).licenseBreach ≠ .established := by
  intro hb
  have hs := ((licensingStatus_iff f).2.1).mp hb
  rw [h] at hs
  simp at hs

theorem foreignInvestment_independent_of_license (f : LicensingFacts)
    (req held : FactStatus) :
    (licensingStatus { f with requiresAdministrativeLicense := req, licenseHeld := held }).foreignInvestmentObligation =
      (licensingStatus f).foreignInvestmentObligation := rfl

/-! ## 具体边界锚（合成对照） -/

example :
    let inScopeFacts : ScopeFacts :=
      ⟨.established, .established, .negated, .negated, .negated⟩
    (assessScope inScopeFacts).inScope = .established ∧
    (assessScope inScopeFacts).specialRulesGovern = .negated ∧
    (assessScope inScopeFacts).excludedByPara3 = .negated := by decide

example :
    let specialFacts : ScopeFacts :=
      ⟨.established, .established, .established, .negated, .negated⟩
    (assessScope specialFacts).inScope = .established ∧
    (assessScope specialFacts).specialRulesGovern = .established ∧
    (assessScope specialFacts).excludedByPara3 = .negated := by decide

example :
    let excludedFacts : ScopeFacts :=
      ⟨.established, .negated, .negated, .established, .established⟩
    (assessScope excludedFacts).inScope = .negated ∧
    (assessScope excludedFacts).excludedByPara3 = .established := by decide

example :
    let okTraining : TrainingFacts :=
      ⟨.established, .established, .established, .established, .established⟩
    lawfulTraining okTraining = .established ∧
    lawfulTraining { okTraining with legalDataSource := .negated } = .negated ∧
    lawfulTraining { okTraining with personalInformationBasis := .undetermined } = .undetermined ∧
    trainingDecision none = .undetermined := by decide

example :
    let ann : AnnotationFacts := ⟨.established, .established⟩
    (annotationDuties ann).clearOperableRules = .established ∧
    (annotationDuties { ann with performsDataAnnotation := .negated }).qualityAssessmentAndSampling =
      .negated := by decide

example :
    let p : ProviderDutiesFacts := ⟨.established, .negated, .established⟩
    (providerDuties p).personalInformationProcessorResponsibility = .negated ∧
    (providerDuties p).serviceAgreementDuty = .established ∧
    (providerDuties p).contentProducerResponsibility = .established := by decide

example :
    let p : PersonalInfoFacts :=
      ⟨.established, .negated, .negated, .negated, .established⟩
    (personalInfoStatus p).collectionRestrictionMet = .established ∧
    (personalInfoStatus p).requestHandlingDuty = .established ∧
    (personalInfoStatus { p with collectsUnnecessaryPersonalInformation := .undetermined }).collectionRestrictionMet =
      .undetermined := by decide

example :
    let f : FilingFacts := ⟨.established, .established, .negated⟩
    (filingDuties f).securityAssessmentDuty = .established ∧
    (filingDuties f).algorithmFilingDuty = .established ∧
    (filingDuties f).filingChangeOrCancellationDuty = .negated := by decide

example :
    let f : FilingFacts := ⟨.established, .established, .established⟩
    (filingDuties f).filingChangeOrCancellationDuty = .established := by decide

example :
    let contentOnly : EnforcementFacts :=
      ⟨.established, .established, .negated⟩
    (contentResponse contentOnly).stopGeneration = .established ∧
    (userResponse contentOnly).preserveRecords = .negated := by decide

example :
    let userOnly : EnforcementFacts :=
      ⟨.established, .negated, .established⟩
    (contentResponse userOnly).reportToAuthority = .negated ∧
    (userResponse userOnly).preserveRecords = .established := by decide

example :
    let f : LiabilityFacts :=
      ⟨.established, .negated, .negated, .established, .negated, .negated⟩
    (liabilityResponse f).upperLawReferral = .negated ∧
    (liabilityResponse f).fallbackWarningAndCorrection = .established ∧
    (liabilityResponse f).suspensionOrder = .established ∧
    (liabilityResponse f).publicSecurityPunishment = .negated := by decide

example :
    let f : LiabilityFacts :=
      ⟨.established, .established, .established, .established, .established, .established⟩
    (liabilityResponse f).upperLawReferral = .established ∧
    (liabilityResponse f).fallbackWarningAndCorrection = .negated ∧
    (liabilityResponse f).suspensionOrder = .negated ∧
    (liabilityResponse f).publicSecurityPunishment = .established ∧
    (liabilityResponse f).criminalLiability = .established := by decide

example :
    let f : LicensingFacts :=
      ⟨.established, .established, .negated, .negated, .established⟩
    (licensingStatus f).licenseObligation = .established ∧
    (licensingStatus f).licenseBreach = .established ∧
    (licensingStatus f).foreignInvestmentObligation = .negated ∧
    (licensingStatus { f with licenseHeld := .established }).licenseBreach = .negated := by decide

end CnLaw.Semantics.Economic.ArtificialIntelligence
