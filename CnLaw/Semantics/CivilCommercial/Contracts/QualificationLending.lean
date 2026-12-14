import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 建设工程资质出借、借名承揽与折价补偿

法释〔2026〕12号第三条、第二十三条。

区分资质借用合同无效、建筑施工企业的费用请求以及借用方
向建筑施工企业提出的折价补偿请求。

缺少证据不等于事实已被否定；本解释不适用不等于实体败诉。
付款约定的内容不明与折价补偿请求原则上的可支持性分别判断。
不计算补偿金额，不处理对发包人的直接请求、转包、违法分包及代位权。
-/

namespace CnLaw.Semantics.CivilCommercial.Contracts.QualificationLending

open CnLaw
open CnLaw.LawSource
open CnLaw.TimePeriod
open CnLaw.Semantics.Shared.ActionVocabulary

/-! ## 一、版本化法源 -/

@[legal_source]
def art3p1 : SourceText where
  provision :=
    ⟨.pending "construction_contract_interp2"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（二）",
      "2026-03-17", .ordinary 3, "1"⟩
  quotation :=
    "建筑施工企业出借资质或者以其他方式允许他人以本企业名义承揽工程，人民法院应当认定出借资质、允许使用本企业名义的合同无效。建筑施工企业主张约定的资质借用费、使用费的，人民法院不予支持。"

@[legal_source]
def art3p2 : SourceText where
  provision :=
    ⟨.pending "construction_contract_interp2"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（二）",
      "2026-03-17", .ordinary 3, "2"⟩
  quotation :=
    "建设工程质量合格，借用资质的单位或者个人参照其与建筑施工企业就支付工程款项的约定请求建筑施工企业支付折价补偿款的，人民法院依法予以支持。"

@[legal_source]
def art23p1 : SourceText where
  provision :=
    ⟨.pending "construction_contract_interp2"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（二）",
      "2026-03-17", .ordinary 23, "1"⟩
  quotation := "本解释自2026年6月30日起施行。"

@[legal_source]
def art23p2 : SourceText where
  provision :=
    ⟨.pending "construction_contract_interp2"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（二）",
      "2026-03-17", .ordinary 23, "2"⟩
  quotation :=
    "本解释施行后，人民法院新受理的一审建设工程施工合同纠纷案件，适用本解释。"

@[legal_source]
def art23p3 : SourceText where
  provision :=
    ⟨.pending "construction_contract_interp2"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（二）",
      "2026-03-17", .ordinary 23, "3"⟩
  quotation :=
    "本解释施行后，最高人民法院以前发布的司法解释与本解释不一致的，以本解释为准。"

@[legal_source]
def civilCode153p1 : SourceText where
  provision :=
    ⟨.registered "cn_03_001", "2020-05-28", .ordinary 153, "1"⟩
  quotation :=
    "违反法律、行政法规的强制性规定的民事法律行为无效。但是，该强制性规定不导致该民事法律行为无效的除外。"

@[legal_source]
def civilCode157p1 : SourceText where
  provision :=
    ⟨.registered "cn_03_001", "2020-05-28", .ordinary 157, "1"⟩
  quotation :=
    "民事法律行为无效、被撤销或者确定不发生效力后，行为人因该行为取得的财产，应当予以返还；不能返还或者没有必要返还的，应当折价补偿。有过错的一方应当赔偿对方由此所受到的损失；各方都有过错的，应当各自承担相应的责任。法律另有规定的，依照其规定。"

@[legal_source]
def civilCode793p1 : SourceText where
  provision :=
    ⟨.registered "cn_03_001", "2020-05-28", .ordinary 793, "1"⟩
  quotation :=
    "建设工程施工合同无效，但是建设工程经验收合格的，可以参照合同关于工程价款的约定折价补偿承包人。"

@[legal_source]
def buildingLaw26p2 : SourceText where
  provision :=
    ⟨.registered "cn_05_029",
      "2019-04-23", .ordinary 26, "2"⟩
  quotation :=
    "禁止建筑施工企业超越本企业资质等级许可的业务范围或者以任何形式用其他建筑施工企业的名义承揽工程。禁止建筑施工企业以任何形式允许其他单位或者个人使用本企业的资质证书、营业执照，以本企业的名义承揽工程。"

@[legal_source]
def interp1Art1p1 : SourceText where
  provision :=
    ⟨.pending "construction_contract_interp1"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（一）",
      "2020-12-25", .ordinary 1, "1"⟩
  quotation :=
    "（二）没有资质的实际施工人借用有资质的建筑施工企业名义的；"

/-! ## 二、法定类别与原文映射 -/

@[legal_model, legal_action]
inductive LendingAct where
  | lendQualification
  | allowOwnName
  deriving DecidableEq, Repr

@[legal_model, legal_non_action]
inductive FeeKind where
  | qualificationBorrowingFee
  | nameUseFee
  deriving DecidableEq, Repr

@[legal_model, legal_non_action]
inductive BorrowerKind where
  | organization
  | individual
  deriving DecidableEq, Repr

/-- 法律效果与证据、适用范围状态分列。后三类判断不作实体败诉推论。 -/
@[legal_model, legal_non_action]
inductive Result where
  | invalidContract
  | feeDenied
  | compensationSupported
  | outsideArticle
  | missingEvidence
  | invalidDate
  | conditionRefuted
  | notClaimed
  | reviewAgreement
  deriving DecidableEq, Repr

attribute [legal_auxiliary "本解释时间或案件范围不适用的状态，并非实体裁判"]
  Result.outsideArticle
attribute [legal_auxiliary "证据未确定的认识状态，并非法条明列法律效果"]
  Result.missingEvidence
attribute [legal_auxiliary "异常日期输入状态"]
  Result.invalidDate
attribute [legal_auxiliary "本项构成事实已被否定，不代表其他请求权不存在"]
  Result.conditionRefuted
attribute [legal_auxiliary "相应请求未提出或请求类型不符的程序事实状态"]
  Result.notClaimed
attribute [legal_auxiliary "付款依据或内容尚须解释的开放判断状态"]
  Result.reviewAgreement

@[legal_model]
def lendingActs : LegalModel (List LendingAct) :=
  ⟨{ source := art3p1
     methods := [.literal, .systematic]
     conclusion := "出借资质与其他方式允许借名承揽是并列行为路径。"
     scopeNote := "两种路径并非必须同时成立，也不表示合法授权。" },
   [.lendQualification, .allowOwnName]⟩

@[legal_model]
def lendingActMapping : LegalModel.EnumerationMapping lendingActs where
  entries :=
    [("出借资质", [.lendQualification]),
     ("以其他方式允许他人以本企业名义承揽工程", [.allowOwnName])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 共享词表未细分资质出借与允许借名，两者仅适配到一般行为概念。
    专题类型保留主体、对象及具体违法行为区别。 -/
@[legal_model]
def lendingActionConcepts :
    LegalModel (LendingAct → List Action) :=
  ⟨{ source := art3p1
     methods := [.literal]
     conclusion := "两种行为均属于具体实施的行为概念。"
     scopeNote := "共享conduct仅为上位词义，不推导许可、代理权或合同效力。" },
   fun
     | .lendQualification => [.conduct]
     | .allowOwnName => [.conduct]⟩

@[legal_model]
def feeKinds : LegalModel (List FeeKind) :=
  ⟨{ source := art3p1
     methods := [.literal]
     conclusion := "资质借用费和使用费均属于本款明列的费用对象。"
     scopeNote := "费用的真实性质须认定，不包含一切工程相关款项。" },
   [.qualificationBorrowingFee, .nameUseFee]⟩

@[legal_model]
def feeKindMapping : LegalModel.EnumerationMapping feeKinds where
  entries :=
    [("资质借用费", [.qualificationBorrowingFee]),
     ("使用费", [.nameUseFee])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model]
def borrowerKinds : LegalModel (List BorrowerKind) :=
  ⟨{ source := art3p2
     methods := [.literal]
     conclusion := "借用资质的单位与个人均为本款可能的请求主体。"
     scopeNote := "主体类别不能代替实际资质借用关系及请求对象认定。" },
   [.organization, .individual]⟩

@[legal_model]
def borrowerKindMapping :
    LegalModel.EnumerationMapping borrowerKinds where
  entries :=
    [("单位", [.organization]), ("个人", [.individual])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model]
def statutoryResults : LegalModel (List Result) :=
  ⟨{ source := art3p1
     methods := [.literal, .systematic]
     conclusion := "合同无效、费用不予支持与折价补偿依法支持分别判断。"
     scopeNote := "证据状态和适用范围状态不是新增法定法律效果。"
     supporting :=
       [⟨art3p2, .companionNorm, "借用方折价补偿请求。"⟩] },
   [.invalidContract, .feeDenied, .compensationSupported]⟩

@[legal_model]
def statutoryResultMapping :
    LegalModel.EnumerationMapping statutoryResults where
  entries :=
    [("合同无效", [.invalidContract]),
     ("人民法院不予支持", [.feeDenied]),
     ("人民法院依法予以支持", [.compensationSupported])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-! ## 三、事实与证据接口 -/

/--
各字段均为经外部事实认定的输入。

actEvidence 针对建筑施工企业实施的两种行为分别取证。
lendingContract 表示相应资质借用或借名合同的存在。
feeClaim 针对建筑施工企业所提出的相应费用请求。
feeAgreed 表示该种费用确属双方约定的费用。
compensationClaim 针对相应借用主体参照付款约定向建筑施工企业
提出折价补偿请求，不包含向发包人的请求。
paymentAgreement 与 paymentTermsClear 分别表示付款约定存在
及其有关内容已经明确，不要求约定有效。
-/
@[legal_model]
structure Facts where
  received : Option Ymd
  firstInstanceConstructionCase : Epistemic
  actEvidence : LendingAct → Epistemic
  lendingContract : Epistemic
  feeClaim : FeeKind → Epistemic
  feeAgreed : FeeKind → Epistemic
  compensationClaim : BorrowerKind → Epistemic
  quality : Epistemic
  paymentAgreement : Epistemic
  paymentTermsClear : Epistemic

/-- 原则上的请求支持与具体参照约定的可确定性分别保留。 -/
@[legal_model]
structure CompensationAssessment where
  route : Result
  specificReference : Result
  deriving DecidableEq, Repr

/-! ## 四、第二十三条：施行及新受理一审边界 -/

@[legal_model]
def applicability (f : Facts) : TimeOutcome Bool :=
  match f.received with
  | none => if f.firstInstanceConstructionCase = .refuted then .determined false else .unknown .unverifiedFact
  | some d =>
    if d.valid = false then
      .unknown .invalidDate
    else if d.toDay < 20260630 then
      .determined false
    else
      match f.firstInstanceConstructionCase with
      | .confirmed => .determined true
      | .refuted => .determined false
      | .unverified => .unknown .unverifiedFact

@[legal_model]
def applicabilityBinding : LegalModel (Facts → TimeOutcome Bool) :=
  ⟨{ source := art23p2
     methods := [.literal, .systematic]
     conclusion := "2026年6月30日起新受理的一审建设工程施工合同纠纷适用本解释。"
     scopeNote := "仅判断本解释适用，不判断旧案实体结果或其他规范效力。"
     supporting :=
       [⟨art23p1, .companionNorm, "施行日包含当日。"⟩,
        ⟨art23p3, .relatedProvision, "与以前司法解释不一致时的规则。"⟩]
     externalFacts := ["新受理日期及案件类型、审级。"] },
   applicability⟩

@[legal_model]
def withScope (f : Facts) (answer : Result) : Result :=
  match applicabilityBinding.expected f with
  | .determined true => answer
  | .determined false => .outsideArticle
  | .unknown .invalidDate => .invalidDate
  | .unknown _ => .missingEvidence

/-! ## 五、第三条第一款：合同与费用请求 -/

@[legal_model]
def lendingStatus (f : Facts) : Epistemic :=
  if f.actEvidence .lendQualification = .confirmed ∨
      f.actEvidence .allowOwnName = .confirmed then
    .confirmed
  else if f.actEvidence .lendQualification = .refuted ∧
      f.actEvidence .allowOwnName = .refuted then
    .refuted
  else
    .unverified

@[legal_model]
def requireFact (e : Epistemic) (answer : Result) : Result :=
  match e with
  | .confirmed => answer
  | .refuted => .conditionRefuted
  | .unverified => match answer with
    | .conditionRefuted | .notClaimed => answer
    | _ => .missingEvidence

@[legal_model]
def requireClaim (e : Epistemic) (answer : Result) : Result :=
  match e with
  | .confirmed => answer
  | .refuted => .notClaimed
  | .unverified => if answer = .conditionRefuted then .conditionRefuted else .missingEvidence

@[legal_model]
def contractResult (f : Facts) : Result :=
  withScope f
    (requireFact (lendingStatus f)
      (requireFact f.lendingContract .invalidContract))

@[legal_model]
def feeResult (f : Facts) (kind : FeeKind) : Result :=
  withScope f
    (requireFact (lendingStatus f)
      (requireClaim (f.feeClaim kind)
        (requireFact (f.feeAgreed kind) .feeDenied)))

@[legal_model]
def contractBinding : LegalModel (Facts → Result) :=
  ⟨{ source := art3p1
     methods := [.literal, .systematic]
     conclusion := "任一资质出借或允许借名路径成立时，相应合同无效。"
     scopeNote := "判断对象为资质出借或允许借名合同，不概括判断其他合同。"
     supporting :=
       [⟨art23p2, .companionNorm, "新受理一审适用边界。"⟩,
        ⟨civilCode153p1, .relatedProvision, "强制性规定与民事法律行为效力。"⟩,
        ⟨buildingLaw26p2, .relatedProvision, "禁止资质借用与借名承揽。"⟩,
        ⟨interp1Art1p1, .relatedProvision, "施工合同无效的相关既有规定。"⟩]
     externalFacts := ["具体行为、建筑施工企业身份及相应合同存在。"] },
   contractResult⟩

@[legal_model]
def feeBinding : LegalModel (Facts → FeeKind → Result) :=
  ⟨{ source := art3p1
     methods := [.literal, .systematic]
     conclusion := "建筑施工企业主张约定的两类资质借用费用，分别不予支持。"
     scopeNote := "未主张某种费用不推导其他请求的裁判结果；不处理已付款返还。"
     supporting :=
       [⟨art23p2, .companionNorm, "新受理一审适用边界。"⟩,
        ⟨civilCode157p1, .relatedProvision, "无效行为的其他后果须另行判断。"⟩]
     externalFacts := ["费用真实性质、费用约定与具体请求。"] },
   feeResult⟩

/-! ## 六、第三条第二款：借用方折价补偿 -/

@[legal_model]
def compensationRoute (f : Facts) (kind : BorrowerKind) : Result :=
  withScope f
    (requireFact (lendingStatus f)
      (requireClaim (f.compensationClaim kind)
        (requireFact f.quality
          (match f.paymentAgreement with
           | .confirmed => .compensationSupported
           | .refuted => .reviewAgreement
           | .unverified => .missingEvidence))))

@[legal_model]
def specificCompensation
    (route : Result) (clarity : Epistemic) : Result :=
  match route with
  | .compensationSupported =>
    match clarity with
    | .confirmed => .compensationSupported
    | .refuted => .reviewAgreement
    | .unverified => .missingEvidence
  | other => other

@[legal_model]
def compensationResult
    (f : Facts) (kind : BorrowerKind) : CompensationAssessment :=
  let route := compensationRoute f kind
  ⟨route, specificCompensation route f.paymentTermsClear⟩

@[legal_model]
def compensationBinding :
    LegalModel (Facts → BorrowerKind → CompensationAssessment) :=
  ⟨{ source := art3p2
     methods := [.literal, .systematic]
     conclusion := "工程质量合格且相应付款约定及借用方请求成立时，依法支持折价补偿路径。"
     scopeNote := "原则支持与具体参照内容分别判断；约定不明不能直接推出实体败诉。"
     supporting :=
       [⟨art3p1, .companionNorm, "资质借用合同无效不排斥本款折价补偿。"⟩,
        ⟨art23p2, .companionNorm, "新受理一审适用边界。"⟩,
        ⟨civilCode157p1, .relatedProvision, "无效行为后的折价补偿制度。"⟩,
        ⟨civilCode793p1, .relatedProvision, "无效施工合同与合格工程的折价补偿。"⟩]
     assumptions :=
       ["区分原则上的请求支持与具体参照内容的确定；不把内容清晰度增设为实体权利发生条件。"]
     externalFacts :=
       ["资质借用关系、请求主体及相对方、质量认定、付款约定及其内容。"] },
   compensationResult⟩

/-! ## 七、全称规格与边界证明 -/

theorem art23_before_effective
    (f : Facts) (d : Ymd)
    (hd : f.received = some d)
    (hv : d.valid = true)
    (hb : d.toDay < 20260630) :
    applicabilityBinding.expected f = .determined false := by
  simp [applicabilityBinding, applicability, hd, hv, hb]

theorem art23_on_or_after_effective
    (f : Facts) (d : Ymd)
    (hd : f.received = some d)
    (hv : d.valid = true)
    (hb : ¬ d.toDay < 20260630)
    (hc : f.firstInstanceConstructionCase = .confirmed) :
    applicabilityBinding.expected f = .determined true := by
  simp [applicabilityBinding, applicability, hd, hv, hb, hc]

theorem art23_missing_date
    (f : Facts) (hd : f.received = none) :
    applicabilityBinding.expected f =
      (if f.firstInstanceConstructionCase = .refuted then .determined false else .unknown .unverifiedFact) := by
  simp [applicabilityBinding, applicability, hd]

theorem art23_invalid_date
    (f : Facts) (d : Ymd)
    (hd : f.received = some d)
    (hv : d.valid = false) :
    applicabilityBinding.expected f = .unknown .invalidDate := by
  simp [applicabilityBinding, applicability, hd, hv]

theorem art23_non_first_instance
    (f : Facts) (d : Ymd)
    (hd : f.received = some d)
    (hv : d.valid = true)
    (hb : ¬ d.toDay < 20260630)
    (hc : f.firstInstanceConstructionCase = .refuted) :
    applicabilityBinding.expected f = .determined false := by
  simp [applicabilityBinding, applicability, hd, hv, hb, hc]

theorem art23_unknown_case_scope
    (f : Facts) (d : Ymd)
    (hd : f.received = some d)
    (hv : d.valid = true)
    (hb : ¬ d.toDay < 20260630)
    (hc : f.firstInstanceConstructionCase = .unverified) :
    applicabilityBinding.expected f = .unknown .unverifiedFact := by
  simp [applicabilityBinding, applicability, hd, hv, hb, hc]

theorem either_lending_act_suffices
    (f : Facts) (a : LendingAct)
    (h : f.actEvidence a = .confirmed) :
    lendingStatus f = .confirmed := by
  cases a <;> simp [lendingStatus, h]

theorem both_lending_acts_refuted
    (f : Facts)
    (h1 : f.actEvidence .lendQualification = .refuted)
    (h2 : f.actEvidence .allowOwnName = .refuted) :
    lendingStatus f = .refuted := by
  simp [lendingStatus, h1, h2]

theorem unverified_lending_not_refuted
    (f : Facts)
    (h1 : f.actEvidence .lendQualification = .unverified)
    (h2 : f.actEvidence .allowOwnName = .refuted) :
    lendingStatus f = .unverified := by
  simp [lendingStatus, h1, h2]

theorem art3p1_contract_invalid
    (f : Facts)
    (hs : applicabilityBinding.expected f = .determined true)
    (hl : lendingStatus f = .confirmed)
    (hc : f.lendingContract = .confirmed) :
    contractBinding.expected f = .invalidContract := by
  simp [contractBinding, contractResult, withScope, hs,
    requireFact, hl, hc]

theorem art3p1_agreed_fee_denied
    (f : Facts) (kind : FeeKind)
    (hs : applicabilityBinding.expected f = .determined true)
    (hl : lendingStatus f = .confirmed)
    (hc : f.feeClaim kind = .confirmed)
    (ha : f.feeAgreed kind = .confirmed) :
    feeBinding.expected f kind = .feeDenied := by
  simp [feeBinding, feeResult, withScope, hs,
    requireFact, requireClaim, hl, hc, ha]

theorem art3p1_unclaimed_fee
    (f : Facts) (kind : FeeKind)
    (hs : applicabilityBinding.expected f = .determined true)
    (hl : lendingStatus f = .confirmed)
    (hc : f.feeClaim kind = .refuted) :
    feeBinding.expected f kind = .notClaimed := by
  simp [feeBinding, feeResult, withScope, hs,
    requireFact, requireClaim, hl, hc]

theorem art3p1_fee_agreement_unverified
    (f : Facts) (kind : FeeKind)
    (hs : applicabilityBinding.expected f = .determined true)
    (hl : lendingStatus f = .confirmed)
    (hc : f.feeClaim kind = .confirmed)
    (ha : f.feeAgreed kind = .unverified) :
    feeBinding.expected f kind = .missingEvidence := by
  simp [feeBinding, feeResult, withScope, hs,
    requireFact, requireClaim, hl, hc, ha]

theorem art3p1_fee_agreement_refuted
    (f : Facts) (kind : FeeKind)
    (hs : applicabilityBinding.expected f = .determined true)
    (hl : lendingStatus f = .confirmed)
    (hc : f.feeClaim kind = .confirmed)
    (ha : f.feeAgreed kind = .refuted) :
    feeBinding.expected f kind = .conditionRefuted := by
  simp [feeBinding, feeResult, withScope, hs,
    requireFact, requireClaim, hl, hc, ha]

theorem art3p1_contract_independent_of_quality_and_fees
    (f : Facts) (q : Epistemic)
    (claims agreements : FeeKind → Epistemic) :
    contractBinding.expected
      { f with quality := q, feeClaim := claims, feeAgreed := agreements } =
    contractBinding.expected f := by
  rfl

theorem art3p2_compensation_supported
    (f : Facts) (kind : BorrowerKind)
    (hs : applicabilityBinding.expected f = .determined true)
    (hl : lendingStatus f = .confirmed)
    (hc : f.compensationClaim kind = .confirmed)
    (hq : f.quality = .confirmed)
    (ha : f.paymentAgreement = .confirmed)
    (ht : f.paymentTermsClear = .confirmed) :
    compensationBinding.expected f kind =
      ⟨.compensationSupported, .compensationSupported⟩ := by
  simp [compensationBinding, compensationResult, compensationRoute,
    specificCompensation, withScope, hs, requireFact, requireClaim,
    hl, hc, hq, ha, ht]

theorem art3p2_unclear_payment_terms
    (f : Facts) (kind : BorrowerKind)
    (hs : applicabilityBinding.expected f = .determined true)
    (hl : lendingStatus f = .confirmed)
    (hc : f.compensationClaim kind = .confirmed)
    (hq : f.quality = .confirmed)
    (ha : f.paymentAgreement = .confirmed)
    (ht : f.paymentTermsClear = .refuted) :
    compensationBinding.expected f kind =
      ⟨.compensationSupported, .reviewAgreement⟩ := by
  simp [compensationBinding, compensationResult, compensationRoute,
    specificCompensation, withScope, hs, requireFact, requireClaim,
    hl, hc, hq, ha, ht]

theorem art3p2_missing_payment_terms
    (f : Facts) (kind : BorrowerKind)
    (hs : applicabilityBinding.expected f = .determined true)
    (hl : lendingStatus f = .confirmed)
    (hc : f.compensationClaim kind = .confirmed)
    (hq : f.quality = .confirmed)
    (ha : f.paymentAgreement = .confirmed)
    (ht : f.paymentTermsClear = .unverified) :
    compensationBinding.expected f kind =
      ⟨.compensationSupported, .missingEvidence⟩ := by
  simp [compensationBinding, compensationResult, compensationRoute,
    specificCompensation, withScope, hs, requireFact, requireClaim,
    hl, hc, hq, ha, ht]

theorem art3p2_no_payment_agreement
    (f : Facts) (kind : BorrowerKind)
    (hs : applicabilityBinding.expected f = .determined true)
    (hl : lendingStatus f = .confirmed)
    (hc : f.compensationClaim kind = .confirmed)
    (hq : f.quality = .confirmed)
    (ha : f.paymentAgreement = .refuted) :
    compensationBinding.expected f kind =
      ⟨.reviewAgreement, .reviewAgreement⟩ := by
  simp [compensationBinding, compensationResult, compensationRoute,
    specificCompensation, withScope, hs, requireFact, requireClaim,
    hl, hc, hq, ha]

theorem art3p2_quality_unverified
    (f : Facts) (kind : BorrowerKind)
    (hs : applicabilityBinding.expected f = .determined true)
    (hl : lendingStatus f = .confirmed)
    (hc : f.compensationClaim kind = .confirmed)
    (hq : f.quality = .unverified) :
    compensationBinding.expected f kind =
      ⟨.missingEvidence, .missingEvidence⟩ := by
  cases hp : f.paymentAgreement <;>
   simp [hp, compensationBinding, compensationResult, compensationRoute,
    specificCompensation, withScope, hs, requireFact, requireClaim,
    hl, hc, hq]

theorem art3p2_quality_refuted
    (f : Facts) (kind : BorrowerKind)
    (hs : applicabilityBinding.expected f = .determined true)
    (hl : lendingStatus f = .confirmed)
    (hc : f.compensationClaim kind = .confirmed)
    (hq : f.quality = .refuted) :
    compensationBinding.expected f kind =
      ⟨.conditionRefuted, .conditionRefuted⟩ := by
  simp [compensationBinding, compensationResult, compensationRoute,
    specificCompensation, withScope, hs, requireFact, requireClaim,
    hl, hc, hq]

theorem art3_refuted_with_unknown_lending
    (f : Facts) (k : FeeKind) (b : BorrowerKind)
    (hs : applicabilityBinding.expected f = .determined true)
    (hl : lendingStatus f = .unverified) :
    (f.feeClaim k = .refuted → feeBinding.expected f k = .notClaimed) ∧
    (f.feeClaim k = .confirmed → f.feeAgreed k = .refuted →
      feeBinding.expected f k = .conditionRefuted) ∧
    (f.compensationClaim b = .refuted → compensationBinding.expected f b =
      ⟨.notClaimed, .notClaimed⟩) ∧
    (f.compensationClaim b = .confirmed → f.quality = .refuted →
      compensationBinding.expected f b = ⟨.conditionRefuted, .conditionRefuted⟩) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;>
    simp_all [feeBinding, feeResult, compensationBinding, compensationResult,
      compensationRoute, specificCompensation, withScope, requireFact, requireClaim]

theorem art3p2_route_independent_of_fee_claims
    (f : Facts) (kind : BorrowerKind)
    (claims agreements : FeeKind → Epistemic) :
    compensationBinding.expected
      { f with feeClaim := claims, feeAgreed := agreements } kind =
    compensationBinding.expected f kind := by
  rfl

theorem art3_outside_scope
    (f : Facts) (fee : FeeKind) (borrower : BorrowerKind)
    (hs : applicabilityBinding.expected f = .determined false) :
    contractBinding.expected f = .outsideArticle ∧
    feeBinding.expected f fee = .outsideArticle ∧
    compensationBinding.expected f borrower =
      ⟨.outsideArticle, .outsideArticle⟩ := by
  simp [contractBinding, contractResult, feeBinding, feeResult,
    compensationBinding, compensationResult, compensationRoute,
    specificCompensation, withScope, hs]

/-! ## 八、非空见证及单因素变异反例 -/

@[legal_auxiliary "合成回归事实，不代表真实案件或法定默认值"]
private def fixture : Facts where
  received := some ⟨2026, 6, 30⟩
  firstInstanceConstructionCase := .confirmed
  actEvidence := fun
    | .lendQualification => .confirmed
    | .allowOwnName => .refuted
  lendingContract := .confirmed
  feeClaim := fun _ => .confirmed
  feeAgreed := fun _ => .confirmed
  compensationClaim := fun _ => .confirmed
  quality := .confirmed
  paymentAgreement := .confirmed
  paymentTermsClear := .confirmed

-- 明列类别的实际值。
example :
    lendingActs.expected =
      [.lendQualification, .allowOwnName] := rfl

example :
    feeKinds.expected =
      [.qualificationBorrowingFee, .nameUseFee] := rfl

example :
    borrowerKinds.expected =
      [.organization, .individual] := rfl

-- 施行日前一日、施行当日、施行后一日。
example :
    applicabilityBinding.expected
      { fixture with received := some ⟨2026, 6, 29⟩ } =
      .determined false := by decide

example :
    applicabilityBinding.expected fixture =
      .determined true := by decide

example :
    applicabilityBinding.expected
      { fixture with received := some ⟨2026, 7, 1⟩ } =
      .determined true := by decide

example :
    applicabilityBinding.expected
      { fixture with received := none } =
      .unknown .unverifiedFact := by decide

example :
    applicabilityBinding.expected
      { fixture with received := some ⟨2026, 6, 31⟩ } =
      .unknown .invalidDate := by decide

example :
    applicabilityBinding.expected
      { fixture with received := some ⟨0, 6, 30⟩ } =
      .unknown .invalidDate := by decide

example :
    applicabilityBinding.expected
      { fixture with firstInstanceConstructionCase := .refuted } =
      .determined false := by decide

example :
    applicabilityBinding.expected
      { fixture with firstInstanceConstructionCase := .unverified } =
      .unknown .unverifiedFact := by decide

-- 两种行为分别充分，不能错误改为合取。
example :
    contractBinding.expected fixture = .invalidContract := by decide

example :
    contractBinding.expected
      { fixture with actEvidence := fun
          | .lendQualification => .refuted
          | .allowOwnName => .confirmed } =
      .invalidContract := by decide

example :
    contractBinding.expected
      { fixture with actEvidence := fun _ => .refuted } =
      .conditionRefuted := by decide

example :
    contractBinding.expected
      { fixture with actEvidence := fun _ => .unverified } =
      .missingEvidence := by decide

-- 两种费用独立判断。
example :
    feeBinding.expected fixture .qualificationBorrowingFee =
      .feeDenied := by decide

example :
    feeBinding.expected fixture .nameUseFee =
      .feeDenied := by decide

example :
    feeBinding.expected
      { fixture with feeClaim := fun
          | .qualificationBorrowingFee => .refuted
          | .nameUseFee => .confirmed }
      .qualificationBorrowingFee = .notClaimed := by decide

example :
    feeBinding.expected
      { fixture with feeClaim := fun
          | .qualificationBorrowingFee => .refuted
          | .nameUseFee => .confirmed }
      .nameUseFee = .feeDenied := by decide

-- 单位与个人均有正面见证。
example :
    compensationBinding.expected fixture .organization =
      ⟨.compensationSupported, .compensationSupported⟩ := by decide

example :
    compensationBinding.expected fixture .individual =
      ⟨.compensationSupported, .compensationSupported⟩ := by decide

-- 合同无效与折价补偿支持可以同时成立。
example :
    contractBinding.expected fixture = .invalidContract ∧
    (compensationBinding.expected fixture .individual).route =
      .compensationSupported := by
  constructor <;> decide

-- 仅改变付款约定内容的明确性。
example :
    compensationBinding.expected
      { fixture with paymentTermsClear := .refuted } .individual =
      ⟨.compensationSupported, .reviewAgreement⟩ := by decide

example :
    compensationBinding.expected
      { fixture with paymentAgreement := .unverified } .individual =
      ⟨.missingEvidence, .missingEvidence⟩ := by decide

example :
    compensationBinding.expected
      { fixture with paymentAgreement := .refuted } .individual =
      ⟨.reviewAgreement, .reviewAgreement⟩ := by decide

-- 仅改变工程质量证据：缺证与反证不得混同。
example :
    compensationBinding.expected
      { fixture with quality := .unverified } .individual =
      ⟨.missingEvidence, .missingEvidence⟩ := by decide

example :
    compensationBinding.expected
      { fixture with quality := .refuted } .individual =
      ⟨.conditionRefuted, .conditionRefuted⟩ := by decide

example :
    compensationBinding.expected
      { fixture with compensationClaim := fun _ => .refuted }
      .individual =
      ⟨.notClaimed, .notClaimed⟩ := by decide

-- 时间门禁必须实际作用于第三条判断。
example :
    contractBinding.expected
      { fixture with received := some ⟨2026, 6, 29⟩ } =
      .outsideArticle := by decide

example :
    feeBinding.expected
      { fixture with received := some ⟨2026, 6, 31⟩ }
      .nameUseFee = .invalidDate := by decide

example :
    compensationBinding.expected
      { fixture with received := none } .individual =
      ⟨.missingEvidence, .missingEvidence⟩ := by decide

end CnLaw.Semantics.CivilCommercial.Contracts.QualificationLending
