import Std
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 资质借用情形下发包人的折价补偿责任

法释〔2026〕12号第4条、第23条。

JG4-S1：发包人订约时不知道且不应当知道资质借用，
限定以施工合同直接约束借用方与发包人为由提出的请求。

JG4-S2：借用方证明发包人订约时知道或者应当知道，
区分第三人参加诉讼的途径，并保留付款及施工事实的综合审查。

解释二版别：2026-03-17；施行：2026-06-30。
民法典版别：2020-05-28；施行：2021-01-01。
解释一版别：2020-12-25；施行：2021-01-01。

不判断第3条内部补偿、第6条转包及违法分包、
第7条代位权，不计算折价补偿金额。
-/

namespace CnLaw.Semantics.QualificationEmployer

open CnLaw
open CnLaw.LawSource
open CnLaw.Interpretation
open CnLaw.TimePeriod
open CnLaw.Semantics.Shared.ActionVocabulary (Action)

/-! ## 1. 版本化法源 -/

@[legal_source]
def art4p1Source : SourceText where
  provision := {
    law := .pending "construction_contract_interp2"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（二）"
    edition := "2026-03-17"
    article := .ordinary 4
    paragraph := "1"
  }
  quotation :=
    "借用资质的单位或者个人以出借资质的建筑施工企业名义与发包人订立建设工程施工合同，发包人订立合同时不知道且不应当知道资质借用情形，借用资质的单位或者个人以该合同直接约束自己和发包人为由请求发包人支付折价补偿款的，人民法院不予支持。"

@[legal_source]
def art4p2Source : SourceText where
  provision := {
    law := .pending "construction_contract_interp2"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（二）"
    edition := "2026-03-17"
    article := .ordinary 4
    paragraph := "2"
  }
  quotation :=
    "借用资质的单位或者个人提供证据证明发包人订立合同时知道或者应当知道资质借用情形，就其施工的工程向发包人请求支付折价补偿款的，人民法院应当通知出借资质的建筑施工企业作为第三人参加诉讼或者同意其申请作为第三人参加诉讼，并根据发包人支付价款、借用资质的单位或者个人施工相关情况，判决发包人向借用资质的单位或者个人承担责任。"

@[legal_source]
def art23p1Source : SourceText where
  provision := {
    law := .pending "construction_contract_interp2"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（二）"
    edition := "2026-03-17"
    article := .ordinary 23
    paragraph := "1"
  }
  quotation := "本解释自2026年6月30日起施行。"

@[legal_source]
def art23p2Source : SourceText where
  provision := {
    law := .pending "construction_contract_interp2"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（二）"
    edition := "2026-03-17"
    article := .ordinary 23
    paragraph := "2"
  }
  quotation :=
    "本解释施行后，人民法院新受理的一审建设工程施工合同纠纷案件，适用本解释。"

@[legal_source]
def art23p3Source : SourceText where
  provision := {
    law := .pending "construction_contract_interp2"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（二）"
    edition := "2026-03-17"
    article := .ordinary 23
    paragraph := "3"
  }
  quotation :=
    "本解释施行后，最高人民法院以前发布的司法解释与本解释不一致的，以本解释为准。"

@[legal_source]
def art465p2Source : SourceText where
  provision := {
    law := .registered "cn_03_001"
    edition := "2020-05-28"
    article := .ordinary 465
    paragraph := "2"
  }
  quotation :=
    "依法成立的合同，仅对当事人具有法律约束力，但是法律另有规定的除外。"

@[legal_source]
def art793p1Source : SourceText where
  provision := {
    law := .registered "cn_03_001"
    edition := "2020-05-28"
    article := .ordinary 793
    paragraph := "1"
  }
  quotation :=
    "建设工程施工合同无效，但是建设工程经验收合格的，可以参照合同关于工程价款的约定折价补偿承包人。"

@[legal_source]
def interp1Art1p1Source : SourceText where
  provision := {
    law := .pending "construction_contract_interp1"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（一）"
    edition := "2020-12-25"
    article := .ordinary 1
    paragraph := "1"
  }
  quotation :=
    "建设工程施工合同具有下列情形之一的，应当依据民法典第一百五十三条第一款的规定，认定无效：\n" ++
    "（一）承包人未取得建筑业企业资质或者超越资质等级的；\n" ++
    "（二）没有资质的实际施工人借用有资质的建筑施工企业名义的；\n" ++
    "（三）建设工程必须进行招标而未招标或者中标无效的。"

/-! ## 2. 法定明列条件与第三人参加途径 -/

/-- 订约时知情的两种法定事实基础，不是法律动作。 -/
@[legal_model, legal_non_action]
inductive KnowledgeBasis where
  | actualKnowledge
  | constructiveKnowledge
  deriving Repr, DecidableEq

def knowledgeReading : Reading SourceText where
  source := art4p2Source
  methods := [.literal, .systematic]
  conclusion :=
    "实际知道与应当知道分别核验，任一经证明即可满足第二款知情条件。"
  scopeNote :=
    "只判断订约时的知情状态，不以订约后知情替代。"
  supporting := [
    {
      source := art4p1Source
      role := .companionNorm
      scopeNote := "第一款要求不知道且不应当知道。"
    }
  ]
  externalFacts := [
    "借用方就发包人订约时实际知道或者应当知道提供的证据",
    "法院对相关事实及证据的认定"
  ]

@[legal_model]
def knowledgeList : LegalModel (List KnowledgeBasis) where
  reading := knowledgeReading
  expected := [.actualKnowledge, .constructiveKnowledge]

@[legal_model]
def knowledgeMapping :
    LegalModel.EnumerationMapping knowledgeList where
  entries := [
    ("知道", [.actualKnowledge]),
    ("应当知道", [.constructiveKnowledge])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by
    exact List.Perm.refl _

/-- 法院使出借资质企业作为第三人参加诉讼的两种途径。 -/
@[legal_model, legal_action]
inductive ParticipationRoute where
  | courtNotification
  | grantApplication
  deriving Repr, DecidableEq

def participationReading : Reading SourceText where
  source := art4p2Source
  methods := [.literal, .systematic]
  conclusion :=
    "第三人参加诉讼应通过法院通知或者法院同意出借企业申请的途径实现。"
  scopeNote :=
    "同意申请路径以存在该企业的申请为前提；不要求两种途径累计实施。"
  externalFacts := [
    "出借资质的建筑施工企业是否申请作为第三人参加诉讼",
    "法院是否已经完成相应程序"
  ]

@[legal_model]
def participationList : LegalModel (List ParticipationRoute) where
  reading := participationReading
  expected := [.courtNotification, .grantApplication]

@[legal_model]
def participationMapping :
    LegalModel.EnumerationMapping participationList where
  entries := [
    ("通知出借资质的建筑施工企业作为第三人参加诉讼",
      [.courtNotification]),
    ("同意其申请作为第三人参加诉讼",
      [.grantApplication])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by
    exact List.Perm.refl _

/-- 共享动作仅表示法院实施通知或者同意申请的抽象行为。 -/
@[legal_model]
def participationActionAdapter :
    LegalModel (ParticipationRoute → List Action) where
  reading := participationReading
  expected := fun route =>
    match route with
    | .courtNotification => [.convey]
    | .grantApplication => [.approve]

/-- 第二款明确要求审查的事实领域，不是法律动作。 -/
@[legal_model, legal_non_action]
inductive ReviewFactor where
  | employerPayment
  | constructionCircumstances
  deriving Repr, DecidableEq

def factorReading : Reading SourceText where
  source := art4p2Source
  methods := [.literal, .systematic, .purposive]
  conclusion :=
    "付款情况与施工相关情况均应进入发包人责任的综合审查。"
  scopeNote :=
    "不把两个领域解释为封闭证据清单，也不从单一事实推导责任金额。"
  supporting := [
    {
      source := art793p1Source
      role := .relatedProvision
      scopeNote := "无效施工合同折价补偿的一般规范背景。"
    }
  ]
  externalFacts := [
    "发包人向出借企业及借用方实际支付价款的情况",
    "借用方及出借企业实际施工的情况",
    "工程质量、结算及其他依法相关事实"
  ]

@[legal_model]
def factorList : LegalModel (List ReviewFactor) where
  reading := factorReading
  expected := [.employerPayment, .constructionCircumstances]

@[legal_model]
def factorMapping :
    LegalModel.EnumerationMapping factorList where
  entries := [
    ("发包人支付价款", [.employerPayment]),
    ("借用资质的单位或者个人施工相关情况",
      [.constructionCircumstances])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by
    exact List.Perm.refl _

/-! ## 3. 个案事实与三值证据 -/

/--
`some true` 表示事实已经证实；
`some false` 表示事实不成立已经查明；
`none` 表示事实尚未查明。

`namedQualificationContract` 包含借用资质主体、出借企业、
以该企业名义与发包人订立施工合同的事实。

`ownWorkClaim` 描述请求所指向的工程范围，
不代替对实际施工事实的审查。

付款字段仅记录是否发生相应付款，不表示付清。
施工字段仅记录是否存在相应施工，不表示施工比例或质量合格。
-/
@[legal_model]
structure CaseFacts where
  newConstructionFirstInstance : Option Bool
  acceptedOn : Option Ymd
  namedQualificationContract : Option Bool
  compensationClaimAgainstEmployer : Option Bool
  directBindingGround : Option Bool
  ownWorkClaim : Option Bool
  actualKnowledgeAtContract : Option Bool
  constructiveKnowledgeAtContract : Option Bool
  lenderParticipationApplication : Option Bool
  employerPaidLender : Option Bool
  employerPaidBorrower : Option Bool
  borrowerPerformedWork : Option Bool
  lenderPerformedWork : Option Bool
  deriving Repr, DecidableEq

@[legal_auxiliary "通用三值证据合取，不独立规定法律构成要件"]
def both (a b : Option Bool) : Option Bool :=
  match a with
  | some false => some false
  | some true => b
  | none =>
    match b with
    | some false => some false
    | _ => none

@[legal_auxiliary "通用三值证据析取，不独立规定法律构成要件"]
def either (a b : Option Bool) : Option Bool :=
  match a with
  | some true => some true
  | some false => b
  | none =>
    match b with
    | some true => some true
    | _ => none

@[legal_auxiliary "通用三值证据否定，保留未知"]
def negateEvidence : Option Bool → Option Bool
  | some b => some (!b)
  | none => none

@[legal_auxiliary "三值析取的纯逻辑单位元性质"]
theorem either_false_right (a : Option Bool) :
    either a (some false) = a := by
  cases a with
  | none => rfl
  | some b => cases b <;> rfl

@[legal_model]
def knowledgeFact (f : CaseFacts) :
    KnowledgeBasis → Option Bool
  | .actualKnowledge => f.actualKnowledgeAtContract
  | .constructiveKnowledge =>
      f.constructiveKnowledgeAtContract

/-- 实际使用法定明列的知情基础。 -/
@[legal_model]
def knowledgeEvidence (f : CaseFacts) : Option Bool :=
  knowledgeList.expected.foldr
    (fun basis acc => either (knowledgeFact f basis) acc)
    (some false)

@[legal_model]
def participationEvidence (f : CaseFacts) :
    ParticipationRoute → Option Bool
  | .courtNotification => some true
  | .grantApplication => f.lenderParticipationApplication

/--
第一项为向出借方付款或借用方施工证据，
第二项为向借用方付款或出借方施工证据。
具体含义由 `ReviewFactor` 决定。
-/
@[legal_model]
def factorEvidence (f : CaseFacts) :
    ReviewFactor → (Option Bool × Option Bool)
  | .employerPayment =>
      (f.employerPaidLender, f.employerPaidBorrower)
  | .constructionCircumstances =>
      (f.borrowerPerformedWork, f.lenderPerformedWork)

/-! ## 4. 第23条时际适用 -/

@[legal_model]
def applicable (f : CaseFacts) : TimeOutcome Bool :=
  match f.acceptedOn with
  | none => if f.newConstructionFirstInstance = some false then .determined false else .unknown .unverifiedFact
  | some d =>
    if !d.valid then
      .unknown .invalidDate
    else if d.lt ⟨2026, 6, 30⟩ then
      .determined false
    else
      match f.newConstructionFirstInstance with
      | none => .unknown .unverifiedFact
      | some b => .determined b

def temporalReading : Reading SourceText where
  source := art23p2Source
  methods := [.literal, .systematic]
  conclusion :=
    "2026年6月30日起新受理的一审建设工程施工合同纠纷案件适用本解释。"
  scopeNote :=
    "使用案件受理日期而非合同订立日期；不适用本解释不等于请求实体败诉。"
  supporting := [
    {
      source := art23p1Source
      role := .companionNorm
      scopeNote := "确定施行日并包含施行当日。"
    },
    {
      source := art23p3Source
      role := .companionNorm
      scopeNote := "此前司法解释不一致时的衔接规则。"
    }
  ]
  assumptions := [
    "采用共享公历日期有效性检查",
    "缺少受理日期或日期无效时保留未知"
  ]
  externalFacts := [
    "案件是否属于新受理的一审建设工程施工合同纠纷",
    "法院实际受理日期"
  ]

@[legal_model]
def temporalBinding :
    LegalModel (CaseFacts → TimeOutcome Bool) where
  reading := temporalReading
  expected := applicable

/--
通用适用域门控：
适用域外不触发该规则；适用域未知时不输出确定判断。
-/
@[legal_auxiliary "将已绑定的适用域结果传递至三值规则，不独立判断法律责任"]
def scopeGate (scope : TimeOutcome Bool)
    (result : Option Bool) : Option Bool :=
  match scope with
  | .determined true => result
  | .determined false => some false
  | .unknown _ => none

/-! ## 5. JG4-S1：限定请求理由下的不予支持 -/

/--
输出含义：
* `some true`：触发第4条第1款的不予支持规则。
* `some false`：不触发该特定规则，不代表其他请求成立。
* `none`：尚不足以确定该规则是否触发。
-/
@[legal_model]
def rejectDirectClaim (f : CaseFacts) : Option Bool :=
  scopeGate (temporalBinding.expected f)
    (both f.directBindingGround
      (both f.namedQualificationContract
        (both f.compensationClaimAgainstEmployer
          (negateEvidence (knowledgeEvidence f)))))

def art4p1Reading : Reading SourceText where
  source := art4p1Source
  methods := [.literal, .systematic]
  conclusion :=
    "订约时不知道且不应当知道资质借用的发包人，对仅以该施工合同直接约束双方为由提出的折价补偿请求，适用第一款不予支持规则。"
  scopeNote :=
    "不将第一款扩大为针对发包人的所有请求均不予支持，也不从缺少知情证据直接推定善意。"
  supporting := [
    {
      source := art4p2Source
      role := .companionNorm
      scopeNote := "区分知情时的第二款责任审查路径。"
    },
    {
      source := art465p2Source
      role := .relatedProvision
      scopeNote := "合同相对性及其法定例外。"
    },
    {
      source := interp1Art1p1Source
      role := .companionNorm
      scopeNote := "借名施工合同无效的相关规范背景。"
    },
    {
      source := art23p2Source
      role := .companionNorm
      scopeNote := "适用解释二的新受理一审边界。"
    }
  ]
  assumptions := [
    "未知事实与已经查明不成立的事实分别表示",
    "第一款仅输出特定不予支持规则是否触发"
  ]
  externalFacts := [
    "借用资质并以出借企业名义订立施工合同",
    "发包人订约时的实际知情与应知情况",
    "借用方的请求对象、请求内容及具体请求理由"
  ]

@[legal_model]
def art4p1Binding :
    LegalModel (CaseFacts → Option Bool) where
  reading := art4p1Reading
  expected := rejectDirectClaim

/-! ## 6. JG4-S2：第三人参加及责任综合审查 -/

/--
第二款程序和责任审查指令。

`participationRequired` 表示应使出借企业作为第三人参加，
不表示法院已经完成通知或者准许申请。

`responsibilityAssessmentRequired` 表示应根据有关事实裁判责任，
不表示请求金额已经得到支持。

明列的付款及施工事实以独立证据状态输出；
其他相关事实仍须由法院审查。
-/
@[legal_model]
structure ResponsibilityReview where
  participationRequired : Bool
  routeAssessments : List (ParticipationRoute × Option Bool)
  responsibilityAssessmentRequired : Bool
  factorAssessments :
    List (ReviewFactor × (Option Bool × Option Bool))
  deriving Repr, DecidableEq

@[legal_model]
def employerReviewTrigger (f : CaseFacts) : Option Bool :=
  scopeGate (temporalBinding.expected f)
    (both f.namedQualificationContract
      (both f.compensationClaimAgainstEmployer
        (both f.ownWorkClaim (knowledgeEvidence f))))

/--
仅生成第二款的程序及责任审查指令。

申请已证实时，两种途径均有事实基础；
申请被反证或尚未查明时，分别保留相应证据状态，
法院通知途径不因此消失。

不自动选择具体途径，不认定已经履行程序。
-/
@[legal_model]
def reviewInstructions (f : CaseFacts) :
    ResponsibilityReview where
  participationRequired := true
  routeAssessments :=
    participationList.expected.map
      (fun route => (route, participationEvidence f route))
  responsibilityAssessmentRequired := true
  factorAssessments :=
    factorList.expected.map
      (fun factor => (factor, factorEvidence f factor))

/--
第一项表示第二款规则的触发状态，
第二项仅在触发已经确定时提供审查指令。
-/
@[legal_model]
def reviewEmployer (f : CaseFacts) :
    Option Bool × Option ResponsibilityReview :=
  let trigger := employerReviewTrigger f
  if trigger = some true then
    (trigger, some (reviewInstructions f))
  else
    (trigger, none)

def art4p2Reading : Reading SourceText where
  source := art4p2Source
  methods := [.literal, .systematic, .purposive]
  conclusion :=
    "借用方证明发包人订约时知道或者应当知道，且就其施工的工程请求发包人支付折价补偿时，应使出借企业作为第三人参加诉讼，并综合付款及施工情况裁判责任。"
  scopeNote :=
    "第二款审查不要求援引第一款所限定的直接约束理由，不推定合同有效、发包人全额给付或者任何固定金额。"
  supporting := [
    {
      source := art4p1Source
      role := .companionNorm
      scopeNote := "区分善意情形下特定请求的不予支持。"
    },
    {
      source := art793p1Source
      role := .relatedProvision
      scopeNote := "折价补偿及质量条件的一般法律背景。"
    },
    {
      source := art465p2Source
      role := .relatedProvision
      scopeNote := "合同相对性的一般规则。"
    },
    {
      source := interp1Art1p1Source
      role := .companionNorm
      scopeNote := "不得将知情事实理解为借名施工合同当然有效。"
    },
    {
      source := art23p2Source
      role := .companionNorm
      scopeNote := "解释二的时际适用范围。"
    }
  ]
  assumptions := [
    "请求所指向的施工范围与实际施工事实分开",
    "付款发生与付款数额、付款完成程度分开",
    "责任综合审查保留司法事实认定与裁量"
  ]
  externalFacts := [
    "借用方提交并经认定的订约时知情证据",
    "借用方提出的折价补偿请求及工程范围",
    "出借企业申请作为第三人参加诉讼的事实",
    "发包人支付价款的对象、时间及实际情况",
    "借用方和出借企业施工相关事实",
    "工程质量及其他依法相关的责任判断事实"
  ]

@[legal_model]
def art4p2Binding :
    LegalModel
      (CaseFacts → Option Bool × Option ResponsibilityReview) where
  reading := art4p2Reading
  expected := reviewEmployer

/-! ## 7. 全称证明：明列映射与知情边界 -/

theorem knowledge_evidence_exact (f : CaseFacts) :
    knowledgeEvidence f =
      either f.actualKnowledgeAtContract
        f.constructiveKnowledgeAtContract := by
  change
    either f.actualKnowledgeAtContract
      (either f.constructiveKnowledgeAtContract (some false)) =
    either f.actualKnowledgeAtContract
      f.constructiveKnowledgeAtContract
  rw [either_false_right]

theorem actual_knowledge_suffices (f : CaseFacts)
    (h : f.actualKnowledgeAtContract = some true) :
    knowledgeEvidence f = some true := by
  simp [knowledge_evidence_exact, h, either]

theorem constructive_knowledge_suffices (f : CaseFacts)
    (h : f.constructiveKnowledgeAtContract = some true) :
    knowledgeEvidence f = some true := by
  rw [knowledge_evidence_exact, h]
  cases f.actualKnowledgeAtContract with
  | none => rfl
  | some b => cases b <;> rfl

theorem both_knowledge_bases_refuted (f : CaseFacts)
    (ha : f.actualKnowledgeAtContract = some false)
    (hc : f.constructiveKnowledgeAtContract = some false) :
    knowledgeEvidence f = some false := by
  simp [knowledge_evidence_exact, ha, hc, either]

theorem knowledge_missing_not_refuted (f : CaseFacts)
    (ha : f.actualKnowledgeAtContract = none)
    (hc : f.constructiveKnowledgeAtContract = some false) :
    knowledgeEvidence f = none := by
  simp [knowledge_evidence_exact, ha, hc, either]

theorem constructive_missing_not_refuted (f : CaseFacts)
    (ha : f.actualKnowledgeAtContract = some false)
    (hc : f.constructiveKnowledgeAtContract = none) :
    knowledgeEvidence f = none := by
  simp [knowledge_evidence_exact, ha, hc, either]

theorem participation_adapter_nonempty
    (route : ParticipationRoute) :
    participationActionAdapter.expected route ≠ [] := by
  cases route <;> decide

theorem participation_paths_distinct :
    participationActionAdapter.expected
        ParticipationRoute.courtNotification ≠
      participationActionAdapter.expected
        ParticipationRoute.grantApplication := by
  decide

/-! ## 8. 全称证明：时际适用 -/

theorem before_effective_date (f : CaseFacts) (d : Ymd)
    (hd : f.acceptedOn = some d)
    (hv : d.valid = true)
    (hlt : d.lt ⟨2026, 6, 30⟩ = true) :
    temporalBinding.expected f = .determined false := by
  simp [temporalBinding, applicable, hd, hv, hlt]

theorem on_or_after_effective_date (f : CaseFacts) (d : Ymd)
    (hd : f.acceptedOn = some d)
    (hv : d.valid = true)
    (hlt : d.lt ⟨2026, 6, 30⟩ = false)
    (hf : f.newConstructionFirstInstance = some true) :
    temporalBinding.expected f = .determined true := by
  simp [temporalBinding, applicable, hd, hv, hlt, hf]

theorem non_first_instance_outside_scope (f : CaseFacts) (d : Ymd)
    (hd : f.acceptedOn = some d)
    (hv : d.valid = true)
    (hlt : d.lt ⟨2026, 6, 30⟩ = false)
    (hf : f.newConstructionFirstInstance = some false) :
    temporalBinding.expected f = .determined false := by
  simp [temporalBinding, applicable, hd, hv, hlt, hf]

theorem unknown_instance_status (f : CaseFacts) (d : Ymd)
    (hd : f.acceptedOn = some d)
    (hv : d.valid = true)
    (hlt : d.lt ⟨2026, 6, 30⟩ = false)
    (hf : f.newConstructionFirstInstance = none) :
    temporalBinding.expected f = .unknown .unverifiedFact := by
  simp [temporalBinding, applicable, hd, hv, hlt, hf]

theorem missing_acceptance_date (f : CaseFacts)
    (hd : f.acceptedOn = none) :
    temporalBinding.expected f =
      (if f.newConstructionFirstInstance = some false then .determined false else .unknown .unverifiedFact) := by
  simp [temporalBinding, applicable, hd]

theorem invalid_acceptance_date (f : CaseFacts) (d : Ymd)
    (hd : f.acceptedOn = some d)
    (hv : d.valid = false) :
    temporalBinding.expected f = .unknown .invalidDate := by
  simp [temporalBinding, applicable, hd, hv]

theorem outside_scope_neither_rule_triggered (f : CaseFacts)
    (hs : temporalBinding.expected f = .determined false) :
    art4p1Binding.expected f = some false ∧
    art4p2Binding.expected f = (some false, none) := by
  constructor
  · simp [art4p1Binding, rejectDirectClaim, scopeGate, hs]
  · simp [art4p2Binding, reviewEmployer,
      employerReviewTrigger, scopeGate, hs]

theorem unknown_scope_neither_rule_determined
    (f : CaseFacts) (reason : TimeUnknownReason)
    (hs : temporalBinding.expected f = .unknown reason) :
    art4p1Binding.expected f = none ∧
    art4p2Binding.expected f = (none, none) := by
  constructor
  · simp [art4p1Binding, rejectDirectClaim, scopeGate, hs]
  · simp [art4p2Binding, reviewEmployer,
      employerReviewTrigger, scopeGate, hs]

/-! ## 9. 全称证明：JG4-S1 -/

theorem ignorant_employer_direct_claim_rejected (f : CaseFacts)
    (hs : temporalBinding.expected f = .determined true)
    (hn : f.namedQualificationContract = some true)
    (hc : f.compensationClaimAgainstEmployer = some true)
    (hd : f.directBindingGround = some true)
    (ha : f.actualKnowledgeAtContract = some false)
    (hk : f.constructiveKnowledgeAtContract = some false) :
    art4p1Binding.expected f = some true := by
  have he := both_knowledge_bases_refuted f ha hk
  simp [art4p1Binding, rejectDirectClaim, scopeGate,
    hs, hn, hc, hd, he, both, negateEvidence]

theorem different_claim_ground_not_rejected_by_p1
    (f : CaseFacts)
    (hs : temporalBinding.expected f = .determined true)
    (hd : f.directBindingGround = some false) :
    art4p1Binding.expected f = some false := by
  simp [art4p1Binding, rejectDirectClaim, scopeGate,
    hs, hd, both]

theorem unknown_knowledge_not_deemed_ignorance (f : CaseFacts)
    (hs : temporalBinding.expected f = .determined true)
    (hn : f.namedQualificationContract = some true)
    (hc : f.compensationClaimAgainstEmployer = some true)
    (hd : f.directBindingGround = some true)
    (hk : knowledgeEvidence f = none) :
    art4p1Binding.expected f = none := by
  simp [art4p1Binding, rejectDirectClaim, scopeGate,
    hs, hn, hc, hd, hk, both, negateEvidence]

theorem known_employer_not_rejected_by_p1 (f : CaseFacts)
    (hs : temporalBinding.expected f = .determined true)
    (hn : f.namedQualificationContract = some true)
    (hc : f.compensationClaimAgainstEmployer = some true)
    (hd : f.directBindingGround = some true)
    (hk : knowledgeEvidence f = some true) :
    art4p1Binding.expected f = some false := by
  simp [art4p1Binding, rejectDirectClaim, scopeGate,
    hs, hn, hc, hd, hk, both, negateEvidence]

/-! ## 10. 全称证明：JG4-S2 -/

theorem proven_knowledge_triggers_review (f : CaseFacts)
    (hs : temporalBinding.expected f = .determined true)
    (hn : f.namedQualificationContract = some true)
    (hc : f.compensationClaimAgainstEmployer = some true)
    (hw : f.ownWorkClaim = some true)
    (hk : knowledgeEvidence f = some true) :
    art4p2Binding.expected f =
      (some true, some (reviewInstructions f)) := by
  have ht : employerReviewTrigger f = some true := by
    simp [employerReviewTrigger, scopeGate,
      hs, hn, hc, hw, hk, both]
  simp [art4p2Binding, reviewEmployer, ht]

theorem unknown_knowledge_preserves_pending_review
    (f : CaseFacts)
    (hs : temporalBinding.expected f = .determined true)
    (hn : f.namedQualificationContract = some true)
    (hc : f.compensationClaimAgainstEmployer = some true)
    (hw : f.ownWorkClaim = some true)
    (hk : knowledgeEvidence f = none) :
    art4p2Binding.expected f = (none, none) := by
  have ht : employerReviewTrigger f = none := by
    simp [employerReviewTrigger, scopeGate,
      hs, hn, hc, hw, hk, both]
  simp [art4p2Binding, reviewEmployer, ht]

theorem refuted_knowledge_does_not_trigger_review
    (f : CaseFacts)
    (hs : temporalBinding.expected f = .determined true)
    (hn : f.namedQualificationContract = some true)
    (hc : f.compensationClaimAgainstEmployer = some true)
    (hw : f.ownWorkClaim = some true)
    (hk : knowledgeEvidence f = some false) :
    art4p2Binding.expected f = (some false, none) := by
  have ht : employerReviewTrigger f = some false := by
    simp [employerReviewTrigger, scopeGate,
      hs, hn, hc, hw, hk, both]
  simp [art4p2Binding, reviewEmployer, ht]

theorem own_work_claim_required (f : CaseFacts)
    (hs : temporalBinding.expected f = .determined true)
    (hn : f.namedQualificationContract = some true)
    (hc : f.compensationClaimAgainstEmployer = some true)
    (hw : f.ownWorkClaim = some false) :
    art4p2Binding.expected f = (some false, none) := by
  have ht : employerReviewTrigger f = some false := by
    simp [employerReviewTrigger, scopeGate,
      hs, hn, hc, hw, both]
  simp [art4p2Binding, reviewEmployer, ht]

theorem triggered_review_requires_participation_and_assessment
    (f : CaseFacts)
    (ht : employerReviewTrigger f = some true) :
    ∃ r : ResponsibilityReview,
      art4p2Binding.expected f = (some true, some r) ∧
      r.participationRequired = true ∧
      r.responsibilityAssessmentRequired = true := by
  refine ⟨reviewInstructions f, ?_, rfl, rfl⟩
  simp [art4p2Binding, reviewEmployer, ht]

theorem participation_routes_preserve_application_evidence
    (f : CaseFacts) :
    (reviewInstructions f).routeAssessments = [
      (.courtNotification, some true),
      (.grantApplication, f.lenderParticipationApplication)
    ] := by
  rfl

theorem assessment_preserves_both_fact_domains
    (f : CaseFacts) :
    (reviewInstructions f).factorAssessments = [
      (.employerPayment,
        (f.employerPaidLender, f.employerPaidBorrower)),
      (.constructionCircumstances,
        (f.borrowerPerformedWork, f.lenderPerformedWork))
    ] := by
  rfl

theorem application_does_not_change_substantive_factors
    (f : CaseFacts) (application : Option Bool) :
    (reviewInstructions
      { f with lenderParticipationApplication := application }
    ).factorAssessments =
      (reviewInstructions f).factorAssessments := by
  rfl

theorem payment_does_not_change_participation_routes
    (f : CaseFacts) (payment : Option Bool) :
    (reviewInstructions
      { f with employerPaidLender := payment }
    ).routeAssessments =
      (reviewInstructions f).routeAssessments := by
  rfl

theorem construction_does_not_change_participation_routes
    (f : CaseFacts) (work : Option Bool) :
    (reviewInstructions
      { f with borrowerPerformedWork := work }
    ).routeAssessments =
      (reviewInstructions f).routeAssessments := by
  rfl

theorem direct_ground_does_not_gate_p2
    (f : CaseFacts) (ground : Option Bool) :
    art4p2Binding.expected
      { f with directBindingGround := ground } =
      art4p2Binding.expected f := by
  rfl

/-! ## 11. 非空见证及反例 -/

@[legal_auxiliary "构造覆盖第二款触发条件的具体测试输入，不作为一般法律规则"]
def knownWitness : CaseFacts where
  newConstructionFirstInstance := some true
  acceptedOn := some ⟨2026, 6, 30⟩
  namedQualificationContract := some true
  compensationClaimAgainstEmployer := some true
  directBindingGround := some true
  ownWorkClaim := some true
  actualKnowledgeAtContract := some true
  constructiveKnowledgeAtContract := none
  lenderParticipationApplication := some true
  employerPaidLender := some true
  employerPaidBorrower := some false
  borrowerPerformedWork := some true
  lenderPerformedWork := none

@[legal_auxiliary "只改变订约时知情证据的第一款见证"]
def ignorantWitness : CaseFacts :=
  { knownWitness with
    actualKnowledgeAtContract := some false
    constructiveKnowledgeAtContract := some false }

@[legal_auxiliary "保留未查明知情事实的对照输入"]
def unknownWitness : CaseFacts :=
  { ignorantWitness with actualKnowledgeAtContract := none }

/-! ### 时际边界 -/

example :
    temporalBinding.expected
      { knownWitness with
        acceptedOn := some ⟨2026, 6, 29⟩ } =
      .determined false := by
  rfl

example :
    temporalBinding.expected knownWitness =
      .determined true := by
  rfl

example :
    temporalBinding.expected
      { knownWitness with
        acceptedOn := some ⟨2026, 7, 1⟩ } =
      .determined true := by
  rfl

example :
    temporalBinding.expected
      { knownWitness with acceptedOn := none } =
      .unknown .unverifiedFact := by
  rfl

example :
    temporalBinding.expected
      { knownWitness with
        acceptedOn := some ⟨2026, 6, 31⟩ } =
      .unknown .invalidDate := by
  rfl

example :
    temporalBinding.expected
      { knownWitness with
        acceptedOn := some ⟨2026, 2, 29⟩ } =
      .unknown .invalidDate := by
  rfl

example :
    temporalBinding.expected
      { knownWitness with newConstructionFirstInstance := none } =
      .unknown .unverifiedFact := by
  rfl

example :
    temporalBinding.expected
      { knownWitness with
        newConstructionFirstInstance := some false } =
      .determined false := by
  rfl

/-! ### JG4-S1：不知情、缺证、不同请求理由 -/

example :
    art4p1Binding.expected ignorantWitness = some true := by
  rfl

example :
    art4p1Binding.expected unknownWitness = none := by
  rfl

example :
    art4p1Binding.expected knownWitness = some false := by
  rfl

example :
    art4p1Binding.expected
      { ignorantWitness with directBindingGround := some false } =
      some false := by
  rfl

example :
    art4p1Binding.expected
      { ignorantWitness with directBindingGround := none } =
      none := by
  rfl

example :
    art4p1Binding.expected
      { ignorantWitness with
        compensationClaimAgainstEmployer := some false } =
      some false := by
  rfl

/-! ### JG4-S2：知道或者应知，均可触发审查 -/

example :
    (art4p2Binding.expected knownWitness).1 = some true := by
  rfl

example :
    (art4p2Binding.expected
      { knownWitness with
        actualKnowledgeAtContract := some false
        constructiveKnowledgeAtContract := some true }).1 =
      some true := by
  rfl

example :
    art4p2Binding.expected ignorantWitness =
      (some false, none) := by
  rfl

example :
    art4p2Binding.expected unknownWitness =
      (none, none) := by
  rfl

example :
    art4p2Binding.expected
      { knownWitness with ownWorkClaim := some false } =
      (some false, none) := by
  rfl

example :
    art4p2Binding.expected
      { knownWitness with ownWorkClaim := none } =
      (none, none) := by
  rfl

example :
    art4p2Binding.expected
      { knownWitness with namedQualificationContract := none } =
      (none, none) := by
  rfl

/-! ### 第三人参加的两种途径 -/

example :
    (reviewInstructions knownWitness).routeAssessments = [
      (.courtNotification, some true),
      (.grantApplication, some true)
    ] := by
  rfl

example :
    (reviewInstructions
      { knownWitness with
        lenderParticipationApplication := some false }
    ).routeAssessments = [
      (.courtNotification, some true),
      (.grantApplication, some false)
    ] := by
  rfl

example :
    (reviewInstructions
      { knownWitness with lenderParticipationApplication := none }
    ).routeAssessments = [
      (.courtNotification, some true),
      (.grantApplication, none)
    ] := by
  rfl

/-! ### 付款与施工事实的独立变化 -/

example :
    (reviewInstructions knownWitness).factorAssessments = [
      (.employerPayment, (some true, some false)),
      (.constructionCircumstances, (some true, none))
    ] := by
  rfl

example :
    (reviewInstructions
      { knownWitness with employerPaidLender := some false }
    ).factorAssessments = [
      (.employerPayment, (some false, some false)),
      (.constructionCircumstances, (some true, none))
    ] := by
  rfl

example :
    (reviewInstructions
      { knownWitness with employerPaidLender := none }
    ).factorAssessments = [
      (.employerPayment, (none, some false)),
      (.constructionCircumstances, (some true, none))
    ] := by
  rfl

example :
    (reviewInstructions
      { knownWitness with borrowerPerformedWork := some false }
    ).factorAssessments = [
      (.employerPayment, (some true, some false)),
      (.constructionCircumstances, (some false, none))
    ] := by
  rfl

example :
    (reviewInstructions
      { knownWitness with borrowerPerformedWork := none }
    ).factorAssessments = [
      (.employerPayment, (some true, some false)),
      (.constructionCircumstances, (none, none))
    ] := by
  rfl

/-!
实际施工事实尚待查明，并不取消已经触发的综合审查。
这不是对折价补偿请求金额的支持。
-/

example :
    (art4p2Binding.expected
      { knownWitness with
        borrowerPerformedWork := none
        employerPaidLender := none }).1 =
      some true := by
  rfl

/-! ## 12. 变异反例 -/

/-- 将“不知道且不应当知道”弱化为仅不知道，会改变结论。 -/
theorem actual_ignorance_alone_counterexample :
    ∃ f : CaseFacts,
      f.actualKnowledgeAtContract = some false ∧
      f.constructiveKnowledgeAtContract = some true ∧
      art4p1Binding.expected f = some false ∧
      (art4p2Binding.expected f).1 = some true := by
  refine ⟨{ knownWitness with
    actualKnowledgeAtContract := some false
    constructiveKnowledgeAtContract := some true },
    rfl, rfl, rfl, rfl⟩

/-- 将缺证替换为反证，会改变两个规则的判断结果。 -/
theorem missing_as_refuted_counterexample :
    art4p1Binding.expected unknownWitness ≠
      art4p1Binding.expected ignorantWitness ∧
    art4p2Binding.expected unknownWitness ≠
      art4p2Binding.expected ignorantWitness := by
  constructor
  · decide
  · decide

/-- 将第一款扩大至不同请求理由，会改变适用结论。 -/
theorem unrestricted_rejection_counterexample :
    art4p1Binding.expected ignorantWitness ≠
      art4p1Binding.expected
        { ignorantWitness with directBindingGround := some false } := by
  decide

/-- 忽略第三人申请事实，会丢失法定程序途径的区别。 -/
theorem application_insensitive_counterexample :
    (reviewInstructions knownWitness).routeAssessments ≠
      (reviewInstructions
        { knownWitness with
          lenderParticipationApplication := some false }
      ).routeAssessments := by
  decide

/-- 忽略付款事实会使不同付款证据错误地得到相同审查信息。 -/
theorem payment_insensitive_counterexample :
    art4p2Binding.expected knownWitness ≠
      art4p2Binding.expected
        { knownWitness with employerPaidLender := some false } := by
  decide

/-- 忽略实际施工事实会使不同施工证据错误地得到相同审查信息。 -/
theorem construction_insensitive_counterexample :
    art4p2Binding.expected knownWitness ≠
      art4p2Binding.expected
        { knownWitness with borrowerPerformedWork := some false } := by
  decide

/-- 将施行当日排除或者将施行前一日纳入，均改变适用结果。 -/
theorem effective_date_boundary_counterexample :
    temporalBinding.expected knownWitness ≠
      temporalBinding.expected
        { knownWitness with
          acceptedOn := some ⟨2026, 6, 29⟩ } := by
  decide

/-- 两款具有各自可实现的触发域，且未知域不被吞并。 -/
theorem nonvacuous_distinct_scenarios :
    (∃ f : CaseFacts,
      art4p1Binding.expected f = some true ∧
      art4p2Binding.expected f = (some false, none)) ∧
    (∃ f : CaseFacts,
      art4p1Binding.expected f = some false ∧
      (art4p2Binding.expected f).1 = some true) ∧
    (∃ f : CaseFacts,
      art4p1Binding.expected f = none ∧
      art4p2Binding.expected f = (none, none)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨ignorantWitness, rfl, rfl⟩
  · exact ⟨knownWitness, rfl, rfl⟩
  · exact ⟨unknownWitness, rfl, rfl⟩

end CnLaw.Semantics.QualificationEmployer
