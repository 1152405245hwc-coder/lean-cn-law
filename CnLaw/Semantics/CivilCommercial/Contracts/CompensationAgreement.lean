import Std
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 建设工程施工合同无效后的折价补偿协议

JG12：法释〔2026〕12号第12条、第23条。

S1：发包人与承包人之间的折价补偿协议。
S2：包含接受转包或者违法分包主体的三方折价补偿协议。

解释二于2026-03-17通过，2026-06-29公布，
自2026-06-30起施行。

本模块区分原施工合同无效与折价补偿协议的法律效力，
区分达成协议与提出按照协议确定权利义务的主张。

不计算折价补偿金额、固定总价比例、质量保证金，
不将第12条支持条件不成立等同于实体请求当然败诉。
-/

namespace CnLaw.Semantics.CompensationAgreement

open CnLaw
open CnLaw.LawSource
open CnLaw.Interpretation
open CnLaw.TimePeriod (Ymd)
open CnLaw.Semantics.Shared.ActionVocabulary (Action)

/-! ## 1. 版本化法源 -/

@[legal_source]
def art12p1Source : SourceText where
  provision := {
    law := .pending "construction_contract_interp2"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（二）"
    edition := "2026-03-17"
    article := .ordinary 12
    paragraph := "1"
  }
  quotation :=
    "建设工程施工合同无效，建设工程质量合格，发包人和承包人就折价补偿款达成协议，一方当事人主张按照该协议确定双方权利义务的，人民法院依法予以支持。"

@[legal_source]
def art12p2Source : SourceText where
  provision := {
    law := .pending "construction_contract_interp2"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（二）"
    edition := "2026-03-17"
    article := .ordinary 12
    paragraph := "2"
  }
  quotation :=
    "发包人、承包人与接受转包或者违法分包的单位或者个人就折价补偿款达成协议，参照前款规定处理。"

@[legal_source]
def art23p1Source : SourceText where
  provision := {
    law := .pending "construction_contract_interp2"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（二）"
    edition := "2026-03-17"
    article := .ordinary 23
    paragraph := "1"
  }
  quotation :=
    "本解释自2026年6月30日起施行。"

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
def civil793p1Source : SourceText where
  provision := {
    law := .registered "cn_03_001"
    edition := "2020-05-28"
    article := .ordinary 793
    paragraph := "1"
  }
  quotation :=
    "建设工程施工合同无效，但是建设工程经验收合格的，可以参照合同关于工程价款的约定折价补偿承包人。"

@[legal_source]
def civil465p1Source : SourceText where
  provision := {
    law := .registered "cn_03_001"
    edition := "2020-05-28"
    article := .ordinary 465
    paragraph := "1"
  }
  quotation :=
    "依法成立的合同，受法律保护。"

@[legal_source]
def interp1Art1p2Source : SourceText where
  provision := {
    law := .pending "construction_contract_interp1"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（一）"
    edition := "2020-12-25"
    article := .ordinary 1
    paragraph := "2"
  }
  quotation :=
    "承包人因转包、违法分包建设工程与他人签订的建设工程施工合同，应当依据民法典第一百五十三条第一款及第七百九十一条第二款、第三款的规定，认定无效。"

@[legal_source]
def interp1Art24p1Source : SourceText where
  provision := {
    law := .pending "construction_contract_interp1"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（一）"
    edition := "2020-12-25"
    article := .ordinary 24
    paragraph := "1"
  }
  quotation :=
    "当事人就同一建设工程订立的数份建设工程施工合同均无效，但建设工程质量合格，一方当事人请求参照实际履行的合同关于工程价款的约定折价补偿承包人的，人民法院应予支持。"

@[legal_source]
def interp1Art24p2Source : SourceText where
  provision := {
    law := .pending "construction_contract_interp1"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（一）"
    edition := "2020-12-25"
    article := .ordinary 24
    paragraph := "2"
  }
  quotation :=
    "实际履行的合同难以确定，当事人请求参照最后签订的合同关于工程价款的约定折价补偿承包人的，人民法院应予支持。"

/-! ## 2. 法律解释 -/

def art12Reading : Reading SourceText where
  source := art12p1Source
  methods := [.literal, .systematic]
  conclusion :=
    "建设工程施工合同无效、建设工程质量合格时，发包人与承包人达成折价补偿协议，一方当事人主张按照协议确定双方权利义务的，依法予以支持；发包人、承包人与接受转包或者违法分包的单位或者个人达成折价补偿协议的，参照处理。"
  scopeNote :=
    "仅判断第12条协议路径的支持条件。区分原施工合同无效与折价补偿协议本身的法律效力，不预设具体付款义务、金额、连带责任或者其他请求的最终裁判。"
  supporting := [
    ⟨art12p2Source, .companionNorm,
      "三方折价补偿协议参照第一款处理。"⟩,
    ⟨civil793p1Source, .relatedProvision,
      "无效施工合同下折价补偿的民法典基础。"⟩,
    ⟨civil465p1Source, .relatedProvision,
      "折价补偿协议本身仍应接受依法成立及法律效力审查。"⟩,
    ⟨interp1Art1p2Source, .relatedProvision,
      "转包、违法分包施工合同无效的相关规范。"⟩,
    ⟨interp1Art24p1Source, .relatedProvision,
      "数份施工合同均无效时的另一折价补偿路径。"⟩,
    ⟨interp1Art24p2Source, .relatedProvision,
      "实际履行合同难以确定时的相关补偿规则。"⟩,
    ⟨art23p1Source, .companionNorm,
      "解释二的施行日期。"⟩,
    ⟨art23p2Source, .companionNorm,
      "新受理一审案件的时际适用范围。"⟩,
    ⟨art23p3Source, .companionNorm,
      "与此前司法解释不一致时的衔接规则。"⟩
  ]
  assumptions := [
    "一次判断针对同一争议工程及具体折价补偿协议。",
    "第二款参照第一款的施工合同无效、工程质量合格及当事人主张条件。",
    "三方协议路径要求相应三方真实达成协议，但不要求三方共同提出诉讼主张。",
    "接受转包或者违法分包为选择关系，不要求两种情形同时成立。",
    "协议可以涉及多项权利义务，不预设具体付款人或者连带责任。",
    "条文明示条件与依法支持所需的一般法律评价分别输出。"
  ]
  externalFacts := [
    "相关建设工程施工合同是否无效。",
    "建设工程质量是否合格及相应验收、鉴定等证据。",
    "相关当事人是否就同一折价补偿款达成协议。",
    "发包人、承包人及第三方的真实身份、意思表示及代理权限。",
    "第三方是否属于接受转包或者违法分包的单位或者个人。",
    "是否有相关协议当事人提出按照该协议确定权利义务的主张。",
    "折价补偿协议本身的法律效力及其他依法影响支持结论的事项。"
  ]

def temporalReading : Reading SourceText where
  source := art23p2Source
  methods := [.literal, .systematic]
  conclusion :=
    "2026年6月30日起人民法院新受理的一审建设工程施工合同纠纷案件适用解释二。"
  scopeNote :=
    "以人民法院实际受理日期为准，先核验日期合法性；不以合同订立、协议达成、起诉或者裁判日期替代受理日期。"
  supporting := [
    ⟨art23p1Source, .companionNorm,
      "施行当日属于适用范围。"⟩,
    ⟨art23p3Source, .companionNorm,
      "保留新旧解释的衔接规则。"⟩
  ]
  assumptions := [
    "日期使用共享公历Ymd。",
    "时际不适用或者未知时，不输出第12条实体支持结论。"
  ]
  externalFacts := [
    "是否属于新受理的一审建设工程施工合同纠纷案件。",
    "人民法院实际受理日期。"
  ]

/-! ## 3. 法定协议主体组合 -/

/--
表示两款规定的协议主体组合，而不是协议效力状态。

选择三方路径表示正在审查具体三方协议，
不表示三方已经达成协议。
-/
@[legal_model, legal_non_action]
inductive AgreementPath where
  | bilateral
  | tripartite
  deriving DecidableEq, Repr

@[legal_model]
def pathModel : LegalModel (List AgreementPath) where
  reading := art12Reading
  expected := [.bilateral, .tripartite]

@[legal_model]
def pathMapping :
    LegalModel.EnumerationMapping pathModel where
  entries := [
    ("发包人和承包人", [.bilateral]),
    ("发包人、承包人与接受转包或者违法分包的单位或者个人",
      [.tripartite])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := List.Perm.refl _

/--
第三方的两种法定身份依据。

单位和个人均包含在每一种身份依据内，
不因主体组织形式不同而改变本条判断。
-/
@[legal_model, legal_non_action]
inductive RecipientKind where
  | transferRecipient
  | unlawfulSubcontractRecipient
  deriving DecidableEq, Repr

@[legal_model]
def recipientKindModel :
    LegalModel (List RecipientKind) where
  reading := art12Reading
  expected := [
    .transferRecipient,
    .unlawfulSubcontractRecipient
  ]

@[legal_model]
def recipientKindMapping :
    LegalModel.EnumerationMapping recipientKindModel where
  entries := [
    ("接受转包", [.transferRecipient]),
    ("违法分包", [.unlawfulSubcontractRecipient])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := List.Perm.refl _

/-! ## 4. 法律动作与共享动作适配 -/

@[legal_model, legal_action]
inductive AgreementAction where
  | concludeAgreement
  | claimAgreement
  deriving DecidableEq, Repr

@[legal_model]
def actionModel :
    LegalModel (List AgreementAction) where
  reading := art12Reading
  expected := [
    .concludeAgreement,
    .claimAgreement
  ]

@[legal_model]
def actionMapping :
    LegalModel.EnumerationMapping actionModel where
  entries := [
    ("达成协议", [.concludeAgreement]),
    ("主张按照该协议确定双方权利义务",
      [.claimAgreement])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := List.Perm.refl _

@[legal_model]
def actionAdapter :
    LegalModel (AgreementAction → List Action) where
  reading := art12Reading
  expected := fun
    | .concludeAgreement => [.conclude]
    | .claimAgreement => [.request]

/-! ## 5. 个案事实 -/

/--
Option Bool：

* some true：已肯定认定；
* some false：已否定认定；
* none：尚未查明。

sameCompensationAgreement：
相关意思表示指向同一折价补偿协议且已经形成合意，
不是仅存在分别签署但内容不同的文件。

各 assent 字段表示有关主体参与该协议并作出相应合意，
不限定必须由本人亲笔签字。

各 claim 字段表示该主体已经提出按照本次审查的
具体折价补偿协议确定权利义务的主张。

agreementLegallyUsable：
折价补偿协议本身依法能否作为确定权利义务的依据，
是外部法律评价，不是原施工合同效力的反向复制，
也不要求另有先行确认协议效力的生效裁判。
-/
@[legal_model]
structure CaseFacts where
  path : AgreementPath
  newConstructionFirstInstance : Option Bool
  acceptedOn : Option Ymd
  constructionContractInvalid : Option Bool
  projectQualityQualified : Option Bool
  sameCompensationAgreement : Option Bool
  employerAssent : Option Bool
  contractorAssent : Option Bool
  recipientAssent : Option Bool
  transferRecipient : Option Bool
  unlawfulSubcontractRecipient : Option Bool
  employerClaim : Option Bool
  contractorClaim : Option Bool
  recipientClaim : Option Bool
  agreementLegallyUsable : Option Bool
  deriving DecidableEq, Repr

/-! ## 6. 三值证据逻辑 -/

@[legal_auxiliary "通用三值证据合取，不规定具体法律条件"]
def evidenceAnd (a b : Option Bool) : Option Bool :=
  if a = some false ∨ b = some false then
    some false
  else if a = some true ∧ b = some true then
    some true
  else
    none

@[legal_auxiliary "通用三值证据析取，不规定具体法律条件"]
def evidenceOr (a b : Option Bool) : Option Bool :=
  if a = some true ∨ b = some true then
    some true
  else if a = some false ∧ b = some false then
    some false
  else
    none

@[legal_auxiliary "三值合取成立的逻辑规格"]
theorem evidenceAnd_true_iff (a b : Option Bool) :
    evidenceAnd a b = some true ↔
      a = some true ∧ b = some true := by
  by_cases h : a = some false ∨ b = some false
  · rcases h with ha | hb
    · simp [evidenceAnd, ha]
    · simp [evidenceAnd, hb]
  · by_cases ht : a = some true ∧ b = some true
    · simp [evidenceAnd, h, ht]
    · simp [evidenceAnd, h, ht]

@[legal_auxiliary "三值析取成立的逻辑规格"]
theorem evidenceOr_true_iff (a b : Option Bool) :
    evidenceOr a b = some true ↔
      a = some true ∨ b = some true := by
  by_cases h : a = some true ∨ b = some true
  · simp [evidenceOr, h]
  · by_cases hf : a = some false ∧ b = some false
    · simp [evidenceOr, h, hf]
    · simp [evidenceOr, h, hf]

@[legal_auxiliary "三值合取左单位元"]
theorem evidenceAnd_true_left (b : Option Bool) :
    evidenceAnd (some true) b = b := by
  cases b with
  | none => rfl
  | some b => cases b <;> rfl

@[legal_auxiliary "三值合取右单位元"]
theorem evidenceAnd_true_right (a : Option Bool) :
    evidenceAnd a (some true) = a := by
  cases a with
  | none => rfl
  | some a => cases a <;> rfl

@[legal_auxiliary "三值合取左反面事实"]
theorem evidenceAnd_false_left (b : Option Bool) :
    evidenceAnd (some false) b = some false := by
  simp [evidenceAnd]

@[legal_auxiliary "三值合取右反面事实"]
theorem evidenceAnd_false_right (a : Option Bool) :
    evidenceAnd a (some false) = some false := by
  simp [evidenceAnd]

@[legal_auxiliary "三值析取右单位元"]
theorem evidenceOr_false_right (a : Option Bool) :
    evidenceOr a (some false) = a := by
  cases a with
  | none => rfl
  | some a => cases a <;> rfl

/-! ## 7. 第23条时际适用 -/

@[legal_model]
def acceptanceDateEvidence :
    Option Ymd → Option Bool
  | none => none
  | some d =>
      if d.valid then
        some (decide (20260630 ≤ d.toDay))
      else
        none

@[legal_model]
def temporalScope (f : CaseFacts) : Option Bool :=
  evidenceAnd f.newConstructionFirstInstance
    (acceptanceDateEvidence f.acceptedOn)

@[legal_model]
def temporalModel :
    LegalModel (CaseFacts → Option Bool) where
  reading := temporalReading
  expected := temporalScope

/-! ## 8. 实际主体及协议动作判断 -/

@[legal_model]
def recipientFact
    (f : CaseFacts) : RecipientKind → Option Bool
  | .transferRecipient => f.transferRecipient
  | .unlawfulSubcontractRecipient =>
      f.unlawfulSubcontractRecipient

/--
实际使用明列的第三方身份依据。

接受转包与接受违法分包之间为析取，
一项已经成立时，不因另一项未知而阻断。
-/
@[legal_model]
def recipientEvidence (f : CaseFacts) : Option Bool :=
  recipientKindModel.expected.foldr
    (fun k acc => evidenceOr (recipientFact f k) acc)
    (some false)

/--
仅判断本次所主张协议的相应主体是否达成合意。

不能把缺少第三方合意的三方协议，
自动改判为已经达成的双方协议。
-/
@[legal_model]
def partyEvidence (f : CaseFacts) : Option Bool :=
  if f.path ∈ pathModel.expected then
    match f.path with
    | .bilateral =>
        evidenceAnd f.employerAssent
          f.contractorAssent
    | .tripartite =>
        evidenceAnd f.employerAssent
          (evidenceAnd f.contractorAssent
            (evidenceAnd f.recipientAssent
              (recipientEvidence f)))
  else
    some false

/--
第二款参照第一款的主张条件，
理解为三方协议的任一相关协议当事人提出主张即可。

不要求全部协议当事人共同起诉或者共同提出主张。
-/
@[legal_model]
def claimEvidence (f : CaseFacts) : Option Bool :=
  match f.path with
  | .bilateral =>
      evidenceOr f.employerClaim f.contractorClaim
  | .tripartite =>
      evidenceOr f.employerClaim
        (evidenceOr f.contractorClaim f.recipientClaim)

@[legal_model]
def actionFact
    (f : CaseFacts) : AgreementAction → Option Bool
  | .concludeAgreement =>
      evidenceAnd f.sameCompensationAgreement
        (partyEvidence f)
  | .claimAgreement =>
      claimEvidence f

/-- 实际使用第12条的类型化动作名单。 -/
@[legal_model]
def actionsEvidence (f : CaseFacts) : Option Bool :=
  actionModel.expected.foldr
    (fun a acc => evidenceAnd (actionFact f a) acc)
    (some true)

/-! ## 9. 明示条件与依法支持 -/

@[legal_model]
def explicitEvidence (f : CaseFacts) : Option Bool :=
  evidenceAnd f.constructionContractInvalid
    (evidenceAnd f.projectQualityQualified
      (actionsEvidence f))

/--
返回：

(第23条时际适用，
 第12条明示条件，
 第12条依法支持条件)。

明示条件成立不自动消除对补偿协议自身法律效力的审查。

some false 表示存在已查明不成立的相应条件，
不是判决当事人全部实体请求败诉。

时际不适用或者未知时，两个实体判断均保留为 none。
-/
@[legal_model]
def assess (f : CaseFacts) :
    Option Bool × Option Bool × Option Bool :=
  let scope := temporalModel.expected f
  if scope = some true then
    let explicit := explicitEvidence f
    (scope, explicit,
      evidenceAnd explicit f.agreementLegallyUsable)
  else
    (scope, none, none)

@[legal_model]
def compensationModel :
    LegalModel
      (CaseFacts → Option Bool × Option Bool × Option Bool)
    where
  reading := art12Reading
  expected := assess

/-! ## 10. 全称证明：时际适用 -/

theorem art23_valid_acceptance
    (d : Ymd) (h : d.valid = true) :
    acceptanceDateEvidence (some d) =
      some (decide (20260630 ≤ d.toDay)) := by
  simp [acceptanceDateEvidence, h]

theorem art23_invalid_acceptance
    (d : Ymd) (h : d.valid = false) :
    acceptanceDateEvidence (some d) = none := by
  simp [acceptanceDateEvidence, h]

theorem art23_missing_acceptance :
    acceptanceDateEvidence none = none := by
  rfl

theorem art23_scope_iff (f : CaseFacts) :
    temporalModel.expected f = some true ↔
      f.newConstructionFirstInstance = some true ∧
      acceptanceDateEvidence f.acceptedOn = some true := by
  simp [temporalModel, temporalScope, evidenceAnd_true_iff]

theorem art23_not_new_first_instance
    (f : CaseFacts)
    (h : f.newConstructionFirstInstance = some false) :
    temporalModel.expected f = some false := by
  simp [temporalModel, temporalScope, h,
    evidenceAnd_false_left]

theorem outside_scope_no_merits
    (f : CaseFacts)
    (h : temporalModel.expected f = some false) :
    compensationModel.expected f =
      (some false, none, none) := by
  simp [compensationModel, assess, h]

theorem unknown_scope_no_merits
    (f : CaseFacts)
    (h : temporalModel.expected f = none) :
    compensationModel.expected f =
      (none, none, none) := by
  simp [compensationModel, assess, h]

/-! ## 11. 全称证明：枚举与实际模型连接 -/

theorem every_path_listed (p : AgreementPath) :
    p ∈ pathModel.expected := by
  cases p <;> decide

theorem every_recipient_kind_listed
    (k : RecipientKind) :
    k ∈ recipientKindModel.expected := by
  cases k <;> decide

theorem every_agreement_action_listed
    (a : AgreementAction) :
    a ∈ actionModel.expected := by
  cases a <;> decide

theorem conclude_action_adapter :
    actionAdapter.expected .concludeAgreement =
      [.conclude] := by
  rfl

theorem claim_action_adapter :
    actionAdapter.expected .claimAgreement =
      [.request] := by
  rfl

theorem recipientEvidence_eq (f : CaseFacts) :
    recipientEvidence f =
      evidenceOr f.transferRecipient
        f.unlawfulSubcontractRecipient := by
  change
    evidenceOr f.transferRecipient
      (evidenceOr f.unlawfulSubcontractRecipient
        (some false)) =
    evidenceOr f.transferRecipient
      f.unlawfulSubcontractRecipient
  rw [evidenceOr_false_right]

theorem recipient_qualification_iff (f : CaseFacts) :
    recipientEvidence f = some true ↔
      f.transferRecipient = some true ∨
      f.unlawfulSubcontractRecipient = some true := by
  rw [recipientEvidence_eq, evidenceOr_true_iff]

theorem actionsEvidence_eq (f : CaseFacts) :
    actionsEvidence f =
      evidenceAnd
        (actionFact f .concludeAgreement)
        (actionFact f .claimAgreement) := by
  change
    evidenceAnd (actionFact f .concludeAgreement)
      (evidenceAnd (actionFact f .claimAgreement)
        (some true)) =
    evidenceAnd (actionFact f .concludeAgreement)
      (actionFact f .claimAgreement)
  rw [evidenceAnd_true_right]

theorem bilateral_party_evidence
    (f : CaseFacts) (hp : f.path = .bilateral) :
    partyEvidence f =
      evidenceAnd f.employerAssent
        f.contractorAssent := by
  simp [partyEvidence, every_path_listed, hp]

theorem tripartite_party_evidence
    (f : CaseFacts) (hp : f.path = .tripartite) :
    partyEvidence f =
      evidenceAnd f.employerAssent
        (evidenceAnd f.contractorAssent
          (evidenceAnd f.recipientAssent
            (recipientEvidence f))) := by
  simp [partyEvidence, every_path_listed, hp]

theorem bilateral_claim_iff
    (f : CaseFacts) (hp : f.path = .bilateral) :
    claimEvidence f = some true ↔
      f.employerClaim = some true ∨
      f.contractorClaim = some true := by
  simp [claimEvidence, hp, evidenceOr_true_iff]

theorem tripartite_claim_iff
    (f : CaseFacts) (hp : f.path = .tripartite) :
    claimEvidence f = some true ↔
      f.employerClaim = some true ∨
      f.contractorClaim = some true ∨
      f.recipientClaim = some true := by
  simp [claimEvidence, hp, evidenceOr_true_iff]

/-! ## 12. 全称证明：两款明示条件 -/

theorem art12p1_explicit_iff
    (f : CaseFacts)
    (hp : f.path = .bilateral)
    (hs : temporalModel.expected f = some true) :
    (compensationModel.expected f).2.1 = some true ↔
      f.constructionContractInvalid = some true ∧
      f.projectQualityQualified = some true ∧
      f.sameCompensationAgreement = some true ∧
      f.employerAssent = some true ∧
      f.contractorAssent = some true ∧
      (f.employerClaim = some true ∨
        f.contractorClaim = some true) := by
  simp [compensationModel, assess, hs,
    explicitEvidence, actionsEvidence_eq, actionFact,
    bilateral_party_evidence f hp,
    claimEvidence, hp,
    evidenceAnd_true_iff, evidenceOr_true_iff,
    and_assoc]

theorem art12p2_explicit_iff
    (f : CaseFacts)
    (hp : f.path = .tripartite)
    (hs : temporalModel.expected f = some true) :
    (compensationModel.expected f).2.1 = some true ↔
      f.constructionContractInvalid = some true ∧
      f.projectQualityQualified = some true ∧
      f.sameCompensationAgreement = some true ∧
      f.employerAssent = some true ∧
      f.contractorAssent = some true ∧
      f.recipientAssent = some true ∧
      (f.transferRecipient = some true ∨
        f.unlawfulSubcontractRecipient = some true) ∧
      (f.employerClaim = some true ∨
        f.contractorClaim = some true ∨
        f.recipientClaim = some true) := by
  simp [compensationModel, assess, hs,
    explicitEvidence, actionsEvidence_eq, actionFact,
    tripartite_party_evidence f hp,
    recipientEvidence_eq, claimEvidence, hp,
    evidenceAnd_true_iff, evidenceOr_true_iff,
    and_assoc]

/-! ## 13. 全称证明：依法支持与保留审查 -/

theorem explicit_projection
    (f : CaseFacts)
    (hs : temporalModel.expected f = some true) :
    (compensationModel.expected f).2.1 =
      explicitEvidence f := by
  simp [compensationModel, assess, hs]

theorem lawful_support_iff (f : CaseFacts) :
    (compensationModel.expected f).2.2 = some true ↔
      temporalModel.expected f = some true ∧
      explicitEvidence f = some true ∧
      f.agreementLegallyUsable = some true := by
  by_cases hs : temporalModel.expected f = some true
  · simp [compensationModel, assess, hs,
      evidenceAnd_true_iff]
  · simp [compensationModel, assess, hs]

theorem explicit_conditions_preserve_legal_review
    (f : CaseFacts)
    (hs : temporalModel.expected f = some true)
    (he : explicitEvidence f = some true) :
    compensationModel.expected f =
      (some true, some true, f.agreementLegallyUsable) := by
  simp [compensationModel, assess, hs, he,
    evidenceAnd_true_left]

theorem construction_invalidity_required
    (f : CaseFacts)
    (hs : (compensationModel.expected f).2.2 = some true) :
    f.constructionContractInvalid = some true := by
  have he := ((lawful_support_iff f).mp hs).2.1
  exact ((evidenceAnd_true_iff _ _).mp he).1

theorem qualified_quality_required
    (f : CaseFacts)
    (hs : (compensationModel.expected f).2.2 = some true) :
    f.projectQualityQualified = some true := by
  have he := ((lawful_support_iff f).mp hs).2.1
  have hq := ((evidenceAnd_true_iff _ _).mp he).2
  exact ((evidenceAnd_true_iff _ _).mp hq).1

theorem supported_requires_operative_agreement
    (f : CaseFacts)
    (hs : (compensationModel.expected f).2.2 = some true) :
    f.agreementLegallyUsable = some true :=
  ((lawful_support_iff f).mp hs).2.2

theorem unknown_agreement_effect_not_support
    (f : CaseFacts)
    (h : f.agreementLegallyUsable = none) :
    (compensationModel.expected f).2.2 ≠ some true := by
  intro hs
  have he := supported_requires_operative_agreement f hs
  rw [h] at he
  contradiction

theorem tripartite_missing_party_refutes
    (f : CaseFacts)
    (hp : f.path = .tripartite)
    (hs : temporalModel.expected f = some true)
    (hm :
      f.employerAssent = some false ∨
      f.contractorAssent = some false ∨
      f.recipientAssent = some false) :
    compensationModel.expected f =
      (some true, some false, some false) := by
  rcases hm with he | hc | hr
  · simp [compensationModel, assess, hs,
      explicitEvidence, actionsEvidence_eq, actionFact,
      tripartite_party_evidence f hp, he,
      evidenceAnd_false_left, evidenceAnd_false_right]
  · simp [compensationModel, assess, hs,
      explicitEvidence, actionsEvidence_eq, actionFact,
      tripartite_party_evidence f hp, hc,
      evidenceAnd_false_left, evidenceAnd_false_right]
  · simp [compensationModel, assess, hs,
      explicitEvidence, actionsEvidence_eq, actionFact,
      tripartite_party_evidence f hp, hr,
      evidenceAnd_false_left, evidenceAnd_false_right]

theorem no_claim_refutes_special_path
    (f : CaseFacts)
    (hs : temporalModel.expected f = some true)
    (hc : claimEvidence f = some false) :
    compensationModel.expected f =
      (some true, some false, some false) := by
  simp [compensationModel, assess, hs,
    explicitEvidence, actionsEvidence_eq, actionFact, hc,
    evidenceAnd_false_left, evidenceAnd_false_right]

theorem tripartite_unknown_recipient_assent
    (f : CaseFacts)
    (hp : f.path = .tripartite)
    (hs : temporalModel.expected f = some true)
    (hi : f.constructionContractInvalid = some true)
    (hq : f.projectQualityQualified = some true)
    (ha : f.sameCompensationAgreement = some true)
    (he : f.employerAssent = some true)
    (hc : f.contractorAssent = some true)
    (hk : recipientEvidence f = some true)
    (hr : f.recipientAssent = none)
    (hclaim : claimEvidence f = some true)
    (hu : f.agreementLegallyUsable = some true) :
    compensationModel.expected f =
      (some true, none, none) := by
  simp [compensationModel, assess, hs,
    explicitEvidence, actionsEvidence_eq, actionFact,
    tripartite_party_evidence f hp,
    hi, hq, ha, he, hc, hk, hr, hclaim, hu,
    evidenceAnd_true_left, evidenceAnd_true_right]

theorem bound_model_is_actual_assessment
    (f : CaseFacts) :
    compensationModel.expected f = assess f := by
  rfl

/-! ## 14. JG12-S1：双方协议及单方主张 -/

example :
    let f : CaseFacts := {
      path := .bilateral
      newConstructionFirstInstance := some true
      acceptedOn := some ⟨2026, 6, 30⟩
      constructionContractInvalid := some true
      projectQualityQualified := some true
      sameCompensationAgreement := some true
      employerAssent := some true
      contractorAssent := some true
      recipientAssent := none
      transferRecipient := none
      unlawfulSubcontractRecipient := none
      employerClaim := some true
      contractorClaim := some false
      recipientClaim := none
      agreementLegallyUsable := some true
    }
    compensationModel.expected f =
      (some true, some true, some true) ∧
    compensationModel.expected {
      f with
      employerClaim := some false
      contractorClaim := some true
    } = (some true, some true, some true) ∧
    compensationModel.expected {
      f with employerClaim := some false
    } = (some true, some false, some false) ∧
    compensationModel.expected {
      f with employerClaim := none
    } = (some true, none, none) ∧
    compensationModel.expected {
      f with constructionContractInvalid := some false
    } = (some true, some false, some false) ∧
    compensationModel.expected {
      f with constructionContractInvalid := none
    } = (some true, none, none) ∧
    compensationModel.expected {
      f with projectQualityQualified := some false
    } = (some true, some false, some false) ∧
    compensationModel.expected {
      f with projectQualityQualified := none
    } = (some true, none, none) ∧
    compensationModel.expected {
      f with sameCompensationAgreement := some false
    } = (some true, some false, some false) ∧
    compensationModel.expected {
      f with sameCompensationAgreement := none
    } = (some true, none, none) := by
  dsimp only
  exact ⟨rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl⟩

/-! ## 15. JG12-S2：三方协议与缺失条件 -/

example :
    let f : CaseFacts := {
      path := .tripartite
      newConstructionFirstInstance := some true
      acceptedOn := some ⟨2026, 6, 30⟩
      constructionContractInvalid := some true
      projectQualityQualified := some true
      sameCompensationAgreement := some true
      employerAssent := some true
      contractorAssent := some true
      recipientAssent := some true
      transferRecipient := some true
      unlawfulSubcontractRecipient := some false
      employerClaim := some false
      contractorClaim := some false
      recipientClaim := some true
      agreementLegallyUsable := some true
    }
    compensationModel.expected f =
      (some true, some true, some true) ∧
    compensationModel.expected {
      f with
      transferRecipient := some false
      unlawfulSubcontractRecipient := some true
    } = (some true, some true, some true) ∧
    compensationModel.expected {
      f with unlawfulSubcontractRecipient := none
    } = (some true, some true, some true) ∧
    compensationModel.expected {
      f with unlawfulSubcontractRecipient := some true
    } = (some true, some true, some true) ∧
    compensationModel.expected {
      f with employerAssent := some false
    } = (some true, some false, some false) ∧
    compensationModel.expected {
      f with contractorAssent := some false
    } = (some true, some false, some false) ∧
    compensationModel.expected {
      f with recipientAssent := some false
    } = (some true, some false, some false) ∧
    compensationModel.expected {
      f with recipientAssent := none
    } = (some true, none, none) ∧
    compensationModel.expected {
      f with transferRecipient := some false
    } = (some true, some false, some false) ∧
    compensationModel.expected {
      f with transferRecipient := none
    } = (some true, none, none) ∧
    compensationModel.expected {
      f with recipientClaim := some false
    } = (some true, some false, some false) ∧
    compensationModel.expected {
      f with recipientClaim := none
    } = (some true, none, none) ∧
    compensationModel.expected {
      f with
      employerClaim := some true
      recipientClaim := some false
    } = (some true, some true, some true) ∧
    compensationModel.expected {
      f with
      contractorClaim := some true
      recipientClaim := some false
    } = (some true, some true, some true) ∧
    compensationModel.expected {
      f with
      recipientAssent := some false
      transferRecipient := none
    } = (some true, some false, some false) := by
  dsimp only
  exact ⟨rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl⟩

/-! ## 16. 原施工合同与补偿协议效力对照 -/

example :
    let f : CaseFacts := {
      path := .bilateral
      newConstructionFirstInstance := some true
      acceptedOn := some ⟨2026, 6, 30⟩
      constructionContractInvalid := some true
      projectQualityQualified := some true
      sameCompensationAgreement := some true
      employerAssent := some true
      contractorAssent := some true
      recipientAssent := none
      transferRecipient := none
      unlawfulSubcontractRecipient := none
      employerClaim := some true
      contractorClaim := some false
      recipientClaim := none
      agreementLegallyUsable := some true
    }
    compensationModel.expected f =
      (some true, some true, some true) ∧
    compensationModel.expected {
      f with agreementLegallyUsable := some false
    } = (some true, some true, some false) ∧
    compensationModel.expected {
      f with agreementLegallyUsable := none
    } = (some true, some true, none) := by
  dsimp only
  exact ⟨rfl, rfl, rfl⟩

/-! ## 17. 第23条日期及案件类型边界 -/

example :
    let f : CaseFacts := {
      path := .bilateral
      newConstructionFirstInstance := some true
      acceptedOn := some ⟨2026, 6, 30⟩
      constructionContractInvalid := some true
      projectQualityQualified := some true
      sameCompensationAgreement := some true
      employerAssent := some true
      contractorAssent := some true
      recipientAssent := none
      transferRecipient := none
      unlawfulSubcontractRecipient := none
      employerClaim := some true
      contractorClaim := some false
      recipientClaim := none
      agreementLegallyUsable := some true
    }
    compensationModel.expected {
      f with acceptedOn := some ⟨2026, 6, 29⟩
    } = (some false, none, none) ∧
    compensationModel.expected f =
      (some true, some true, some true) ∧
    compensationModel.expected {
      f with acceptedOn := some ⟨2026, 7, 1⟩
    } = (some true, some true, some true) ∧
    compensationModel.expected {
      f with acceptedOn := none
    } = (none, none, none) ∧
    compensationModel.expected {
      f with acceptedOn := some ⟨2026, 6, 31⟩
    } = (none, none, none) ∧
    compensationModel.expected {
      f with acceptedOn := some ⟨2026, 2, 29⟩
    } = (none, none, none) ∧
    compensationModel.expected {
      f with newConstructionFirstInstance := some false
    } = (some false, none, none) ∧
    compensationModel.expected {
      f with newConstructionFirstInstance := none
    } = (none, none, none) := by
  dsimp only
  exact ⟨rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩

/-! ## 18. 法源词项与枚举值的内核锚定 -/

example :
    pathMapping.entries = [
      ("发包人和承包人", [.bilateral]),
      ("发包人、承包人与接受转包或者违法分包的单位或者个人",
        [.tripartite])
    ] := by
  rfl

example :
    recipientKindMapping.entries = [
      ("接受转包", [.transferRecipient]),
      ("违法分包", [.unlawfulSubcontractRecipient])
    ] := by
  rfl

example :
    actionMapping.entries = [
      ("达成协议", [.concludeAgreement]),
      ("主张按照该协议确定双方权利义务",
        [.claimAgreement])
    ] := by
  rfl

example :
    pathModel.expected =
      [.bilateral, .tripartite] ∧
    recipientKindModel.expected =
      [.transferRecipient, .unlawfulSubcontractRecipient] ∧
    actionModel.expected =
      [.concludeAgreement, .claimAgreement] := by
  exact ⟨rfl, rfl, rfl⟩

end CnLaw.Semantics.CompensationAgreement
