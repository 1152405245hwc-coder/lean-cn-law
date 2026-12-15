import Std
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 建工资质借用：交易相对人与表见代理

JG5：法释〔2026〕12号第5条、第23条。

配套法源：
* 民法典第172条；
* 法释〔2022〕6号第28条。

解释二于2026-03-17通过，2026-06-29公布，
自2026-06-30起施行。

JG5-S1：借名采购、设备租赁等交易与相对人的责任请求。
JG5-S2：无权代理的三种情形、代理权外观及善意无过失。

本模块仅判断第5条表见代理路径的支持条件。
不处理第6条转包、违法分包，第7条代位权，
亦不确定债务金额、责任份额或者其他请求权基础。

未满足本条支持条件，不等于相对人实体请求当然败诉。
-/

namespace CnLaw.Semantics.QualificationAgency

open CnLaw
open CnLaw.LawSource
open CnLaw.Interpretation
open CnLaw.TimePeriod (Ymd)
open CnLaw.Semantics.Shared.ActionVocabulary (Action)

/-! ## 1. 版本化法源 -/

@[legal_source]
def art5Source : SourceText where
  provision := {
    law := .pending "construction_contract_interp2"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（二）"
    edition := "2026-03-17"
    article := .ordinary 5
    paragraph := "1"
  }
  quotation :=
    "借用资质的单位或者个人以出借资质的建筑施工企业名义购买建筑材料、建筑构配件和设备，租赁设备等，相对人请求该建筑施工企业承担民事责任，符合民法典第一百七十二条关于表见代理规定的，人民法院应予支持。"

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
def art172Source : SourceText where
  provision := {
    law := .registered "cn_03_001"
    edition := "2020-05-28"
    article := .ordinary 172
    paragraph := "1"
  }
  quotation :=
    "行为人没有代理权、超越代理权或者代理权终止后，仍然实施代理行为，相对人有理由相信行为人有代理权的，代理行为有效。"

@[legal_source]
def generalArt28p1Source : SourceText where
  provision := {
    law := .pending "civil_code_general_interp"
      "最高人民法院关于适用《中华人民共和国民法典》总则编若干问题的解释"
    edition := "2021-12-30"
    article := .ordinary 28
    paragraph := "1"
  }
  quotation :=
    "同时符合下列条件的，人民法院可以认定为民法典第一百七十二条规定的相对人有理由相信行为人有代理权：\n（一）存在代理权的外观；\n（二）相对人不知道行为人行为时没有代理权，且无过失。"

@[legal_source]
def generalArt28p2Source : SourceText where
  provision := {
    law := .pending "civil_code_general_interp"
      "最高人民法院关于适用《中华人民共和国民法典》总则编若干问题的解释"
    edition := "2021-12-30"
    article := .ordinary 28
    paragraph := "2"
  }
  quotation :=
    "因是否构成表见代理发生争议的，相对人应当就无权代理符合前款第一项规定的条件承担举证责任；被代理人应当就相对人不符合前款第二项规定的条件承担举证责任。"

/-! ## 2. 法律解释 -/

def art5Reading : Reading SourceText where
  source := art5Source
  methods := [.literal, .systematic, .purposive]
  conclusion :=
    "资质借用方以出借资质的建筑施工企业名义实施第5条所列或者依法属于开放列举范围的交易，相对人请求该企业承担民事责任，且符合表见代理规定时，本条支持条件成立。"
  scopeNote :=
    "不因资质借用或者借名交易事实直接推定表见代理，不将开放列举解释为封闭名单，不判断具体责任金额及其他请求权基础。"
  supporting := [
    ⟨art172Source, .relatedProvision,
      "表见代理的构成及代理行为有效的法律依据。"⟩,
    ⟨generalArt28p1Source, .authoritativeInterpretation,
      "代理权外观与相对人善意无过失的判断条件。"⟩,
    ⟨generalArt28p2Source, .authoritativeInterpretation,
      "表见代理争议中的举证责任分配。"⟩,
    ⟨art23p1Source, .companionNorm,
      "解释二的施行日期。"⟩,
    ⟨art23p2Source, .companionNorm,
      "解释二的新受理一审案件适用范围。"⟩,
    ⟨art23p3Source, .companionNorm,
      "与此前司法解释不一致时的衔接规则。"⟩
  ]
  assumptions := [
    "一次判断针对同一交易、同一资质借用关系及相对人的具体责任请求。",
    "明列交易以外的行为须由外部法律评价确定是否属于第5条的开放列举范围。",
    "事实未知与已认定不成立分别表示。",
    "第5条支持条件成立不替代对具体债务及其他抗辩的审查。"
  ]
  externalFacts := [
    "资质借用事实及借用主体类别。",
    "交易是否以同一出借资质企业名义实施。",
    "交易行为、交易对象及非明列交易的法律性质。",
    "请求人是否为该交易相对人及请求所指向的责任主体。",
    "民法典第172条表见代理构成事实。",
    "第23条规定的案件类别与法院实际受理日期。"
  ]

def art172Reading : Reading SourceText where
  source := art172Source
  methods := [.literal, .systematic]
  conclusion :=
    "没有代理权、超越代理权或者代理权终止后仍实施代理行为，相对人有理由相信行为人有代理权时，符合第172条表见代理规定。"
  scopeNote :=
    "仅判断表见代理路径；不否定有权代理、追认或者其他法律依据可能发生的效力。"
  supporting := [
    ⟨generalArt28p1Source, .authoritativeInterpretation,
      "有理由相信须结合代理权外观与相对人善意无过失认定。"⟩,
    ⟨generalArt28p2Source, .authoritativeInterpretation,
      "相对人证明代理权外观，被代理人证明相对人不符合善意无过失条件。"⟩
  ]
  assumptions := [
    "代理权状态针对争议代理行为发生时认定。",
    "证据状态为依法评价后的事实认定状态，不代表某一方是否单独提交证据。",
    "不以尚未查明善意无过失直接认定相对人有过失。",
    "举证责任产生的最终事实认定由外部依法完成。"
  ]
  externalFacts := [
    "行为人的代理权状态及实际代理行为。",
    "是否存在与具体交易对应的代理权外观。",
    "相对人在行为发生时是否不知道行为人无代理权。",
    "相对人是否无过失。"
  ]

def relianceReading : Reading SourceText where
  source := generalArt28p1Source
  methods := [.literal, .systematic]
  conclusion :=
    "代理权外观与相对人善意无过失是同时审查的条件，后者包括行为时不知道无代理权且无过失。"
  scopeNote :=
    "使用外部依法认定的事实评价，不由印章、资质借用或者交易类型单独推断合理信赖。"
  supporting := [
    ⟨art172Source, .relatedProvision,
      "有理由相信行为人有代理权的民法典依据。"⟩,
    ⟨generalArt28p2Source, .companionNorm,
      "事实认定须遵守代理权外观与善意无过失的举证责任分配。"⟩
  ]
  externalFacts := [
    "代理权外观。",
    "相对人行为时的认识及过失。"
  ]

def temporalReading : Reading SourceText where
  source := art23p2Source
  methods := [.literal, .systematic]
  conclusion :=
    "2026年6月30日及其后人民法院新受理的一审建设工程施工合同纠纷案件适用解释二。"
  scopeNote :=
    "不使用合同签订、交易发生、起诉或者裁判日期替代实际受理日期；独立买卖、租赁纠纷是否直接适用解释二的范围问题保留外部法律评价。"
  supporting := [
    ⟨art23p1Source, .companionNorm,
      "施行当日属于适用范围。"⟩,
    ⟨art23p3Source, .companionNorm,
      "保留新旧解释的衔接边界。"⟩
  ]
  assumptions := [
    "先验证公历日期是否合法，再比较受理日期。",
    "第23条范围之外不当然排除民法典第172条独立适用。"
  ]
  externalFacts := [
    "案件是否属于新受理的一审建设工程施工合同纠纷。",
    "法院实际受理日期。"
  ]

/-! ## 3. 借用主体的明列类别 -/

@[legal_model, legal_non_action]
inductive BorrowerKind where
  | organization
  | individual
  deriving DecidableEq, Repr

@[legal_model]
def borrowerList : LegalModel (List BorrowerKind) where
  reading := art5Reading
  expected := [.organization, .individual]

@[legal_model]
def borrowerMapping :
    LegalModel.EnumerationMapping borrowerList where
  entries := [
    ("借用资质的单位", [.organization]),
    ("个人", [.individual])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := List.Perm.refl _

/-! ## 4. 明列交易动作与开放列举 -/

/--
仅表示第5条明确列出的四种交易。

非明列交易在个案输入中另行表示，
不虚构第五种法定明列交易。
-/
@[legal_model, legal_action]
inductive TransactionAction where
  | purchaseMaterials
  | purchaseComponents
  | purchaseEquipment
  | leaseEquipment
  deriving DecidableEq, Repr

@[legal_model]
def transactionList :
    LegalModel (List TransactionAction) where
  reading := art5Reading
  expected := [
    .purchaseMaterials,
    .purchaseComponents,
    .purchaseEquipment,
    .leaseEquipment
  ]

@[legal_model]
def transactionMapping :
    LegalModel.EnumerationMapping transactionList where
  entries := [
    ("购买建筑材料", [.purchaseMaterials]),
    ("建筑构配件", [.purchaseComponents]),
    ("设备", [.purchaseEquipment]),
    ("租赁设备", [.leaseEquipment])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := List.Perm.refl _

/--
共享 conclude 表达订立相应交易的抽象行为成分。
不消除买卖对象与租赁行为的具体区别，
也不表示交易已经有效。
-/
@[legal_model]
def transactionAdapter :
    LegalModel (TransactionAction → List Action) where
  reading := art5Reading
  expected := fun
    | .purchaseMaterials => [.conclude]
    | .purchaseComponents => [.conclude]
    | .purchaseEquipment => [.conclude]
    | .leaseEquipment => [.conclude]

/-! ## 5. 相对人的责任请求 -/

@[legal_model, legal_action]
inductive ClaimAction where
  | requestEnterpriseResponsibility
  deriving DecidableEq, Repr

@[legal_model]
def claimList : LegalModel (List ClaimAction) where
  reading := art5Reading
  expected := [.requestEnterpriseResponsibility]

@[legal_model]
def claimMapping :
    LegalModel.EnumerationMapping claimList where
  entries := [
    ("请求该建筑施工企业承担民事责任",
      [.requestEnterpriseResponsibility])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := List.Perm.refl _

@[legal_model]
def claimAdapter :
    LegalModel (ClaimAction → List Action) where
  reading := art5Reading
  expected := fun
    | .requestEnterpriseResponsibility => [.request]

/-! ## 6. 民法典第172条明列代理权状态 -/

/--
三种代理权瑕疵状态均为第172条的明列情形。
它们属于法律状态，而非法律动作。
-/
@[legal_model, legal_non_action]
inductive AuthorityDefect where
  | absent
  | exceeded
  | terminated
  deriving DecidableEq, Repr

@[legal_model]
def authorityList :
    LegalModel (List AuthorityDefect) where
  reading := art172Reading
  expected := [.absent, .exceeded, .terminated]

@[legal_model]
def authorityMapping :
    LegalModel.EnumerationMapping authorityList where
  entries := [
    ("没有代理权", [.absent]),
    ("超越代理权", [.exceeded]),
    ("代理权终止后", [.terminated])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := List.Perm.refl _

/-! ## 7. 总则编解释第28条的并列条件 -/

@[legal_model, legal_non_action]
inductive RelianceCondition where
  | appearance
  | goodFaithWithoutFault
  deriving DecidableEq, Repr

@[legal_model]
def relianceList :
    LegalModel (List RelianceCondition) where
  reading := relianceReading
  expected := [.appearance, .goodFaithWithoutFault]

@[legal_model]
def relianceMapping :
    LegalModel.EnumerationMapping relianceList where
  entries := [
    ("存在代理权的外观", [.appearance]),
    ("相对人不知道行为人行为时没有代理权，且无过失",
      [.goodFaithWithoutFault])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := List.Perm.refl _

/-! ## 8. 个案事实与证据输入 -/

/--
Option Bool：
* some true：依法肯定认定。
* some false：依法否定认定。
* none：尚未查明。

Option (Sum α Unit)：
* some (.inl value)：已认定为具体明列类别。
* some (.inr ())：已认定不属于明列类别。
* none：尚未查明类别。

transaction 特别采用开放列举：
* some (.inl action)：明列交易。
* some (.inr (some true))：其他交易，已认定属于本条范围。
* some (.inr (some false))：其他交易，已认定不属于本条范围。
* some (.inr none)：已知为其他交易，但范围评价未定。
* none：交易类别未知。

claimantCounterparty 与 claimedAction 分别核验
请求主体及请求对象，不把任何相关人员视为交易相对人。

claimedAction 的正面值针对同一出借资质企业，
而不是任意建筑施工企业或者发包人。

unawareAtAct、withoutFault 是依法认定后的事实状态，
不要求相对人违反第28条第2款的举证责任分配，
自行证明本应由被代理人承担反证责任的事项。
-/
@[legal_model]
structure CaseFacts where
  newConstructionFirstInstance : Option Bool
  acceptedOn : Option Ymd
  borrower : Option (Sum BorrowerKind Unit)
  qualificationBorrowed : Option Bool
  inLendingEnterpriseName : Option Bool
  transaction : Option (Sum TransactionAction (Option Bool))
  claimantCounterparty : Option Bool
  claimedAction : Option (Sum ClaimAction Unit)
  authority : Option (Sum AuthorityDefect Unit)
  agencyActPerformed : Option Bool
  authorityAppearance : Option Bool
  unawareAtAct : Option Bool
  withoutFault : Option Bool
  deriving DecidableEq, Repr

/-! ## 9. 通用三值证据工具 -/

@[legal_auxiliary "通用三值证据合取，不独立规定法律条件"]
def evidenceAnd (a b : Option Bool) : Option Bool :=
  if a = some false ∨ b = some false then
    some false
  else if a = some true ∧ b = some true then
    some true
  else
    none

@[legal_auxiliary "通用三值合取的成立规格"]
theorem evidenceAnd_true_iff (a b : Option Bool) :
    evidenceAnd a b = some true ↔
      a = some true ∧ b = some true := by
  by_cases h : a = some false ∨ b = some false
  · rcases h with ha | hb
    · simp [evidenceAnd, ha]
    · simp [evidenceAnd, hb]
  · by_cases h' : a = some true ∧ b = some true
    · simp [evidenceAnd, h, h']
    · simp [evidenceAnd, h, h']

@[legal_auxiliary "通用三值合取的左单位元"]
theorem evidenceAnd_true_left (b : Option Bool) :
    evidenceAnd (some true) b = b := by
  cases b with
  | none => rfl
  | some b => cases b <;> rfl

@[legal_auxiliary "通用三值合取的右单位元"]
theorem evidenceAnd_true_right (a : Option Bool) :
    evidenceAnd a (some true) = a := by
  cases a with
  | none => rfl
  | some a => cases a <;> rfl

@[legal_auxiliary "通用三值合取的左反面事实规格"]
theorem evidenceAnd_false_left (b : Option Bool) :
    evidenceAnd (some false) b = some false := by
  simp [evidenceAnd]

@[legal_auxiliary "通用三值合取的右反面事实规格"]
theorem evidenceAnd_false_right (a : Option Bool) :
    evidenceAnd a (some false) = some false := by
  simp [evidenceAnd]

@[legal_auxiliary "通用明列成员关系与外部类别证据转换"]
def listedEvidence {α : Type} [DecidableEq α]
    (values : List α) :
    Option (Sum α Unit) → Option Bool
  | none => none
  | some (.inr ()) => some false
  | some (.inl value) =>
      some (decide (value ∈ values))

/-! ## 10. 第23条时际适用 -/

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

/-! ## 11. 第5条交易及请求范围 -/

@[legal_model]
def borrowerEvidence (f : CaseFacts) : Option Bool :=
  listedEvidence borrowerList.expected f.borrower

@[legal_model]
def transactionEvidence (f : CaseFacts) : Option Bool :=
  match f.transaction with
  | none => none
  | some (.inl action) =>
      some (decide (action ∈ transactionList.expected))
  | some (.inr assessment) => assessment

@[legal_model]
def claimEvidence (f : CaseFacts) : Option Bool :=
  listedEvidence claimList.expected f.claimedAction

/-! ## 12. 第172条及总则编解释第28条 -/

@[legal_model]
def authorityEvidence (f : CaseFacts) : Option Bool :=
  listedEvidence authorityList.expected f.authority

@[legal_model]
def relianceConditionEvidence
    (f : CaseFacts) : RelianceCondition → Option Bool
  | .appearance => f.authorityAppearance
  | .goodFaithWithoutFault =>
      evidenceAnd f.unawareAtAct f.withoutFault

/--
实际使用绑定的第28条条件名单作合取判断。
不从代理权外观自动推导善意无过失。
-/
@[legal_model]
def relianceEvidence (f : CaseFacts) : Option Bool :=
  relianceList.expected.foldr
    (fun condition result =>
      evidenceAnd
        (relianceConditionEvidence f condition)
        result)
    (some true)

@[legal_model]
def apparentAgencyEvidence (f : CaseFacts) : Option Bool :=
  evidenceAnd (authorityEvidence f)
    (evidenceAnd f.agencyActPerformed
      (relianceEvidence f))

@[legal_model]
def apparentAgencyModel :
    LegalModel (CaseFacts → Option Bool) where
  reading := art172Reading
  expected := apparentAgencyEvidence

/-! ## 13. 第5条完整支持条件 -/

@[legal_model]
def claimScopeEvidence (f : CaseFacts) : Option Bool :=
  evidenceAnd (borrowerEvidence f)
    (evidenceAnd f.qualificationBorrowed
      (evidenceAnd f.inLendingEnterpriseName
        (evidenceAnd (transactionEvidence f)
          (evidenceAnd f.claimantCounterparty
            (claimEvidence f)))))

@[legal_model]
def meritsEvidence (f : CaseFacts) : Option Bool :=
  evidenceAnd (claimScopeEvidence f)
    (apparentAgencyModel.expected f)

/--
结果为 `(第23条适用范围, 第5条支持条件)`。

(some true, some true)：本条支持条件成立。
(some true, some false)：存在已认定不成立的必要条件。
(some true, none)：本条必要事实尚未查明。
(some false, none)：超出第23条适用范围。
(none, none)：第23条适用范围尚未查明。

第二项只评价第5条表见代理责任路径。
-/
@[legal_model]
def assess (f : CaseFacts) :
    Option Bool × Option Bool :=
  let scope := temporalModel.expected f
  (scope,
    if scope = some true then
      meritsEvidence f
    else
      none)

@[legal_model]
def qualificationAgencyModel :
    LegalModel (CaseFacts → Option Bool × Option Bool) where
  reading := art5Reading
  expected := assess

/-! ## 14. 第23条全称证明 -/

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

theorem outside_scope_no_merits
    (f : CaseFacts)
    (h : temporalModel.expected f = some false) :
    qualificationAgencyModel.expected f =
      (some false, none) := by
  simp [qualificationAgencyModel, assess, h]

theorem unknown_scope_no_merits
    (f : CaseFacts)
    (h : temporalModel.expected f = none) :
    qualificationAgencyModel.expected f =
      (none, none) := by
  simp [qualificationAgencyModel, assess, h]

/-! ## 15. 明列主体、交易及请求的实际连接 -/

theorem every_listed_borrower_recognized
    (f : CaseFacts) (b : BorrowerKind) :
    borrowerEvidence {
      f with borrower := some (.inl b)
    } = some true := by
  cases b <;> rfl

theorem every_listed_transaction_recognized
    (f : CaseFacts) (a : TransactionAction) :
    transactionEvidence {
      f with transaction := some (.inl a)
    } = some true := by
  cases a <;> rfl

theorem other_transaction_external_assessment
    (f : CaseFacts) (e : Option Bool) :
    transactionEvidence {
      f with transaction := some (.inr e)
    } = e := by
  rfl

theorem unknown_transaction_not_refuted
    (f : CaseFacts) :
    transactionEvidence {
      f with transaction := none
    } = none := by
  rfl

theorem enterprise_claim_recognized
    (f : CaseFacts) :
    claimEvidence {
      f with
      claimedAction := some (.inl .requestEnterpriseResponsibility)
    } = some true := by
  rfl

theorem other_claim_outside_path
    (f : CaseFacts) :
    claimEvidence {
      f with claimedAction := some (.inr ())
    } = some false := by
  rfl

theorem transaction_shared_action
    (a : TransactionAction) :
    transactionAdapter.expected a = [.conclude] := by
  cases a <;> rfl

theorem claim_shared_action :
    claimAdapter.expected .requestEnterpriseResponsibility =
      [.request] := by
  rfl

theorem art5_claim_scope_iff
    (f : CaseFacts) :
    claimScopeEvidence f = some true ↔
      borrowerEvidence f = some true ∧
      f.qualificationBorrowed = some true ∧
      f.inLendingEnterpriseName = some true ∧
      transactionEvidence f = some true ∧
      f.claimantCounterparty = some true ∧
      claimEvidence f = some true := by
  simp [claimScopeEvidence, evidenceAnd_true_iff]

/-! ## 16. 表见代理构成的全称证明 -/

theorem every_authority_defect_recognized
    (f : CaseFacts) (a : AuthorityDefect) :
    authorityEvidence {
      f with authority := some (.inl a)
    } = some true := by
  cases a <;> rfl

theorem authority_unknown_not_refuted
    (f : CaseFacts) :
    authorityEvidence {
      f with authority := none
    } = none := by
  rfl

theorem authority_outside_art172
    (f : CaseFacts) :
    authorityEvidence {
      f with authority := some (.inr ())
    } = some false := by
  rfl

theorem reliance_components (f : CaseFacts) :
    relianceEvidence f =
      evidenceAnd f.authorityAppearance
        (evidenceAnd f.unawareAtAct f.withoutFault) := by
  simp [
    relianceEvidence,
    relianceList,
    relianceConditionEvidence,
    evidenceAnd_true_right
  ]

theorem reliance_support_iff (f : CaseFacts) :
    relianceEvidence f = some true ↔
      f.authorityAppearance = some true ∧
      f.unawareAtAct = some true ∧
      f.withoutFault = some true := by
  rw [reliance_components]
  simp [evidenceAnd_true_iff]

theorem art172_support_iff (f : CaseFacts) :
    apparentAgencyModel.expected f = some true ↔
      authorityEvidence f = some true ∧
      f.agencyActPerformed = some true ∧
      f.authorityAppearance = some true ∧
      f.unawareAtAct = some true ∧
      f.withoutFault = some true := by
  simp [
    apparentAgencyModel,
    apparentAgencyEvidence,
    evidenceAnd_true_iff,
    reliance_support_iff
  ]

theorem appearance_refuted
    (f : CaseFacts)
    (h : f.authorityAppearance = some false) :
    apparentAgencyModel.expected f = some false := by
  simp [
    apparentAgencyModel,
    apparentAgencyEvidence,
    reliance_components,
    h,
    evidenceAnd_false_left,
    evidenceAnd_false_right
  ]

theorem knowledge_of_no_authority_refutes
    (f : CaseFacts)
    (h : f.unawareAtAct = some false) :
    apparentAgencyModel.expected f = some false := by
  simp [
    apparentAgencyModel,
    apparentAgencyEvidence,
    reliance_components,
    h,
    evidenceAnd_false_left,
    evidenceAnd_false_right
  ]

theorem counterparty_fault_refutes
    (f : CaseFacts)
    (h : f.withoutFault = some false) :
    apparentAgencyModel.expected f = some false := by
  simp [
    apparentAgencyModel,
    apparentAgencyEvidence,
    reliance_components,
    h,
    evidenceAnd_false_right
  ]

theorem unknown_fault_with_other_conditions
    (f : CaseFacts)
    (ha : authorityEvidence f = some true)
    (hp : f.agencyActPerformed = some true)
    (he : f.authorityAppearance = some true)
    (hu : f.unawareAtAct = some true)
    (hf : f.withoutFault = none) :
    apparentAgencyModel.expected f = none := by
  simp [
    apparentAgencyModel,
    apparentAgencyEvidence,
    reliance_components,
    ha, hp, he, hu, hf,
    evidenceAnd_true_left
  ]

theorem unknown_appearance_cannot_establish
    (f : CaseFacts)
    (h : f.authorityAppearance = none) :
    apparentAgencyModel.expected f ≠ some true := by
  intro hs
  have he := ((art172_support_iff f).mp hs).2.2.1
  rw [h] at he
  contradiction

/-! ## 17. 第5条完整支持条件全称证明 -/

theorem art5_support_iff (f : CaseFacts) :
    (qualificationAgencyModel.expected f).2 = some true ↔
      temporalModel.expected f = some true ∧
      claimScopeEvidence f = some true ∧
      apparentAgencyModel.expected f = some true := by
  by_cases h : temporalModel.expected f = some true
  · simp [
      qualificationAgencyModel,
      assess,
      h,
      meritsEvidence,
      evidenceAnd_true_iff
    ]
  · simp [qualificationAgencyModel, assess, h]

theorem supported_requires_borrowing
    (f : CaseFacts)
    (h : (qualificationAgencyModel.expected f).2 = some true) :
    f.qualificationBorrowed = some true := by
  have hs := ((art5_support_iff f).mp h).2.1
  exact ((art5_claim_scope_iff f).mp hs).2.1

theorem supported_requires_counterparty
    (f : CaseFacts)
    (h : (qualificationAgencyModel.expected f).2 = some true) :
    f.claimantCounterparty = some true := by
  have hs := ((art5_support_iff f).mp h).2.1
  exact ((art5_claim_scope_iff f).mp hs).2.2.2.2.1

theorem supported_requires_reasonable_reliance
    (f : CaseFacts)
    (h : (qualificationAgencyModel.expected f).2 = some true) :
    f.authorityAppearance = some true ∧
      f.unawareAtAct = some true ∧
      f.withoutFault = some true := by
  have ha := ((art5_support_iff f).mp h).2.2
  exact ((art172_support_iff f).mp ha).2.2

theorem qualified_scope_preserves_agency_result
    (f : CaseFacts)
    (ht : temporalModel.expected f = some true)
    (hc : claimScopeEvidence f = some true) :
    qualificationAgencyModel.expected f =
      (some true, apparentAgencyModel.expected f) := by
  simp [
    qualificationAgencyModel,
    assess,
    ht,
    meritsEvidence,
    hc,
    evidenceAnd_true_left
  ]

theorem no_counterparty_no_art5_support
    (f : CaseFacts)
    (ht : temporalModel.expected f = some true)
    (hc : f.claimantCounterparty = some false) :
    qualificationAgencyModel.expected f =
      (some true, some false) := by
  simp [
    qualificationAgencyModel,
    assess,
    ht,
    meritsEvidence,
    claimScopeEvidence,
    hc,
    evidenceAnd_false_left,
    evidenceAnd_false_right
  ]

theorem wrong_enterprise_name_no_art5_support
    (f : CaseFacts)
    (ht : temporalModel.expected f = some true)
    (hn : f.inLendingEnterpriseName = some false) :
    qualificationAgencyModel.expected f =
      (some true, some false) := by
  simp [
    qualificationAgencyModel,
    assess,
    ht,
    meritsEvidence,
    claimScopeEvidence,
    hn,
    evidenceAnd_false_left,
    evidenceAnd_false_right
  ]

/-! ## 18. 非空合成测试见证 -/

@[legal_auxiliary "仅用于正反例对照的合成案件输入，不制定法律规则"]
def witness : CaseFacts where
  newConstructionFirstInstance := some true
  acceptedOn := some ⟨2026, 6, 30⟩
  borrower := some (.inl .individual)
  qualificationBorrowed := some true
  inLendingEnterpriseName := some true
  transaction := some (.inl .purchaseMaterials)
  claimantCounterparty := some true
  claimedAction := some (.inl .requestEnterpriseResponsibility)
  authority := some (.inl .absent)
  agencyActPerformed := some true
  authorityAppearance := some true
  unawareAtAct := some true
  withoutFault := some true

/-! ## 19. JG5-S1：主体、交易及请求范围 -/

/--
两个明列借用主体、四种明列交易和三种
代理权瑕疵状态的全部二十四种组合。

其他必要事实固定为已认定成立。
-/
theorem art5_all_listed_combinations
    (b : BorrowerKind)
    (t : TransactionAction)
    (a : AuthorityDefect) :
    qualificationAgencyModel.expected {
      witness with
      borrower := some (.inl b)
      transaction := some (.inl t)
      authority := some (.inl a)
    } = (some true, some true) := by
  cases b <;> cases t <;> cases a <;> rfl

/-- 开放列举不得退化为四项封闭名单。 -/
theorem art5_open_transaction_result (e : Option Bool) :
    qualificationAgencyModel.expected {
      witness with transaction := some (.inr e)
    } = (some true, e) := by
  cases e with
  | none => rfl
  | some e => cases e <;> rfl

example :
    qualificationAgencyModel.expected witness =
      (some true, some true) ∧
    qualificationAgencyModel.expected {
      witness with qualificationBorrowed := some false
    } = (some true, some false) ∧
    qualificationAgencyModel.expected {
      witness with qualificationBorrowed := none
    } = (some true, none) ∧
    qualificationAgencyModel.expected {
      witness with borrower := none
    } = (some true, none) ∧
    qualificationAgencyModel.expected {
      witness with inLendingEnterpriseName := some false
    } = (some true, some false) ∧
    qualificationAgencyModel.expected {
      witness with inLendingEnterpriseName := none
    } = (some true, none) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

example :
    qualificationAgencyModel.expected {
      witness with transaction := some (.inr (some true))
    } = (some true, some true) ∧
    qualificationAgencyModel.expected {
      witness with transaction := some (.inr (some false))
    } = (some true, some false) ∧
    qualificationAgencyModel.expected {
      witness with transaction := some (.inr none)
    } = (some true, none) ∧
    qualificationAgencyModel.expected {
      witness with transaction := none
    } = (some true, none) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

example :
    qualificationAgencyModel.expected {
      witness with claimantCounterparty := some false
    } = (some true, some false) ∧
    qualificationAgencyModel.expected {
      witness with claimantCounterparty := none
    } = (some true, none) ∧
    qualificationAgencyModel.expected {
      witness with claimedAction := some (.inr ())
    } = (some true, some false) ∧
    qualificationAgencyModel.expected {
      witness with claimedAction := none
    } = (some true, none) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## 20. JG5-S2：代理权与合理信赖对照 -/

theorem art5_each_authority_defect
    (a : AuthorityDefect) :
    qualificationAgencyModel.expected {
      witness with authority := some (.inl a)
    } = (some true, some true) := by
  cases a <;> rfl

example :
    qualificationAgencyModel.expected {
      witness with authority := some (.inr ())
    } = (some true, some false) ∧
    qualificationAgencyModel.expected {
      witness with authority := none
    } = (some true, none) ∧
    qualificationAgencyModel.expected {
      witness with agencyActPerformed := some false
    } = (some true, some false) ∧
    qualificationAgencyModel.expected {
      witness with agencyActPerformed := none
    } = (some true, none) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

example :
    qualificationAgencyModel.expected {
      witness with authorityAppearance := some false
    } = (some true, some false) ∧
    qualificationAgencyModel.expected {
      witness with authorityAppearance := none
    } = (some true, none) ∧
    qualificationAgencyModel.expected {
      witness with unawareAtAct := some false
    } = (some true, some false) ∧
    qualificationAgencyModel.expected {
      witness with unawareAtAct := none
    } = (some true, none) ∧
    qualificationAgencyModel.expected {
      witness with withoutFault := some false
    } = (some true, some false) ∧
    qualificationAgencyModel.expected {
      witness with withoutFault := none
    } = (some true, none) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
存在已经认定的反面事实时，
其他事实未知不得掩盖该反面事实。
-/
example :
    qualificationAgencyModel.expected {
      witness with
      authorityAppearance := some false
      withoutFault := none
    } = (some true, some false) ∧
    qualificationAgencyModel.expected {
      witness with
      authorityAppearance := none
      withoutFault := some false
    } = (some true, some false) ∧
    qualificationAgencyModel.expected {
      witness with
      unawareAtAct := some false
      withoutFault := none
    } = (some true, some false) ∧
    qualificationAgencyModel.expected {
      witness with
      authorityAppearance := none
      unawareAtAct := none
      withoutFault := none
    } = (some true, none) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 资质借用、借名和交易类别成立仍不足以建立表见代理。 -/
example :
    qualificationAgencyModel.expected {
      witness with
      authority := none
      authorityAppearance := none
      unawareAtAct := none
      withoutFault := none
    } = (some true, none) := by
  rfl

/-! ## 21. 第23条日期及案件类别反例 -/

example :
    qualificationAgencyModel.expected {
      witness with acceptedOn := some ⟨2026, 6, 29⟩
    } = (some false, none) ∧
    qualificationAgencyModel.expected {
      witness with acceptedOn := some ⟨2026, 6, 30⟩
    } = (some true, some true) ∧
    qualificationAgencyModel.expected {
      witness with acceptedOn := some ⟨2026, 7, 1⟩
    } = (some true, some true) ∧
    qualificationAgencyModel.expected {
      witness with acceptedOn := none
    } = (none, none) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

example :
    qualificationAgencyModel.expected {
      witness with acceptedOn := some ⟨2026, 6, 31⟩
    } = (none, none) ∧
    qualificationAgencyModel.expected {
      witness with acceptedOn := some ⟨2026, 2, 29⟩
    } = (none, none) ∧
    qualificationAgencyModel.expected {
      witness with acceptedOn := some ⟨2026, 13, 1⟩
    } = (none, none) ∧
    qualificationAgencyModel.expected {
      witness with acceptedOn := some ⟨0, 6, 30⟩
    } = (none, none) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

example :
    qualificationAgencyModel.expected {
      witness with newConstructionFirstInstance := some false
    } = (some false, none) ∧
    qualificationAgencyModel.expected {
      witness with newConstructionFirstInstance := none
    } = (none, none) ∧
    qualificationAgencyModel.expected {
      witness with
      newConstructionFirstInstance := some false
      acceptedOn := none
    } = (some false, none) := by
  exact ⟨rfl, rfl, rfl⟩

/--
解释二时际范围与民法典第172条的构成评价分离。
不将第5条不适用误译为代理行为无效。
-/
theorem art172_independent_of_acceptance
    (f : CaseFacts)
    (d : Option Ymd)
    (s : Option Bool) :
    apparentAgencyModel.expected {
      f with
      acceptedOn := d
      newConstructionFirstInstance := s
    } = apparentAgencyModel.expected f := by
  rfl

example :
    qualificationAgencyModel.expected {
      witness with acceptedOn := some ⟨2026, 6, 29⟩
    } = (some false, none) ∧
    apparentAgencyModel.expected {
      witness with acceptedOn := some ⟨2026, 6, 29⟩
    } = some true := by
  exact ⟨rfl, rfl⟩

/-! ## 22. 明列映射内核锚定 -/

example :
    borrowerMapping.entries = [
      ("借用资质的单位", [.organization]),
      ("个人", [.individual])
    ] := by
  rfl

example :
    transactionMapping.entries = [
      ("购买建筑材料", [.purchaseMaterials]),
      ("建筑构配件", [.purchaseComponents]),
      ("设备", [.purchaseEquipment]),
      ("租赁设备", [.leaseEquipment])
    ] := by
  rfl

example :
    claimMapping.entries = [
      ("请求该建筑施工企业承担民事责任",
        [.requestEnterpriseResponsibility])
    ] := by
  rfl

example :
    authorityMapping.entries = [
      ("没有代理权", [.absent]),
      ("超越代理权", [.exceeded]),
      ("代理权终止后", [.terminated])
    ] := by
  rfl

example :
    relianceMapping.entries = [
      ("存在代理权的外观", [.appearance]),
      ("相对人不知道行为人行为时没有代理权，且无过失",
        [.goodFaithWithoutFault])
    ] := by
  rfl

example :
    borrowerList.expected = [.organization, .individual] ∧
    transactionList.expected = [
      .purchaseMaterials,
      .purchaseComponents,
      .purchaseEquipment,
      .leaseEquipment
    ] ∧
    claimList.expected = [.requestEnterpriseResponsibility] ∧
    authorityList.expected = [.absent, .exceeded, .terminated] ∧
    relianceList.expected = [.appearance, .goodFaithWithoutFault] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem bound_model_is_actual_assessment
    (f : CaseFacts) :
    qualificationAgencyModel.expected f = assess f := by
  rfl

end CnLaw.Semantics.QualificationAgency
