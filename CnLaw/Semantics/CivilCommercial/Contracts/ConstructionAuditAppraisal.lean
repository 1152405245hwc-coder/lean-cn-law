import Std
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.TimePeriod
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 建设工程价款：审计、财政评审与司法鉴定

JG13：法释〔2026〕12号第13条、第23条。

解释二于2026-03-17通过，2026-06-29公布，
2026-06-30施行。

S1：约定以审计结果或者财政评审结论确定工程价款，
非因承包人原因逾期，或者承包人证明结论明显不符，
分别核验承包人的司法鉴定申请。

S2：未约定审计或者财政评审结算依据时，
核验发包人的相应请求；独立处理合理期限的约定路径、
法院确定路径及后一条路径的一年上限。

本模块不确定工程价款最终金额，不重复第10条比例法，
不计算质量保证金，不推定实体诉讼请求的最终结果。
-/

namespace CnLaw.Semantics.ConstructionAuditAppraisal

open CnLaw
open CnLaw.LawSource
open CnLaw.Interpretation
open CnLaw.TimePeriod
  (Ymd TimeOutcome TimeUnknownReason)
open CnLaw.Semantics.Shared.ActionVocabulary (Action)

/-! ## 1. 版本化法源 -/

@[legal_source]
def art13p1Source : SourceText where
  provision := {
    law := .pending "construction_contract_interp2"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（二）"
    edition := "2026-03-17"
    article := .ordinary 13
    paragraph := "1"
  }
  quotation :=
    "发包人与承包人约定工程价款按照审计机关的审计结果或者财政评审机构的评审结论确定，但是审计结果或者评审结论非因承包人原因未在合理期限内出具，或者承包人有证据证明审计结果或者评审结论与施工合同约定明显不符，承包人申请对工程造价进行司法鉴定的，人民法院应予准许。"

@[legal_source]
def art13p2Source : SourceText where
  provision := {
    law := .pending "construction_contract_interp2"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（二）"
    edition := "2026-03-17"
    article := .ordinary 13
    paragraph := "2"
  }
  quotation :=
    "前款规定的合理期限，当事人有约定的，按照约定；没有约定的，人民法院综合工程规模和工程造价金额、复杂程度等因素确定，但是该期限不得超过承包人提交竣工结算文件之日起一年。"

@[legal_source]
def art13p3Source : SourceText where
  provision := {
    law := .pending "construction_contract_interp2"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（二）"
    edition := "2026-03-17"
    article := .ordinary 13
    paragraph := "3"
  }
  quotation :=
    "发包人与承包人未约定工程价款按照审计机关的审计结果或者财政评审机构的评审结论确定，发包人请求以审计结果或者评审结论确定工程价款的，人民法院不予支持。"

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
def art202Source : SourceText where
  provision := {
    law := .registered "cn_03_001"
    edition := "2020-05-28"
    article := .ordinary 202
    paragraph := "1"
  }
  quotation :=
    "按照年、月计算期间的，到期月的对应日为期间的最后一日；没有对应日的，月末日为期间的最后一日。"

@[legal_source]
def art203p1Source : SourceText where
  provision := {
    law := .registered "cn_03_001"
    edition := "2020-05-28"
    article := .ordinary 203
    paragraph := "1"
  }
  quotation :=
    "期间的最后一日是法定休假日的，以法定休假日结束的次日为期间的最后一日。"

@[legal_source]
def art509p1Source : SourceText where
  provision := {
    law := .registered "cn_03_001"
    edition := "2020-05-28"
    article := .ordinary 509
    paragraph := "1"
  }
  quotation :=
    "当事人应当按照约定全面履行自己的义务。"

@[legal_source]
def art795Source : SourceText where
  provision := {
    law := .registered "cn_03_001"
    edition := "2020-05-28"
    article := .ordinary 795
    paragraph := "1"
  }
  quotation :=
    "施工合同的内容一般包括工程范围、建设工期、中间交工工程的开工和竣工时间、工程质量、工程造价、技术资料交付时间、材料和设备供应责任、拨款和结算、竣工验收、质量保修范围和质量保证期、相互协作等条款。"

@[legal_source]
def art799p1Source : SourceText where
  provision := {
    law := .registered "cn_03_001"
    edition := "2020-05-28"
    article := .ordinary 799
    paragraph := "1"
  }
  quotation :=
    "建设工程竣工后，发包人应当根据施工图纸及说明书、国家颁发的施工验收规范和质量检验标准及时进行验收。验收合格的，发包人应当按照约定支付价款，并接收该建设工程。"

@[legal_source]
def interp1Art28Source : SourceText where
  provision := {
    law := .pending "construction_contract_interp1"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（一）"
    edition := "2020-12-25"
    article := .ordinary 28
    paragraph := "1"
  }
  quotation :=
    "当事人约定按照固定价结算工程价款，一方当事人请求对建设工程造价进行鉴定的，人民法院不予支持。"

@[legal_source]
def interp1Art29Source : SourceText where
  provision := {
    law := .pending "construction_contract_interp1"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（一）"
    edition := "2020-12-25"
    article := .ordinary 29
    paragraph := "1"
  }
  quotation :=
    "当事人在诉讼前已经对建设工程价款结算达成协议，诉讼中一方当事人申请对工程造价进行鉴定的，人民法院不予准许。"

@[legal_source]
def interp1Art32p1Source : SourceText where
  provision := {
    law := .pending "construction_contract_interp1"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（一）"
    edition := "2020-12-25"
    article := .ordinary 32
    paragraph := "1"
  }
  quotation :=
    "当事人对工程造价、质量、修复费用等专门性问题有争议，人民法院认为需要鉴定的，应当向负有举证责任的当事人释明。当事人经释明未申请鉴定，虽申请鉴定但未支付鉴定费用或者拒不提供相关材料的，应当承担举证不能的法律后果。"

@[legal_source]
def interp1Art33Source : SourceText where
  provision := {
    law := .pending "construction_contract_interp1"
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（一）"
    edition := "2020-12-25"
    article := .ordinary 33
    paragraph := "1"
  }
  quotation :=
    "人民法院准许当事人的鉴定申请后，应当根据当事人申请及查明案件事实的需要，确定委托鉴定的事项、范围、鉴定期限等，并组织当事人对争议的鉴定材料进行质证。"

/-! ## 2. 法律解释 -/

def art13Reading : Reading SourceText where
  source := art13p1Source
  methods := [.literal, .systematic]
  conclusion :=
    "约定以审计或者财政评审确定工程价款时，非因承包人原因逾期与承包人证明结论明显不符构成两条独立的鉴定申请准许路径；没有约定相应结算依据时，不支持发包人以审计或者财政评审确定工程价款的请求。"
  scopeNote :=
    "只判断第13条特定程序效果及请求，不确定最终工程价款，不自动排除其他鉴定依据。"
  supporting := [
    ⟨art13p2Source, .companionNorm,
      "合理期限的约定路径和法院确定路径。"⟩,
    ⟨art13p3Source, .companionNorm,
      "无审计或者财政评审结算约定时的独立请求规则。"⟩,
    ⟨art23p1Source, .companionNorm, "施行日期。"⟩,
    ⟨art23p2Source, .companionNorm, "新受理一审适用边界。"⟩,
    ⟨art23p3Source, .companionNorm, "新旧解释衔接。"⟩,
    ⟨art509p1Source, .relatedProvision, "合同约定的履行。"⟩,
    ⟨art795Source, .relatedProvision, "造价与结算条款。"⟩,
    ⟨art799p1Source, .relatedProvision, "验收合格后的价款支付。"⟩,
    ⟨interp1Art28Source, .companionNorm, "固定价鉴定限制。"⟩,
    ⟨interp1Art29Source, .companionNorm, "已有结算协议的鉴定限制。"⟩,
    ⟨interp1Art32p1Source, .companionNorm, "鉴定申请与举证责任。"⟩,
    ⟨interp1Art33Source, .companionNorm, "鉴定事项及范围的后续确定。"⟩
  ]
  assumptions := [
    "一次判断针对同一争议工程价款及相应结算依据。",
    "审计或者财政评审的结算约定与合理期限约定分别认定。",
    "未查明约定不得推定为已经查明没有约定。",
    "明显不符路径包含真实结论及承包人相应证明的认定。",
    "两条鉴定申请路径为析取，不要求同时成立。",
    "不满足特别准许规则不等于法院必须拒绝鉴定。"
  ]
  externalFacts := [
    "双方约定的具体内容及法律效力。",
    "争议结果是否属于约定的审计或者财政评审依据。",
    "报告出具情况及相关日期。",
    "逾期与承包人行为之间的因果关系。",
    "承包人证明结论与合同约定明显不符的证据。",
    "承包人与发包人分别提出的相应申请或者请求。"
  ]

def deadlineReading : Reading SourceText where
  source := art13p2Source
  methods := [.literal, .systematic]
  conclusion :=
    "合理期限有约定的按照约定；没有约定的由法院综合相关因素确定，且法院确定的期限不得超过承包人提交竣工结算文件之日起一年。"
  scopeNote :=
    "一年采用公历对应日及月末规则，不使用固定365日，不将法院确定期限的上限机械移用于有效约定期限。"
  supporting := [
    ⟨art13p1Source, .companionNorm, "合理期限用于逾期路径。"⟩,
    ⟨art202Source, .companionNorm, "公历年期间的对应日及月末。"⟩,
    ⟨art203p1Source, .relatedProvision,
      "一般期间的休假日规则；与本条特别上限的关系保留复核。"⟩
  ]
  assumptions := [
    "约定期限已经依法认定并转换为明确截止日期。",
    "法院确定的候选日期由具体案件裁量提供。",
    "一年是法院确定期限的上限，不是统一默认期限。",
    "模型对特别上限采用未经休假日顺延的自然年对应日。",
    "超过上限可证明逾期，不必反向虚构一个法院已经确定的期限。",
    "以日期粒度判断是否逾期，不处理当日具体时刻。"
  ]
  externalFacts := [
    "是否存在有效合理期限约定。",
    "承包人提交竣工结算文件的真实日期。",
    "工程规模、工程造价金额、复杂程度及其他相关因素。",
    "法院综合判断所确定的截止日期。",
    "特殊休假日、期限约定及有关法律效力争议。"
  ]

def temporalReading : Reading SourceText where
  source := art23p2Source
  methods := [.literal, .systematic]
  conclusion :=
    "2026年6月30日起新受理的一审建设工程施工合同纠纷案件适用解释二。"
  scopeNote :=
    "以法院实际受理日期判断，不以合同日期、起诉日期或者裁判日期替代。"
  supporting := [
    ⟨art23p1Source, .companionNorm, "施行当日纳入适用范围。"⟩,
    ⟨art23p3Source, .companionNorm, "与此前解释不一致时的衔接。"⟩
  ]
  assumptions := ["先校验共享公历日期，再进行时际比较。"]
  externalFacts := [
    "是否属于新受理一审建设工程施工合同纠纷案件。",
    "人民法院实际受理日期。"
  ]

/-! ## 3. 法定明列对象与开放因素 -/

@[legal_model, legal_non_action]
inductive PriceBasis where
  | audit
  | fiscalReview
  deriving DecidableEq, Repr

@[legal_model]
def priceBasisModel : LegalModel (List PriceBasis) where
  reading := art13Reading
  expected := [.audit, .fiscalReview]

@[legal_model]
def priceBasisMapping :
    LegalModel.EnumerationMapping priceBasisModel where
  entries := [
    ("审计机关的审计结果", [.audit]),
    ("财政评审机构的评审结论", [.fiscalReview])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := List.Perm.refl _

/--
第2款明确列举的法院裁量因素。

其他因素通过独立开放字段表示，不将原文的
“等因素”解释为封闭列举。
-/
@[legal_model, legal_non_action]
inductive CourtFactor where
  | scale
  | costAmount
  | complexity
  deriving DecidableEq, Repr

@[legal_model]
def courtFactorModel :
    LegalModel (List CourtFactor) where
  reading := deadlineReading
  expected := [.scale, .costAmount, .complexity]

@[legal_model]
def courtFactorMapping :
    LegalModel.EnumerationMapping courtFactorModel where
  entries := [
    ("工程规模", [.scale]),
    ("工程造价金额", [.costAmount]),
    ("复杂程度", [.complexity])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := List.Perm.refl _

/-! ## 4. 实际法律动作及共享动作适配 -/

@[legal_model, legal_action]
inductive AuditAction where
  | applyAppraisal
  | requestPriceByReport
  | determineDeadline
  deriving DecidableEq, Repr

@[legal_model]
def actionModel : LegalModel (List AuditAction) where
  reading := art13Reading
  expected := [
    .applyAppraisal,
    .requestPriceByReport,
    .determineDeadline
  ]

@[legal_model]
def actionMapping :
    LegalModel.EnumerationMapping actionModel where
  entries := [
    ("承包人申请对工程造价进行司法鉴定",
      [.applyAppraisal]),
    ("发包人请求以审计结果或者评审结论确定工程价款",
      [.requestPriceByReport]),
    ("人民法院综合工程规模和工程造价金额、复杂程度等因素确定",
      [.determineDeadline])
  ]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := List.Perm.refl _

@[legal_model]
def actionAdapter :
    LegalModel (AuditAction → List Action) where
  reading := art13Reading
  expected := fun a =>
    match a with
    | .applyAppraisal => [.request]
    | .requestPriceByReport => [.request]
    | .determineDeadline => [.decide]

/-! ## 5. 个案输入 -/

/--
`Option Bool` 约定：

- `some true`：已经肯定认定。
- `some false`：已经否定认定。
- `none`：尚未查明。

`agreedBases`：
- `none`：是否存在相关结算约定尚未查明。
- `some []`：已查明两种结算依据均无约定。
- `some xs`：已查明实际约定的依据集合。

`basis` 是本次争议所针对的报告类别。
同时约定两种依据不被模型预先排除。

`manifestMismatchProved` 表示存在真实报告，
且承包人已经证明其与施工合同约定明显不符。
单纯异议或金额差异不当然构成该事实。

`nonContractorCause` 表示未在合理期限内出具
并非承包人原因造成，而不是承包人一般意义上无过错。

`deadlineAgreed` 独立于 `agreedBases`。

`agreedDue` 是有效约定依法转换后的截止日期。
不强制要求其起算点是提交竣工结算文件之日。

`courtDue` 是法院确定的候选截止日期，
不是模型依据工程金额自动推算的日期。

`observedOn` 是已认定报告尚未出具的观察日期，
不是自动采用的起诉日或者受理日期。

`courtFactors` 与 `otherFactors` 保留法院裁量材料，
不把是否填写所有字段当作新增法定必要条件。
-/
@[legal_model]
structure CaseFacts where
  newConstructionFirstInstance : Option Bool := none
  acceptedOn : Option Ymd := none

  basis : PriceBasis := .audit
  agreedBases : Option (List PriceBasis) := none

  contractorApplication : Option Bool := none
  employerRequest : Option Bool := none

  reportIssued : Option Bool := none
  issuedOn : Option Ymd := none
  observedOn : Option Ymd := none
  nonContractorCause : Option Bool := none
  manifestMismatchProved : Option Bool := none

  deadlineAgreed : Option Bool := none
  agreedDue : Option Ymd := none
  submittedOn : Option Ymd := none
  courtDetermined : Option Bool := none
  courtDue : Option Ymd := none

  courtFactors : List (CourtFactor × String) := []
  otherFactors : List String := []

  deriving DecidableEq, Repr

/-! ## 6. 通用三值证据逻辑 -/

@[legal_auxiliary "通用三值证据合取，不独立规定法律构成要件"]
def evidenceAnd (a b : Option Bool) : Option Bool :=
  if a = some false ∨ b = some false then
    some false
  else if a = some true ∧ b = some true then
    some true
  else
    none

@[legal_auxiliary "通用三值证据析取，不独立规定法律构成要件"]
def evidenceOr (a b : Option Bool) : Option Bool :=
  if a = some true ∨ b = some true then
    some true
  else if a = some false ∧ b = some false then
    some false
  else
    none

@[legal_auxiliary "通用三值合取的逻辑规格"]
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

@[legal_auxiliary "通用三值析取的逻辑规格"]
theorem evidenceOr_true_iff (a b : Option Bool) :
    evidenceOr a b = some true ↔
      a = some true ∨ b = some true := by
  by_cases h : a = some true ∨ b = some true
  · simp [evidenceOr, h]
  · by_cases hf : a = some false ∧ b = some false
    · simp [evidenceOr, h, hf]
    · simp [evidenceOr, h, hf]

@[legal_auxiliary "共享时间判断向三值证据的通用投影"]
def timeEvidence : TimeOutcome Bool → Option Bool
  | .determined b => some b
  | .unknown _ => none

@[legal_auxiliary "通用日期合法性核验"]
def checkedDate : Option Ymd → TimeOutcome Ymd
  | none => .unknown .unverifiedFact
  | some d =>
    if d.valid then .determined d
    else .unknown .invalidDate

/-! ## 7. 第23条时际适用 -/

@[legal_model]
def temporalScope (f : CaseFacts) : TimeOutcome Bool :=
  if f.newConstructionFirstInstance = some false then
    .determined false
  else
    match f.acceptedOn with
    | none => .unknown .unverifiedFact
    | some d =>
      if d.valid then
        if 20260630 ≤ d.toDay then
          if f.newConstructionFirstInstance = some true then
            .determined true
          else
            .unknown .unverifiedFact
        else
          .determined false
      else
        .unknown .invalidDate

@[legal_model]
def temporalModel :
    LegalModel (CaseFacts → TimeOutcome Bool) where
  reading := temporalReading
  expected := temporalScope

/-! ## 8. 约定及法律动作的真实证据桥接 -/

@[legal_model]
def basisAgreed (f : CaseFacts) : Option Bool :=
  match f.agreedBases with
  | none => none
  | some xs => some (decide (f.basis ∈ xs))

/--
第3款的无约定判断。

仅证明本次报告类别未被约定，
不当然证明两种结算依据均无约定。
-/
@[legal_model]
def noBasisAgreed (f : CaseFacts) : Option Bool :=
  match f.agreedBases with
  | none => none
  | some xs => some xs.isEmpty

@[legal_model]
def actionEvidence
    (f : CaseFacts) : AuditAction → Option Bool
  | .applyAppraisal => f.contractorApplication
  | .requestPriceByReport => f.employerRequest
  | .determineDeadline => f.courtDetermined

/-! ## 9. 合理期限的两条路径 -/

/--
法院确定期限的特别上限。

采用共享Ymd的公历年加法及月末收缩规则。
此结果不是法院已经确定的实际截止日期。
-/
@[legal_model]
def courtCeiling (f : CaseFacts) : TimeOutcome Ymd :=
  match f.submittedOn with
  | none => .unknown .unverifiedFact
  | some d =>
    match d.addYearsClamped? 1 with
    | none => .unknown .invalidDate
    | some cap => .determined cap

/--
法院候选截止日期的核验结果：

- determined (some d)：候选日期通过本条上限核验。
- determined none：候选日期超过本条一年上限。
- unknown：证据不足、日期不合法或时间顺序异常。

不自动将超限候选日期截断为一年。
-/
@[legal_model]
def checkedCourtDeadline
    (f : CaseFacts) : TimeOutcome (Option Ymd) :=
  if actionEvidence f .determineDeadline = some true then
    match f.submittedOn, f.courtDue with
    | some s, some d =>
      if s.valid && d.valid then
        if d.toDay < s.toDay then
          .unknown .chronologyViolation
        else
          match s.addYearsClamped? 1 with
          | none => .unknown .invalidDate
          | some cap =>
            if d.toDay ≤ cap.toDay then
              .determined (some d)
            else
              .determined none
      else
        .unknown .invalidDate
    | _, _ => .unknown .unverifiedFact
  else
    .unknown .unverifiedFact

/--
合理期限约定与法院确定期限必须分流。

有效约定期限不调用法院确定期限的一年上限。
期限约定状态未知时不得自动进入法院确定路径。
-/
@[legal_model]
def reasonableDeadline
    (f : CaseFacts) : TimeOutcome (Option Ymd) :=
  match f.deadlineAgreed with
  | some true =>
    (checkedDate f.agreedDue).map some
  | some false =>
    checkedCourtDeadline f
  | none =>
    .unknown .unverifiedFact

@[legal_model]
def deadlineModel :
    LegalModel
      (CaseFacts → TimeOutcome (Option Ymd)) where
  reading := deadlineReading
  expected := reasonableDeadline

/-! ## 10. 报告是否超过合理期限 -/

/--
报告已经出具时，以真实出具日判断。
尚未出具时，以相应证据的观察日判断。

超过截止日期才产生确定逾期结果。
观察日恰为截止日时不提前认定逾期。
-/
@[legal_model]
def lateAgainst (f : CaseFacts)
    (deadline : Ymd) : TimeOutcome Bool :=
  if deadline.valid then
    match f.reportIssued with
    | none => .unknown .unverifiedFact
    | some issued =>
      let date :=
        if issued then f.issuedOn else f.observedOn
      (checkedDate date).map
        (fun d => decide (deadline.toDay < d.toDay))
  else
    .unknown .invalidDate

/--
优先使用已经核验的实际合理期限。

在明确没有期限约定时，若实际期限尚未确定，
但已证明报告超过法院可以确定的最长期间，
仍可正面确定逾期。

反过来，尚未超过一年不能证明未超过合理期限，
因为法院可以确定更短的合理期限。
-/
@[legal_model]
def lateOutcome (f : CaseFacts) : TimeOutcome Bool :=
  match deadlineModel.expected f with
  | .determined (some d) =>
    lateAgainst f d
  | unresolved =>
    let fallback : TimeOutcome Bool :=
      match unresolved with
      | .unknown r => .unknown r
      | _ => .unknown .unverifiedFact
    if f.deadlineAgreed = some false then
      match courtCeiling f with
      | .unknown r => .unknown r
      | .determined cap =>
        match lateAgainst f cap with
        | .determined true => .determined true
        | .unknown r => .unknown r
        | .determined false => fallback
    else
      fallback

@[legal_model]
def delayEvidence (f : CaseFacts) : Option Bool :=
  evidenceAnd
    (timeEvidence (lateOutcome f))
    f.nonContractorCause

/-! ## 11. 第13条的实际规则 -/

/--
第1款的特别准许规则。

两条替代路径：
1. 非因承包人原因未在合理期限内出具；
2. 承包人证明结论与合同约定明显不符。

两条路径均须存在对应结算约定及承包人鉴定申请。
-/
@[legal_model]
def appraisalRule (f : CaseFacts) : Option Bool :=
  evidenceAnd (basisAgreed f)
    (evidenceAnd
      (actionEvidence f .applyAppraisal)
      (evidenceOr
        (delayEvidence f)
        f.manifestMismatchProved))

/--
第3款独立请求规则。

仅在两种结算依据均无约定且发包人提出相应请求时，
产生本款不予支持的结果。
-/
@[legal_model]
def employerRequestRule (f : CaseFacts) : Option Bool :=
  evidenceAnd (noBasisAgreed f)
    (actionEvidence f .requestPriceByReport)

/--
综合结果不是封闭的法定裁判结果枚举。

appraisalRequired:
  some true  = 第1款要求准许鉴定申请；
  some false = 第1款特别准许条件未满足；
  none       = 尚不能确定。

employerRequestRejected:
  some true  = 第3款不支持该项特定请求；
  some false = 第3款特别不支持规则未触发；
  none       = 尚不能确定。

两个some false均不代表反向实体裁判成立。
-/
@[legal_model]
structure Assessment where
  appraisalRequired : Option Bool
  employerRequestRejected : Option Bool
  deadline : Option (TimeOutcome (Option Ymd))
  lateness : Option (TimeOutcome Bool)
  consideredFactors : List (CourtFactor × String)
  additionalFactors : List String
  deriving DecidableEq, Repr

@[legal_model]
def assessWithinScope (f : CaseFacts) : Assessment :=
  let applicableBasis := basisAgreed f = some true
  let courtPath :=
    applicableBasis ∧ f.deadlineAgreed = some false
  {
    appraisalRequired := appraisalRule f
    employerRequestRejected := employerRequestRule f
    deadline :=
      if applicableBasis then
        some (deadlineModel.expected f)
      else none
    lateness :=
      if applicableBasis then some (lateOutcome f)
      else none
    consideredFactors :=
      if courtPath then f.courtFactors else []
    additionalFactors :=
      if courtPath then f.otherFactors else []
  }

@[legal_model]
def assess (f : CaseFacts) :
    TimeOutcome Bool × Option Assessment :=
  let scope := temporalModel.expected f
  (scope,
    match scope with
    | .determined true => some (assessWithinScope f)
    | _ => none)

/--
第13条第1款与第3款使用同一个综合实际判断，
通过两个字段分别投影，避免同型重复绑定。
-/
@[legal_model]
def settlementModel :
    LegalModel
      (CaseFacts → TimeOutcome Bool × Option Assessment) where
  reading := art13Reading
  expected := assess

/-! ## 12. 时际适用全称证明 -/

theorem art23_valid_acceptance
    (f : CaseFacts) (d : Ymd)
    (hn : f.newConstructionFirstInstance = some true)
    (hd : f.acceptedOn = some d)
    (hv : d.valid = true) :
    temporalModel.expected f =
      .determined (decide (20260630 ≤ d.toDay)) := by
  by_cases h : 20260630 ≤ d.toDay
  · simp [temporalModel, temporalScope, hn, hd, hv, h]
  · simp [temporalModel, temporalScope, hn, hd, hv, h]

theorem art23_invalid_acceptance
    (f : CaseFacts) (d : Ymd)
    (hn : f.newConstructionFirstInstance = some true)
    (hd : f.acceptedOn = some d)
    (hv : d.valid = false) :
    temporalModel.expected f = .unknown .invalidDate := by
  simp [temporalModel, temporalScope, hn, hd, hv]

theorem art23_missing_acceptance
    (f : CaseFacts)
    (hn : f.newConstructionFirstInstance = some true)
    (hd : f.acceptedOn = none) :
    temporalModel.expected f = .unknown .unverifiedFact := by
  simp [temporalModel, temporalScope, hn, hd]

theorem art23_not_first_instance
    (f : CaseFacts)
    (hn : f.newConstructionFirstInstance = some false) :
    temporalModel.expected f = .determined false := by
  simp [temporalModel, temporalScope, hn]

theorem assessment_in_scope
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true) :
    settlementModel.expected f =
      (.determined true, some (assessWithinScope f)) := by
  simp [settlementModel, assess, hs]

theorem outside_scope_no_assessment
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined false) :
    settlementModel.expected f =
      (.determined false, none) := by
  simp [settlementModel, assess, hs]

theorem unknown_scope_no_assessment
    (f : CaseFacts) (r : TimeUnknownReason)
    (hs : temporalModel.expected f = .unknown r) :
    settlementModel.expected f =
      (.unknown r, none) := by
  simp [settlementModel, assess, hs]

/-! ## 13. 合理期限全称证明 -/

theorem agreed_deadline_controls
    (f : CaseFacts) (d : Ymd)
    (ha : f.deadlineAgreed = some true)
    (hd : f.agreedDue = some d)
    (hv : d.valid = true) :
    deadlineModel.expected f =
      .determined (some d) := by
  simp [deadlineModel, reasonableDeadline,
    checkedDate, TimeOutcome.map, ha, hd, hv]

/--
约定路径独立于提交竣工结算文件的日期，
以及法院候选期限和法院裁量材料。
-/
theorem agreed_deadline_independent
    (f : CaseFacts)
    (s c : Option Ymd)
    (factors : List (CourtFactor × String))
    (others : List String)
    (ha : f.deadlineAgreed = some true) :
    deadlineModel.expected {
      f with
      submittedOn := s
      courtDue := c
      courtFactors := factors
      otherFactors := others
    } = deadlineModel.expected f := by
  simp [deadlineModel, reasonableDeadline, ha]

theorem missing_agreed_deadline_no_fallback
    (f : CaseFacts)
    (ha : f.deadlineAgreed = some true)
    (hd : f.agreedDue = none) :
    deadlineModel.expected f =
      .unknown .unverifiedFact := by
  simp [deadlineModel, reasonableDeadline,
    checkedDate, TimeOutcome.map, ha, hd]

theorem unknown_deadline_agreement_no_default
    (f : CaseFacts)
    (ha : f.deadlineAgreed = none) :
    deadlineModel.expected f =
      .unknown .unverifiedFact := by
  simp [deadlineModel, reasonableDeadline, ha]

theorem court_ceiling_calendar_year
    (f : CaseFacts) (s cap : Ymd)
    (hs : f.submittedOn = some s)
    (hc : s.addYearsClamped? 1 = some cap) :
    courtCeiling f = .determined cap := by
  simp [courtCeiling, hs, hc]

theorem court_deadline_within_ceiling
    (f : CaseFacts) (s d cap : Ymd)
    (ha : f.deadlineAgreed = some false)
    (hc : f.courtDetermined = some true)
    (hs : f.submittedOn = some s)
    (hd : f.courtDue = some d)
    (hsv : s.valid = true)
    (hdv : d.valid = true)
    (horder : ¬ d.toDay < s.toDay)
    (hcap : s.addYearsClamped? 1 = some cap)
    (hle : d.toDay ≤ cap.toDay) :
    deadlineModel.expected f =
      .determined (some d) := by
  simp [deadlineModel, reasonableDeadline,
    checkedCourtDeadline, actionEvidence,
    ha, hc, hs, hd, hsv, hdv, horder, hcap, hle]

theorem court_deadline_over_ceiling
    (f : CaseFacts) (s d cap : Ymd)
    (ha : f.deadlineAgreed = some false)
    (hc : f.courtDetermined = some true)
    (hs : f.submittedOn = some s)
    (hd : f.courtDue = some d)
    (hsv : s.valid = true)
    (hdv : d.valid = true)
    (horder : ¬ d.toDay < s.toDay)
    (hcap : s.addYearsClamped? 1 = some cap)
    (hgt : cap.toDay < d.toDay) :
    deadlineModel.expected f =
      .determined none := by
  have hn : ¬ d.toDay ≤ cap.toDay := Nat.not_le.mpr hgt
  simp [deadlineModel, reasonableDeadline,
    checkedCourtDeadline, actionEvidence,
    ha, hc, hs, hd, hsv, hdv, horder, hcap, hn]

theorem court_deadline_requires_submission_date
    (f : CaseFacts)
    (ha : f.deadlineAgreed = some false)
    (hc : f.courtDetermined = some true)
    (hs : f.submittedOn = none) :
    deadlineModel.expected f =
      .unknown .unverifiedFact := by
  simp [deadlineModel, reasonableDeadline,
    checkedCourtDeadline, actionEvidence, ha, hc, hs]

theorem court_deadline_invalid_candidate
    (f : CaseFacts) (s d : Ymd)
    (ha : f.deadlineAgreed = some false)
    (hc : f.courtDetermined = some true)
    (hs : f.submittedOn = some s)
    (hd : f.courtDue = some d)
    (hv : d.valid = false) :
    deadlineModel.expected f =
      .unknown .invalidDate := by
  simp [deadlineModel, reasonableDeadline,
    checkedCourtDeadline, actionEvidence,
    ha, hc, hs, hd, hv]

/-! ## 14. 逾期及上限推理全称证明 -/

theorem issued_report_lateness
    (f : CaseFacts) (d r : Ymd)
    (hd : d.valid = true)
    (hi : f.reportIssued = some true)
    (hr : f.issuedOn = some r)
    (hv : r.valid = true) :
    lateAgainst f d =
      .determined (decide (d.toDay < r.toDay)) := by
  simp [lateAgainst, checkedDate, TimeOutcome.map,
    hd, hi, hr, hv]

theorem unissued_report_lateness
    (f : CaseFacts) (d observed : Ymd)
    (hd : d.valid = true)
    (hi : f.reportIssued = some false)
    (ho : f.observedOn = some observed)
    (hv : observed.valid = true) :
    lateAgainst f d =
      .determined (decide (d.toDay < observed.toDay)) := by
  simp [lateAgainst, checkedDate, TimeOutcome.map,
    hd, hi, ho, hv]

theorem established_deadline_controls_lateness
    (f : CaseFacts) (d : Ymd)
    (h : deadlineModel.expected f =
      .determined (some d)) :
    lateOutcome f = lateAgainst f d := by
  simp [lateOutcome, h]

theorem overdue_beyond_ceiling_without_selected_date
    (f : CaseFacts) (cap : Ymd)
    (ha : f.deadlineAgreed = some false)
    (hd : deadlineModel.expected f =
      .unknown .unverifiedFact)
    (hc : courtCeiling f = .determined cap)
    (hl : lateAgainst f cap = .determined true) :
    lateOutcome f = .determined true := by
  simp [lateOutcome, ha, hd, hc, hl]

theorem within_ceiling_not_proof_of_timeliness
    (f : CaseFacts) (cap : Ymd)
    (ha : f.deadlineAgreed = some false)
    (hd : deadlineModel.expected f =
      .unknown .unverifiedFact)
    (hc : courtCeiling f = .determined cap)
    (hl : lateAgainst f cap = .determined false) :
    lateOutcome f = .unknown .unverifiedFact := by
  simp [lateOutcome, ha, hd, hc, hl]

theorem delayEvidence_true_iff (f : CaseFacts) :
    delayEvidence f = some true ↔
      timeEvidence (lateOutcome f) = some true ∧
      f.nonContractorCause = some true := by
  simp only [delayEvidence, evidenceAnd_true_iff]

/-! ## 15. 第13条第1款全称证明 -/

theorem art13p1_rule_iff (f : CaseFacts) :
    appraisalRule f = some true ↔
      basisAgreed f = some true ∧
      f.contractorApplication = some true ∧
      (delayEvidence f = some true ∨
       f.manifestMismatchProved = some true) := by
  simp only [
    appraisalRule,
    actionEvidence,
    evidenceAnd_true_iff,
    evidenceOr_true_iff
  ]

/--
实际综合LegalModel的第1款投影规格。

证明针对真实模型而非脱离模型的单独命题。
-/
theorem art13p1_support_iff
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true) :
    (settlementModel.expected f).2.map
        Assessment.appraisalRequired = some (some true) ↔
      basisAgreed f = some true ∧
      f.contractorApplication = some true ∧
      (delayEvidence f = some true ∨
       f.manifestMismatchProved = some true) := by
  rw [assessment_in_scope f hs]
  simp [assessWithinScope, art13p1_rule_iff]

/-- 非承包人原因逾期路径独立成立。 -/
theorem art13p1_delay_support
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (ha : basisAgreed f = some true)
    (hq : f.contractorApplication = some true)
    (hl : lateOutcome f = .determined true)
    (hc : f.nonContractorCause = some true) :
    (settlementModel.expected f).2.map
        Assessment.appraisalRequired = some (some true) := by
  apply (art13p1_support_iff f hs).mpr
  refine ⟨ha, hq, Or.inl ?_⟩
  simp [delayEvidence, timeEvidence, evidenceAnd, hl, hc]

/--
明显不符路径不以同时证明逾期或者
非承包人原因作为额外必要条件。
-/
theorem art13p1_mismatch_support
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (ha : basisAgreed f = some true)
    (hq : f.contractorApplication = some true)
    (hm : f.manifestMismatchProved = some true) :
    (settlementModel.expected f).2.map
        Assessment.appraisalRequired = some (some true) := by
  exact (art13p1_support_iff f hs).mpr
    ⟨ha, hq, Or.inr hm⟩

theorem art13p1_no_application
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (hq : f.contractorApplication = some false) :
    (settlementModel.expected f).2.map
        Assessment.appraisalRequired = some (some false) := by
  rw [assessment_in_scope f hs]
  simp [assessWithinScope, appraisalRule,
    actionEvidence, evidenceAnd, hq]

theorem art13p1_unknown_application
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (ha : basisAgreed f = some true)
    (hq : f.contractorApplication = none)
    (hm : f.manifestMismatchProved = some true) :
    (settlementModel.expected f).2.map
        Assessment.appraisalRequired = some none := by
  rw [assessment_in_scope f hs]
  simp [assessWithinScope, appraisalRule,
    actionEvidence, evidenceAnd, evidenceOr, ha, hq, hm]

theorem art13p1_contractor_cause_only
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (hc : f.nonContractorCause = some false)
    (hm : f.manifestMismatchProved = some false) :
    (settlementModel.expected f).2.map
        Assessment.appraisalRequired = some (some false) := by
  rw [assessment_in_scope f hs]
  simp [assessWithinScope, appraisalRule,
    delayEvidence, evidenceAnd, evidenceOr, hc, hm]

theorem art13p1_unknown_cause
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (ha : basisAgreed f = some true)
    (hq : f.contractorApplication = some true)
    (hl : lateOutcome f = .determined true)
    (hc : f.nonContractorCause = none)
    (hm : f.manifestMismatchProved = some false) :
    (settlementModel.expected f).2.map
        Assessment.appraisalRequired = some none := by
  rw [assessment_in_scope f hs]
  simp [assessWithinScope, appraisalRule, actionEvidence,
    delayEvidence, timeEvidence, evidenceAnd, evidenceOr,
    ha, hq, hl, hc, hm]

/-! ## 16. 第13条第3款全称证明 -/

theorem no_basis_iff (f : CaseFacts) :
    noBasisAgreed f = some true ↔
      f.agreedBases = some [] := by
  cases h : f.agreedBases with
  | none =>
    simp [noBasisAgreed, h]
  | some xs =>
    cases xs with
    | nil => simp [noBasisAgreed, h]
    | cons x rest => simp [noBasisAgreed, h]

theorem art13p3_rejection_iff
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true) :
    (settlementModel.expected f).2.map
        Assessment.employerRequestRejected =
          some (some true) ↔
      f.agreedBases = some [] ∧
      f.employerRequest = some true := by
  rw [assessment_in_scope f hs]
  simp [assessWithinScope, employerRequestRule,
    actionEvidence, evidenceAnd_true_iff, no_basis_iff]

theorem art13p3_reject_request
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (ha : f.agreedBases = some [])
    (hq : f.employerRequest = some true) :
    (settlementModel.expected f).2.map
        Assessment.employerRequestRejected =
          some (some true) := by
  exact (art13p3_rejection_iff f hs).mpr ⟨ha, hq⟩

theorem art13p3_no_request
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (hq : f.employerRequest = some false) :
    (settlementModel.expected f).2.map
        Assessment.employerRequestRejected =
          some (some false) := by
  rw [assessment_in_scope f hs]
  simp [assessWithinScope, employerRequestRule,
    actionEvidence, evidenceAnd, hq]

theorem art13p3_unknown_agreement
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (ha : f.agreedBases = none)
    (hq : f.employerRequest = some true) :
    (settlementModel.expected f).2.map
        Assessment.employerRequestRejected = some none := by
  rw [assessment_in_scope f hs]
  simp [assessWithinScope, employerRequestRule,
    noBasisAgreed, actionEvidence, evidenceAnd, ha, hq]

/--
第3款不支持规则不取决于合理期限、
提交结算文件日期或者法院候选期限。
-/
theorem employer_request_independent_of_deadline
    (f : CaseFacts)
    (a : Option Bool)
    (s d c : Option Ymd) :
    (settlementModel.expected {
      f with
      deadlineAgreed := a
      submittedOn := s
      agreedDue := d
      courtDue := c
    }).2.map Assessment.employerRequestRejected =
      (settlementModel.expected f).2.map
        Assessment.employerRequestRejected := by
  cases h : temporalModel.expected f with
  | unknown r =>
    have hu : temporalModel.expected {
      f with
      deadlineAgreed := a
      submittedOn := s
      agreedDue := d
      courtDue := c
    } = .unknown r := h
    simp [settlementModel, assess, h, hu]
  | determined b =>
    have hb : temporalModel.expected {
      f with
      deadlineAgreed := a
      submittedOn := s
      agreedDue := d
      courtDue := c
    } = .determined b := h
    cases b <;>
      simp [settlementModel, assess, h, hb,
        assessWithinScope, employerRequestRule,
        noBasisAgreed, actionEvidence]

/--
存在另一种结算依据的约定时，
不能将本次依据未被约定自动等同于两种均无约定。
-/
theorem other_basis_agreement_not_no_agreement
    (f : CaseFacts) (b : PriceBasis)
    (h : f.agreedBases = some [b]) :
    noBasisAgreed f = some false := by
  simp [noBasisAgreed, h]

/-! ## 17. 开放裁量因素及真实模型连接 -/

theorem court_factors_preserved
    (f : CaseFacts)
    (hs : temporalModel.expected f = .determined true)
    (ha : basisAgreed f = some true)
    (hd : f.deadlineAgreed = some false) :
    (settlementModel.expected f).2.map
        Assessment.consideredFactors =
          some f.courtFactors ∧
    (settlementModel.expected f).2.map
        Assessment.additionalFactors =
          some f.otherFactors := by
  rw [assessment_in_scope f hs]
  simp [assessWithinScope, ha, hd]

theorem bound_model_is_actual_assessment
    (f : CaseFacts) :
    settlementModel.expected f = assess f :=
  rfl

/-! ## 18. JG13-S1：非承包人原因逾期 -/

example :
    let f : CaseFacts := {
      newConstructionFirstInstance := some true
      acceptedOn := some ⟨2026, 8, 2⟩
      basis := .audit
      agreedBases := some [.audit]
      contractorApplication := some true
      reportIssued := some false
      observedOn := some ⟨2026, 8, 2⟩
      nonContractorCause := some true
      manifestMismatchProved := some false
      deadlineAgreed := some true
      agreedDue := some ⟨2026, 8, 1⟩
    }
    (settlementModel.expected f).2.map
        Assessment.appraisalRequired = some (some true) ∧
    (settlementModel.expected {
      f with nonContractorCause := some false
    }).2.map Assessment.appraisalRequired =
      some (some false) ∧
    (settlementModel.expected {
      f with nonContractorCause := none
    }).2.map Assessment.appraisalRequired = some none ∧
    (settlementModel.expected {
      f with contractorApplication := some false
    }).2.map Assessment.appraisalRequired =
      some (some false) ∧
    (settlementModel.expected {
      f with contractorApplication := none
    }).2.map Assessment.appraisalRequired = some none ∧
    (settlementModel.expected {
      f with observedOn := some ⟨2026, 8, 1⟩
    }).2.map Assessment.appraisalRequired =
      some (some false) ∧
    (settlementModel.expected {
      f with observedOn := none
    }).2.map Assessment.appraisalRequired = some none ∧
    (settlementModel.expected {
      f with
      basis := .fiscalReview
      agreedBases := some [.fiscalReview]
    }).2.map Assessment.appraisalRequired =
      some (some true) := by
  dsimp only
  repeat' apply And.intro
  all_goals first | rfl | decide

/-! ## 19. JG13-S1：明显不符路径 -/

example :
    let f : CaseFacts := {
      newConstructionFirstInstance := some true
      acceptedOn := some ⟨2026, 7, 2⟩
      basis := .fiscalReview
      agreedBases := some [.fiscalReview]
      contractorApplication := some true
      reportIssued := some true
      issuedOn := some ⟨2026, 7, 1⟩
      nonContractorCause := some false
      manifestMismatchProved := some true
      deadlineAgreed := some true
      agreedDue := some ⟨2026, 8, 1⟩
    }
    (settlementModel.expected f).2.map
        Assessment.appraisalRequired = some (some true) ∧
    (settlementModel.expected {
      f with manifestMismatchProved := some false
    }).2.map Assessment.appraisalRequired =
      some (some false) ∧
    (settlementModel.expected {
      f with manifestMismatchProved := none
    }).2.map Assessment.appraisalRequired = some none ∧
    (settlementModel.expected {
      f with contractorApplication := some false
    }).2.map Assessment.appraisalRequired =
      some (some false) ∧
    (settlementModel.expected {
      f with contractorApplication := none
    }).2.map Assessment.appraisalRequired = some none ∧
    (settlementModel.expected {
      f with
      issuedOn := none
      agreedDue := none
    }).2.map Assessment.appraisalRequired =
      some (some true) ∧
    (settlementModel.expected {
      f with
      basis := .audit
      agreedBases := some [.audit]
    }).2.map Assessment.appraisalRequired =
      some (some true) := by
  dsimp only
  repeat' apply And.intro
  all_goals first | rfl | decide

/-! ## 20. JG13-S2：无结算依据约定及发包人请求 -/

example :
    let f : CaseFacts := {
      newConstructionFirstInstance := some true
      acceptedOn := some ⟨2026, 6, 30⟩
      basis := .audit
      agreedBases := some []
      employerRequest := some true
    }
    (settlementModel.expected f).2.map
        Assessment.employerRequestRejected =
      some (some true) ∧
    (settlementModel.expected {
      f with basis := .fiscalReview
    }).2.map Assessment.employerRequestRejected =
      some (some true) ∧
    (settlementModel.expected {
      f with employerRequest := some false
    }).2.map Assessment.employerRequestRejected =
      some (some false) ∧
    (settlementModel.expected {
      f with employerRequest := none
    }).2.map Assessment.employerRequestRejected = some none ∧
    (settlementModel.expected {
      f with agreedBases := none
    }).2.map Assessment.employerRequestRejected = some none ∧
    (settlementModel.expected {
      f with agreedBases := some [.audit]
    }).2.map Assessment.employerRequestRejected =
      some (some false) ∧
    (settlementModel.expected {
      f with agreedBases := some [.fiscalReview]
    }).2.map Assessment.employerRequestRejected =
      some (some false) ∧
    (settlementModel.expected f).2.map
        Assessment.deadline = some none := by
  dsimp only
  repeat' apply And.intro
  all_goals first | rfl | decide

/-! ## 21. JG13-S2：自然年上限及约定期限 -/

example :
    let f : CaseFacts := {
      deadlineAgreed := some false
      submittedOn := some ⟨2026, 7, 1⟩
      courtDetermined := some true
      courtDue := some ⟨2027, 7, 1⟩
    }
    courtCeiling f =
      .determined ⟨2027, 7, 1⟩ ∧
    deadlineModel.expected f =
      .determined (some ⟨2027, 7, 1⟩) ∧
    deadlineModel.expected {
      f with courtDue := some ⟨2027, 6, 30⟩
    } =
      .determined (some ⟨2027, 6, 30⟩) ∧
    deadlineModel.expected {
      f with courtDue := some ⟨2027, 7, 2⟩
    } = .determined none ∧
    deadlineModel.expected {
      f with
      deadlineAgreed := some true
      agreedDue := some ⟨2027, 7, 2⟩
    } =
      .determined (some ⟨2027, 7, 2⟩) ∧
    deadlineModel.expected {
      f with deadlineAgreed := none
    } = .unknown .unverifiedFact ∧
    deadlineModel.expected {
      f with submittedOn := none
    } = .unknown .unverifiedFact ∧
    deadlineModel.expected {
      f with courtDue := some ⟨2027, 2, 29⟩
    } = .unknown .invalidDate ∧
    deadlineModel.expected {
      f with courtDue := some ⟨2026, 6, 30⟩
    } = .unknown .chronologyViolation := by
  dsimp only
  repeat' apply And.intro
  all_goals first | rfl | decide

/-- 跨闰年的一年不是固定365日。 -/
example :
    let f : CaseFacts := {
      submittedOn := some ⟨2023, 7, 1⟩
    }
    courtCeiling f =
      .determined ⟨2024, 7, 1⟩ ∧
    (⟨2024, 7, 1⟩ : Ymd).toOrdinal -
      (⟨2023, 7, 1⟩ : Ymd).toOrdinal = 366 := by
  dsimp only
  constructor
  · rfl
  · decide

/-- 闰日到下一非闰年的月末收缩。 -/
example :
    courtCeiling {
      submittedOn := some ⟨2024, 2, 29⟩
    } = .determined ⟨2025, 2, 28⟩ := by
  decide

/-! ## 22. 法院尚未选定具体期限的非空反例 -/

example :
    let f : CaseFacts := {
      newConstructionFirstInstance := some true
      acceptedOn := some ⟨2027, 7, 2⟩
      agreedBases := some [.audit]
      contractorApplication := some true
      reportIssued := some false
      observedOn := some ⟨2027, 7, 2⟩
      nonContractorCause := some true
      manifestMismatchProved := some false
      deadlineAgreed := some false
      submittedOn := some ⟨2026, 7, 1⟩
    }
    deadlineModel.expected f =
      .unknown .unverifiedFact ∧
    lateOutcome f = .determined true ∧
    (settlementModel.expected f).2.map
        Assessment.appraisalRequired = some (some true) ∧
    lateOutcome {
      f with observedOn := some ⟨2027, 6, 30⟩
    } = .unknown .unverifiedFact ∧
    lateOutcome {
      f with
      observedOn := some ⟨2027, 6, 30⟩
      courtDetermined := some true
      courtDue := some ⟨2027, 6, 1⟩
    } = .determined true := by
  dsimp only
  repeat' apply And.intro
  all_goals first | rfl | decide

/-! ## 23. 时际适用非空反例 -/

example :
    let f : CaseFacts := {
      newConstructionFirstInstance := some true
      acceptedOn := some ⟨2026, 6, 30⟩
      agreedBases := some []
      employerRequest := some true
    }
    temporalModel.expected {
      f with acceptedOn := some ⟨2026, 6, 29⟩
    } = .determined false ∧
    temporalModel.expected f = .determined true ∧
    settlementModel.expected {
      f with acceptedOn := some ⟨2026, 6, 29⟩
    } = (.determined false, none) ∧
    settlementModel.expected {
      f with acceptedOn := none
    } = (.unknown .unverifiedFact, none) ∧
    settlementModel.expected {
      f with acceptedOn := some ⟨2026, 6, 31⟩
    } = (.unknown .invalidDate, none) ∧
    settlementModel.expected {
      f with newConstructionFirstInstance := none
    } = (.unknown .unverifiedFact, none) ∧
    settlementModel.expected {
      f with newConstructionFirstInstance := some false
    } = (.determined false, none) ∧
    (settlementModel.expected f).2.map
        Assessment.employerRequestRejected =
      some (some true) := by
  dsimp only
  repeat' apply And.intro
  all_goals first | rfl | decide

/-! ## 24. 明列映射及共享动作的纯内核锚 -/

example :
    priceBasisModel.expected =
      [.audit, .fiscalReview] :=
  rfl

example :
    priceBasisMapping.entries = [
      ("审计机关的审计结果", [.audit]),
      ("财政评审机构的评审结论", [.fiscalReview])
    ] :=
  rfl

example :
    courtFactorModel.expected =
      [.scale, .costAmount, .complexity] :=
  rfl

example :
    courtFactorMapping.entries = [
      ("工程规模", [.scale]),
      ("工程造价金额", [.costAmount]),
      ("复杂程度", [.complexity])
    ] :=
  rfl

example :
    actionMapping.entries = [
      ("承包人申请对工程造价进行司法鉴定",
        [.applyAppraisal]),
      ("发包人请求以审计结果或者评审结论确定工程价款",
        [.requestPriceByReport]),
      ("人民法院综合工程规模和工程造价金额、复杂程度等因素确定",
        [.determineDeadline])
    ] :=
  rfl

example :
    actionAdapter.expected .applyAppraisal = [.request] ∧
    actionAdapter.expected .requestPriceByReport = [.request] ∧
    actionAdapter.expected .determineDeadline = [.decide] := by
  exact ⟨rfl, rfl, rfl⟩

example :
    actionEvidence
      { contractorApplication := some true }
      .applyAppraisal = some true ∧
    actionEvidence
      { employerRequest := some true }
      .requestPriceByReport = some true ∧
    actionEvidence
      { courtDetermined := some true }
      .determineDeadline = some true := by
  exact ⟨rfl, rfl, rfl⟩

end CnLaw.Semantics.ConstructionAuditAppraisal
