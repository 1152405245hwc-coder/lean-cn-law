import Std
import CnLaw.Kernel.LegalModel.Attributes

/-!
# 物业服务合同对业主的约束力与前期合同提前终止（民法典第939–940条）

**法源与版别**：《中华人民共和国民法典》，全国库版别键 2020-05-28（通过日），
2021-01-01 施行，第939、940条。
https://www.court.gov.cn/zixun/xiangqing/233181.html
法释〔2009〕8号原第1条只作历史对照：法释〔2020〕17号修正决定第十四部分
自 2021-01-01 起删除该条。
https://www.court.gov.cn/zixun/xiangqing/282621.html

**已建模条款**：
- 第939条：前期物业服务合同、业委会依法选聘合同对业主的约束力；
- 第940条：新物业服务合同在前期合同届满前生效，导致前期合同提前终止。

**阅读导航**：
1. 共用三值证据口径与订约主体；
2. S1 第939条：两类订约路径与约束力；
3. S2 第940条：新合同主体、成立与生效时点及提前终止。
各条的法源与解释在首次绑定处给出，后续直接引用。

**计量口径**：条件以三值证据（成立 / 不成立 / 未查明）表示，未查明不等于不成立；
时点为统一尺度的精确自然数序号，不直接采用日期标签。

**模型边界**：区分规范条件、外部法律认定与证据缺失。不核算业主大会表决比例，
不判断具体选聘程序合法性，不判断物业费金额、退出移交或终止后的继续服务义务。
-/

namespace CnLaw.Semantics.PropertyBinding

open CnLaw.LawSource CnLaw.Interpretation

/-! ## 共用三值证据口径与订约主体 -/

/-- 三值证据状态。no 不表示其他法律依据必然不存在。 -/
@[legal_model, legal_non_action]
inductive Evidence where
  | yes
  | no
  | unknown
  deriving DecidableEq, Repr

-- 三值是建模证据状态，不是法条中的实体类别或行为。
attribute [legal_auxiliary "条件已经证成的证据状态，非法定明列对象"] Evidence.yes
attribute [legal_auxiliary "已知条件不满足的证据状态，非法定明列对象"] Evidence.no
attribute [legal_auxiliary "尚未查明的证据状态，非法定明列对象"] Evidence.unknown

/-- 局部三值合取：明确不满足的条件可以阻断本规则。 -/
@[legal_auxiliary "三值合取的通用证据运算，不自行规定法律要件或效果"]
def both : Evidence → Evidence → Evidence
  | .no, _ => .no
  | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .unknown

/-- 局部三值析取：任一独立路径满足即可成立。 -/
@[legal_auxiliary "三值析取的通用证据运算，不自行规定法律路径"]
def either : Evidence → Evidence → Evidence
  | .yes, _ => .yes
  | _, .yes => .yes
  | .no, .no => .no
  | _, _ => .unknown

/-- 物业服务人的相对方订约主体：建设单位、业主委员会、业主（第939、940条明列），
以及范围外主体与身份未查明两种输入状态。 -/
@[legal_model, legal_non_action]
inductive Signer where
  | developer
  | committee
  | owners
  | other
  | unknown
  deriving DecidableEq, Repr

-- 其他和未知主体只服务于范围外与缺证分支，不冒充法条词项。
attribute [legal_auxiliary "非第939、940条所列订约主体的范围外输入"] Signer.other
attribute [legal_auxiliary "主体身份或资格尚未查明的输入，不是法定主体类别"] Signer.unknown

/-- 主体身份尚未查明，不等同于主体资格不满足。 -/
@[legal_model]
def roleEvidence (actual expected : Signer) : Evidence :=
  if actual = .unknown then .unknown
  else if actual = expected then .yes else .no

@[legal_auxiliary "三值证据运算的纯代数引理，不另设法律命题"]
private theorem both_yes (a b : Evidence) :
    both a b = .yes ↔ a = .yes ∧ b = .yes := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值证据运算的纯代数引理，不另设法律命题"]
private theorem either_yes (a b : Evidence) :
    either a b = .yes ↔ a = .yes ∨ b = .yes := by
  cases a <;> cases b <;> decide

private theorem developer_yes (s : Signer) :
    roleEvidence s .developer = .yes ↔ s = .developer := by
  cases s <;> decide

private theorem committee_yes (s : Signer) :
    roleEvidence s .committee = .yes ↔ s = .committee := by
  cases s <;> decide

private theorem owners_yes (s : Signer) :
    roleEvidence s .owners = .yes ↔ s = .owners := by
  cases s <;> decide

/-! ## S1 — 第939条 -/

/-- 民法典2020-05-28版，2021-01-01施行；采用登记的版别日，不以施行日替代。 -/
@[legal_source] def source939 : SourceText where
  provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 939, "1"⟩
  quotation := "建设单位依法与物业服务人订立的前期物业服务合同，以及业主委员会与业主大会依法选聘的物业服务人订立的物业服务合同，对业主具有法律约束力。"

/-- 第937条第2款：物业服务人的主体范围，作为两条订约路径的支持依据。 -/
@[legal_source] def source937p2 : SourceText where
  provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 937, "2"⟩
  quotation := "物业服务人包括物业服务企业和其他管理人。"

/-- 第465条第2款：合同相对性及“法律另有规定”的例外；第939条即属此类例外。 -/
@[legal_source] def source465p2 : SourceText where
  provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 465, "2"⟩
  quotation := "依法成立的合同，仅对当事人具有法律约束力，但是法律另有规定的除外。"

/-- 第502条第1款：合同成立与生效可以不同时，故约束力另行核验生效状态。 -/
@[legal_source] def source502p1 : SourceText where
  provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 502, "1"⟩
  quotation := "依法成立的合同，自成立时生效，但是法律另有规定或者当事人另有约定的除外。"

/-- 法释〔2009〕8号原第1条，2009-04-20通过、2009-10-01施行。
仅为历史对照；法释〔2020〕17号自2021-01-01删除原第1条。
未核定国家库身份，明确使用待登记键，不当作已登记编号。 -/
@[legal_source] def historicalPropertyArticle1 : SourceText where
  provision := ⟨.pending "property_service_disputes_2009" "最高人民法院关于审理物业服务纠纷案件具体应用法律若干问题的解释",
    "2009-04-20", .ordinary 1, "1"⟩
  quotation := "建设单位依法与物业服务企业签订的前期物业服务合同，以及业主委员会与业主大会依法选聘的物业服务企业签订的物业服务合同，对业主具有约束力。业主以其并非合同当事人为由提出抗辩的，人民法院不予支持。"

/-- 只列第939条的两种订约主体，不把第940条的业主订约路径移入。 -/
@[legal_model] def signer939Model : CnLaw.LegalModel (List Signer) where
  reading := {
    source := source939
    methods := [.literal]
    conclusion := "建设单位和业主委员会分别对应两类合同订约路径。"
    scopeNote := "只列物业服务人的相对方订约主体；建设单位的前期合同、业委会的依法选聘等条件仍由实际规则核验。"
    externalFacts := ["实际订约主体身份及相应资格。"] }
  expected := [.developer, .committee]

@[legal_model] def signer939Mapping : CnLaw.LegalModel.EnumerationMapping signer939Model where
  entries := [("建设单位", [.developer]), ("业主委员会", [.committee])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/--
lawfulConclusion：依法订约的外部法律认定。
assemblySelection：业主大会依法选聘的外部法律认定。
provider：符合本章物业服务人主体范围。
effective：合同在相关时点具有法律效力。
targetOwner：被主张合同约束力的人具有业主身份。
ownerSigned：该业主是否亲自签署合同。

effective 单独记录合同编通则下的效力事实，
不将合同成立与合同生效混同。
-/
@[legal_model]
structure BindingFacts where
  signer : Signer
  preliminary : Evidence
  provider : Evidence
  lawfulConclusion : Evidence
  assemblySelection : Evidence
  effective : Evidence
  targetOwner : Evidence
  ownerSigned : Evidence
  deriving DecidableEq, Repr

/-- 建设单位依法订立前期物业服务合同的路径。 -/
@[legal_model]
def preliminaryRoute (f : BindingFacts) : Evidence :=
  both (roleEvidence f.signer .developer)
    (both f.preliminary
      (both f.provider f.lawfulConclusion))

/-- 业委会与业主大会依法选聘的物业服务人订约的路径。 -/
@[legal_model]
def selectedRoute (f : BindingFacts) : Evidence :=
  both (roleEvidence f.signer .committee)
    (both f.assemblySelection
      (both f.provider f.lawfulConclusion))

/-- 第939条所列两类订约路径。 -/
@[legal_model]
def route939 (f : BindingFacts) : Evidence :=
  either (preliminaryRoute f) (selectedRoute f)

/--
在合同有效、对象具有业主身份的前提下，
核验第939条所规定的约束力。
-/
@[legal_model]
def binding939 (f : BindingFacts) : Evidence :=
  both (both f.targetOwner f.effective) (route939 f)

/-- 第939条两条订约路径及角色识别的实际中间判断；不是另造一套规则。 -/
@[legal_model] def route939ModelBinding :
    CnLaw.LegalModel ((BindingFacts → Evidence) × (BindingFacts → Evidence) ×
      (BindingFacts → Evidence) × (Signer → Signer → Evidence)) where
  reading := {
    source := source939
    methods := [.literal, .systematic]
    conclusion := "两种主体及其特有的前期合同或依法选聘条件分别核验，再按析取合并。"
    scopeNote := "只判断第939条所列订约路径，不因范围外主体就否定其他法律依据。"
    supporting := [⟨source937p2, .relatedProvision, "物业服务人包括企业及其他管理人；具体资格由外部核定。"⟩]
    assumptions := ["三值证据合取、析取及主体身份比较为本模块的建模约定。"]
    externalFacts := ["主体身份、前期合同性质、物业服务人资格、依法订约和依法选聘。"] }
  expected := (preliminaryRoute, selectedRoute, route939, roleEvidence)

/-- 实际约束力判断；历史条文仅说明沿革，不作为现行裁判依据。 -/
@[legal_model] def binding939ModelBinding : CnLaw.LegalModel (BindingFacts → Evidence) where
  reading := {
    source := source939
    methods := [.literal, .systematic, .historical]
    conclusion := "第939条是合同约束力扩及业主的特别规则；按原模型结合合同效力与业主身份核验相关时点的约束力，不要求业主本人签字。"
    scopeNote := "适用民法典2021-01-01施行后的相应法律事实；不判断表决程序、合同无效、物业费或个案过渡适用。"
    supporting := [⟨source937p2, .relatedProvision, "物业服务人的主体范围。"⟩,
      ⟨source465p2, .relatedProvision, "合同相对性及其法定例外。"⟩,
      ⟨source502p1, .relatedProvision, "合同成立与生效可不同时。"⟩,
      ⟨historicalPropertyArticle1, .historicalText, "法释〔2009〕8号原第1条；法释〔2020〕17号自2021-01-01删除，仅作历史对照。"⟩]
    assumptions := ["另记录现实效力、业主身份和三值证据；不把条件不满足推作合同当然无效。"]
    externalFacts := ["两类订约路径的法律事实、合同生效状态及被主张约束力者的业主身份。"] }
  expected := binding939

/-- 第939条代表定理：完整展开两类主体及订约路径。 -/
theorem art939_binding_iff (f : BindingFacts) :
    binding939 f = .yes ↔
      f.targetOwner = .yes ∧
      f.effective = .yes ∧
      ((f.signer = .developer ∧
        f.preliminary = .yes ∧
        f.provider = .yes ∧
        f.lawfulConclusion = .yes) ∨
       (f.signer = .committee ∧
        f.assemblySelection = .yes ∧
        f.provider = .yes ∧
        f.lawfulConclusion = .yes)) := by
  simp only [binding939, route939, preliminaryRoute,
    selectedRoute, both_yes, either_yes, developer_yes,
    committee_yes, and_assoc]

/-- 业主本人是否签署，不改变本条两类路径的判断。 -/
theorem art939_personal_signature_irrelevant
    (f : BindingFacts) (signature : Evidence) :
    binding939 { f with ownerSigned := signature } =
      binding939 f := by
  cases f <;> rfl

/-- 依法订约的证据缺失时，不能证成本条约束力。 -/
theorem art939_missing_lawful_conclusion
    (f : BindingFacts)
    (h : f.lawfulConclusion = .unknown) :
    binding939 f ≠ .yes := by
  intro hb
  rcases (art939_binding_iff f).mp hb with ⟨_, _, hr⟩
  rcases hr with ⟨_, _, _, hl⟩ | ⟨_, _, _, hl⟩
  · simp [h] at hl
  · simp [h] at hl

/-- 合同尚未生效，不能据本模型认定现实约束力。 -/
theorem art939_not_effective
    (f : BindingFacts)
    (h : f.effective = .no) :
    binding939 f = .no := by
  cases ho : f.targetOwner <;>
    simp [binding939, h, ho, both]

@[legal_auxiliary "S1建设单位路径的固定测试输入，不是额外法律判断"]
private def developerCase : BindingFacts where
  signer := .developer
  preliminary := .yes
  provider := .yes
  lawfulConclusion := .yes
  assemblySelection := .no
  effective := .yes
  targetOwner := .yes
  ownerSigned := .no

@[legal_auxiliary "S1业委会路径的固定测试输入，不是额外法律判断"]
private def committeeCase : BindingFacts :=
  { developerCase with
    signer := .committee
    preliminary := .no
    assemblySelection := .yes }

/-- S1：建设单位路径的正例与单变量反例。 -/
theorem s1_developer_counterexamples :
    binding939 developerCase = .yes ∧
    binding939
      { developerCase with lawfulConclusion := .no } = .no ∧
    binding939
      { developerCase with lawfulConclusion := .unknown } =
        .unknown ∧
    binding939
      { developerCase with provider := .no } = .no ∧
    binding939
      { developerCase with preliminary := .no } = .no ∧
    binding939
      { developerCase with signer := .other } = .no ∧
    binding939
      { developerCase with signer := .unknown } = .unknown := by
  decide

/-- S1：业委会路径的正例与选聘、效力及业主身份边界。 -/
theorem s1_committee_counterexamples :
    binding939 committeeCase = .yes ∧
    binding939
      { committeeCase with assemblySelection := .no } = .no ∧
    binding939
      { committeeCase with assemblySelection := .unknown } =
        .unknown ∧
    binding939
      { committeeCase with effective := .no } = .no ∧
    binding939
      { committeeCase with effective := .unknown } = .unknown ∧
    binding939
      { committeeCase with targetOwner := .no } = .no ∧
    binding939
      { committeeCase with targetOwner := .unknown } = .unknown ∧
    binding939
      { committeeCase with signer := .owners } = .no := by
  decide

-- 在两条路径的其他条件均满足时，法源名单与实际 route939 逐主体一致。
example (s : Signer) :
    route939 { developerCase with signer := s, assemblySelection := .yes } = .yes ↔
      s ∈ signer939Model.expected := by
  cases s <;> decide

-- 回归直接执行绑定的实际函数：原前期合同有效、未生效、效力缺证。
example : binding939ModelBinding.expected developerCase = .yes := by decide
example : binding939ModelBinding.expected
    { developerCase with effective := .no } = .no := by decide
example : binding939ModelBinding.expected
    { developerCase with effective := .unknown } = .unknown := by decide

/-! ## S2 — 第940条 -/

/-- 民法典第940条：新合同在前期合同届满前生效时，前期合同终止。 -/
@[legal_source] def source940 : SourceText where
  provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 940, "1"⟩
  quotation := "建设单位依法与物业服务人订立的前期物业服务合同约定的服务期限届满前，业主委员会或者业主与新物业服务人订立的物业服务合同生效的，前期物业服务合同终止。"

/-- 第490条第2款：未采用书面形式但已履行主要义务并被接受时合同成立；成立不必以签字为准。 -/
@[legal_source] def source490p2 : SourceText where
  provision := ⟨.registered "cn_03_001", "2020-05-28", .ordinary 490, "2"⟩
  quotation := "法律、行政法规规定或者当事人约定合同应当采用书面形式订立，当事人未采用书面形式但是一方已经履行主要义务，对方接受时，该合同成立。"

/-- 第940条新合同订约主体，不包含仅订立原前期合同的建设单位。 -/
@[legal_model] def replacementSigner940Model : CnLaw.LegalModel (List Signer) where
  reading := {
    source := source940
    methods := [.literal]
    conclusion := "新合同业主一侧订约主体为业主委员会或者业主。"
    scopeNote := "仅列新合同一侧主体；建设单位是原前期合同主体，业主身份不自动赋予代表权限。"
    externalFacts := ["新合同的实际订约主体及相应订约权限。"] }
  expected := [.committee, .owners]

@[legal_model] def replacementSigner940Mapping :
    CnLaw.LegalModel.EnumerationMapping replacementSigner940Model where
  entries := [("业主委员会", [.committee]), ("业主", [.owners])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/--
事件证据状态：
at t：截至证据快照，已确认事件在时点 t 实际发生；
notOccurred：已确认尚未发生；
unknown：尚不能查明。

预定生效日期不等同于已发生的法律生效事件。
时间为统一尺度的精确自然数序号，并非直接采用日期标签。
-/
@[legal_model, legal_non_action]
inductive Event where
  | at (time : Nat)
  | notOccurred
  | unknown
  deriving DecidableEq, Repr

-- Event 描述法律事件的证据及时间，构造子并非法定动作或明列类别。
attribute [legal_auxiliary "已确认发生的事件时点记录，非法定明列动作"] Event.at
attribute [legal_auxiliary "已确认事件尚未发生的证据记录，非法定明列动作"] Event.notOccurred
attribute [legal_auxiliary "事件证据缺失状态，非法定明列动作"] Event.unknown

/--
第940条的时间条件。

1. 仅签署、尚未生效，不触发提前终止。
2. 确认生效时点严格早于约定届满时点，才满足时间条件。
3. 生效恰逢届满，不属于届满前。
4. 缺失时间证据，不默认填零。
5. 生效早于订约或未订约却已生效的资料，
   留待核查追溯效力、其他成立方式或证据冲突。
-/
@[legal_model]
def timing940
    (signed effective : Event)
    (expiry : Option Nat) : Evidence :=
  match signed, effective with
  | .notOccurred, .at _ => .unknown
  | _, .notOccurred => .no
  | .notOccurred, .unknown => .no
  | .at s, .at e =>
      if e < s then .unknown
      else
        match expiry with
        | none => .unknown
        | some d => if e < d then .yes else .no
  | _, _ => .unknown

/--
old：被替代的前期物业服务合同。
old.effective 指被替代前的效力状态，
不指新合同生效后的状态。

newSigner：新合同业主一侧的订约主体。
owners 表示依法具有相应订约权限的业主一侧，
不意味着任一业主当然享有代表全体业主的权限。

newProvider：具备物业服务人身份，且属于本条的新物业服务人。
signed：新合同依法成立的时点，通常为签署时点。
effective：新合同依法生效的时点。
expiry：前期合同约定服务期限的届满时点。

主体权限、合同成立和生效均作为外部认定，
不在本模块内计算表决程序。
-/
@[legal_model]
structure TransitionFacts where
  old : BindingFacts
  newSigner : Signer
  newProvider : Evidence
  signed : Event
  effective : Event
  expiry : Option Nat
  deriving DecidableEq, Repr

/-- 第940条认可的新合同订约主体路径。 -/
@[legal_model]
def replacementSigner (s : Signer) : Evidence :=
  either (roleEvidence s .committee)
    (roleEvidence s .owners)

/--
仅判断第940条的提前终止路径。
不满足本条不代表前期合同必然继续有效。
-/
@[legal_model]
def earlyTermination940 (f : TransitionFacts) : Evidence :=
  both (both (preliminaryRoute f.old) f.old.effective)
    (both (replacementSigner f.newSigner)
      (both f.newProvider
        (timing940 f.signed f.effective f.expiry)))

/-- 主体与时间两个实际中间判断。精确时点而非日期标签决定届满边界。 -/
@[legal_model] def timing940ModelBinding :
    CnLaw.LegalModel ((Signer → Evidence) × (Event → Event → Option Nat → Evidence)) where
  reading := {
    source := source940
    methods := [.literal, .systematic]
    conclusion := "保留新合同订约主体路径；已查明成立、生效及届满时点时，按成立不晚于生效且生效严格早于届满核验。尚未生效、届满时生效及记录缺失分别处理。"
    scopeNote := "同一日期标签可能有不同真实时点；逆序或冲突保留待核，详见 art940_expiry_normalization_difference 和 art940_reversed_timing；不选择合同解释。"
    supporting := [⟨source490p2, .relatedProvision, "主要义务履行并获接受的合同成立路径，成立不等于必有实际签名。"⟩,
      ⟨source502p1, .relatedProvision, "法律或约定可以使成立与生效时间不同。"⟩]
    assumptions := ["统一精确时间尺度；Event.at 表示实际法律事件而非预约日期。",
      "普通时间顺序是对照口径；逆序、缺证等仍进入原三值规则，不排除追溯效力或其他成立解释。"]
    externalFacts := ["订约主体及其权限、新合同成立及实际生效时点、旧合同约定届满的精确时点。"] }
  expected := (replacementSigner, timing940)

/-- 第940条实际提前终止判断，保持原合同效力前提与三值结果。 -/
@[legal_model] def earlyTermination940ModelBinding : CnLaw.LegalModel (TransitionFacts → Evidence) where
  reading := {
    source := source940
    methods := [.literal, .systematic]
    conclusion := "原前期合同及其被替代前效力、新合同主体及实际生效时间均符合原规则时，确认第940条提前终止路径；仅签署不足。"
    scopeNote := "不将本条路径不满足推为原合同必然继续有效，不裁断表决、赔偿、退出或继续服务；保留精确届满及日期规范化分歧。"
    supporting := [⟨source939, .relatedProvision, "建设单位依法订立前期物业服务合同的主体与路径。"⟩,
      ⟨source937p2, .relatedProvision, "物业服务人主体范围。"⟩,
      ⟨source490p2, .relatedProvision, "其他依法成立方式须由外部事实认定。"⟩,
      ⟨source502p1, .relatedProvision, "成立与生效的区分。"⟩]
    assumptions := ["old.effective 记录被替代前的效力，不以终止后的状态反推。",
      "证据缺失及时间冲突沿用原判断；严格比较真实时点而非日期标签。"]
    externalFacts := ["原前期合同的依法订约及被替代前效力、新合同当事人及其资格、实际成立和生效、约定届满时点。"] }
  expected := earlyTermination940

-- 明列的新合同主体与实际角色判断逐项一致。
example (s : Signer) : replacementSigner s = .yes ↔
    s ∈ replacementSigner940Model.expected := by
  cases s <;> decide

/-- 第940条代表定理：主体、旧合同及新合同生效条件。 -/
theorem art940_earlyTermination_iff
    (f : TransitionFacts) :
    earlyTermination940 f = .yes ↔
      f.old.signer = .developer ∧
      f.old.preliminary = .yes ∧
      f.old.provider = .yes ∧
      f.old.lawfulConclusion = .yes ∧
      f.old.effective = .yes ∧
      (f.newSigner = .committee ∨ f.newSigner = .owners) ∧
      f.newProvider = .yes ∧
      timing940 f.signed f.effective f.expiry = .yes := by
  simp only [earlyTermination940, preliminaryRoute,
    replacementSigner, both_yes, either_yes,
    developer_yes, committee_yes, owners_yes, and_assoc]

/--
已知成立、生效与届满时点时，
正常时间顺序下的提前终止时间条件。
-/
theorem art940_known_timing_iff (s e d : Nat) :
    timing940 (.at s) (.at e) (some d) = .yes ↔
      s ≤ e ∧ e < d := by
  by_cases hs : e < s
  · have hn : ¬ s ≤ e := by omega
    simp [timing940, hs, hn]
  · have hse : s ≤ e := by omega
    by_cases hd : e < d
    · simp [timing940, hs, hd, hse]
    · simp [timing940, hs, hd, hse]

/-- 尚未生效时，签署与否均不能满足提前终止时间条件。 -/
theorem art940_not_effective
    (signed : Event) (expiry : Option Nat) :
    timing940 signed .notOccurred expiry = .no := by
  cases signed <;> rfl

/-- 已成立但缺少生效证据。 -/
theorem art940_missing_effect
    (s : Nat) (expiry : Option Nat) :
    timing940 (.at s) .unknown expiry = .unknown := by
  rfl

/-- 已知成立、生效事件，但缺少约定届满时间。 -/
theorem art940_missing_expiry (s e : Nat) :
    timing940 (.at s) (.at e) none = .unknown := by
  by_cases h : e < s <;> simp [timing940, h]

/-- 生效早于成立的记录不作自动法律否定。 -/
theorem art940_reversed_timing
    (s e : Nat) (expiry : Option Nat)
    (h : e < s) :
    timing940 (.at s) (.at e) expiry = .unknown := by
  simp [timing940, h]

/-- 生效恰逢约定届满时点，不属于提前终止。 -/
theorem art940_exact_expiry
    (s d : Nat) (h : s ≤ d) :
    timing940 (.at s) (.at d) (some d) = .no := by
  have hn : ¬ d < s := by omega
  simp [timing940, hn]

/-- 届满之后生效，不属于本条提前终止路径。 -/
theorem art940_after_expiry
    (s e d : Nat) (hs : s ≤ e) (hd : d ≤ e) :
    timing940 (.at s) (.at e) (some d) = .no := by
  have hn : ¬ e < s := by omega
  have hm : ¬ e < d := by omega
  simp [timing940, hn, hm]

/--
日期标签的规范化差异：
若查明的真实届满时点为 d，则在 d 生效不构成提前终止；
若查明真实届满时点为 d+1，则在 d 生效满足时间条件。

这不主张可以将已经确认的同一真实时点解释为届满前，
也不自行裁定合同日期标签的法律含义。
-/
theorem art940_expiry_normalization_difference
    (s d : Nat) (h : s ≤ d) :
    timing940 (.at s) (.at d) (some d) = .no ∧
    timing940 (.at s) (.at d) (some (d + 1)) = .yes := by
  constructor
  · exact art940_exact_expiry s d h
  · apply (art940_known_timing_iff s d (d + 1)).mpr
    exact ⟨h, by omega⟩

@[legal_auxiliary "S2精确时点的固定测试输入，不是额外法律判断"]
private def transitionCase : TransitionFacts where
  old := developerCase
  newSigner := .committee
  newProvider := .yes
  signed := .at 10
  effective := .at 19
  expiry := some 20

/-- S2：主体与依法订约条件的单变量反例。 -/
theorem s2_subject_counterexamples :
    earlyTermination940 transitionCase = .yes ∧
    earlyTermination940
      { transitionCase with newSigner := .owners } = .yes ∧
    earlyTermination940
      { transitionCase with newSigner := .other } = .no ∧
    earlyTermination940
      { transitionCase with newSigner := .unknown } = .unknown ∧
    earlyTermination940
      { transitionCase with newProvider := .no } = .no ∧
    earlyTermination940
      { transitionCase with newProvider := .unknown } = .unknown ∧
    earlyTermination940
      { transitionCase with
        old := { developerCase with lawfulConclusion := .no } } =
        .no ∧
    earlyTermination940
      { transitionCase with
        old := { developerCase with lawfulConclusion := .unknown } } =
        .unknown := by
  decide

/-- S2：只改变新合同生效事件，覆盖期限前、等于、期限后。 -/
theorem s2_effect_counterexamples :
    earlyTermination940 transitionCase = .yes ∧
    earlyTermination940
      { transitionCase with effective := .at 20 } = .no ∧
    earlyTermination940
      { transitionCase with effective := .at 21 } = .no ∧
    earlyTermination940
      { transitionCase with effective := .notOccurred } = .no ∧
    earlyTermination940
      { transitionCase with effective := .unknown } = .unknown ∧
    earlyTermination940
      { transitionCase with effective := .at 9 } = .unknown := by
  decide

/-- S2：签署证据、届满证据及时间记录冲突。 -/
theorem s2_evidence_counterexamples :
    earlyTermination940 transitionCase = .yes ∧
    earlyTermination940
      { transitionCase with signed := .unknown } = .unknown ∧
    earlyTermination940
      { transitionCase with signed := .notOccurred } = .unknown ∧
    earlyTermination940
      { transitionCase with expiry := none } = .unknown ∧
    earlyTermination940
      { transitionCase with expiry := some 19 } = .no := by
  decide

-- 对绑定的实际函数做回归，而不是另外定义一套期望函数。
example : earlyTermination940ModelBinding.expected transitionCase = .yes := by decide
example : earlyTermination940ModelBinding.expected
    { transitionCase with old := { developerCase with effective := .no } } = .no := by decide
example : earlyTermination940ModelBinding.expected
    { transitionCase with old := { developerCase with effective := .unknown } } = .unknown := by decide
-- 新合同成立时点即生效时点，且仍在原合同期限内。
example : earlyTermination940ModelBinding.expected
    { transitionCase with signed := .at 19 } = .yes := by decide
example : earlyTermination940ModelBinding.expected
    { transitionCase with effective := .notOccurred } = .no := by decide
example : earlyTermination940ModelBinding.expected
    { transitionCase with effective := .at 20 } = .no := by decide
example : earlyTermination940ModelBinding.expected
    { transitionCase with effective := .unknown } = .unknown := by decide
-- 同一真实生效时点，仅改变经核定的届满时点，保留原分歧证明的两端。
example (s d : Nat) (h : s ≤ d) :
    timing940ModelBinding.expected.2 (.at s) (.at d) (some d) = .no ∧
    timing940ModelBinding.expected.2 (.at s) (.at d) (some (d + 1)) = .yes :=
  art940_expiry_normalization_difference s d h

end CnLaw.Semantics.PropertyBinding
