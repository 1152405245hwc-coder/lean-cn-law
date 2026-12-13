import Std

/-!
# PropertyBinding — 民法典第939–940条

法源：《中华人民共和国民法典》，2020-05-28通过，
2021-01-01施行，第939、940条。
https://www.court.gov.cn/zixun/xiangqing/233181.html

司法解释版本：
法释〔2009〕8号原第1条属于历史依据。
法释〔2020〕17号修订决定第十四部分删除原第1条，
修订自2021-01-01施行。
https://www.court.gov.cn/zixun/xiangqing/282621.html

S1：物业服务合同对业主的约束力。
S2：新合同生效导致前期物业服务合同提前终止。

本模块区分规范条件、外部法律认定与证据缺失。
不核算业主大会表决比例，不判断具体选聘程序合法性，
不判断物业费金额、退出移交或终止后的继续服务义务。
-/

namespace CnLaw.Semantics.PropertyBinding

/-- 三值证据状态。no 不表示其他法律依据必然不存在。 -/
inductive Evidence where
  | yes
  | no
  | unknown
  deriving DecidableEq, Repr

/-- 局部三值合取：明确不满足的条件可以阻断本规则。 -/
def both : Evidence → Evidence → Evidence
  | .no, _ => .no
  | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .unknown

/-- 局部三值析取：任一独立路径满足即可成立。 -/
def either : Evidence → Evidence → Evidence
  | .yes, _ => .yes
  | _, .yes => .yes
  | .no, .no => .no
  | _, _ => .unknown

inductive Signer where
  | developer
  | committee
  | owners
  | other
  | unknown
  deriving DecidableEq, Repr

/-- 主体身份尚未查明，不等同于主体资格不满足。 -/
def roleEvidence (actual expected : Signer) : Evidence :=
  if actual = .unknown then .unknown
  else if actual = expected then .yes else .no

private theorem both_yes (a b : Evidence) :
    both a b = .yes ↔ a = .yes ∧ b = .yes := by
  cases a <;> cases b <;> decide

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
def preliminaryRoute (f : BindingFacts) : Evidence :=
  both (roleEvidence f.signer .developer)
    (both f.preliminary
      (both f.provider f.lawfulConclusion))

/-- 业委会与业主大会依法选聘的物业服务人订约的路径。 -/
def selectedRoute (f : BindingFacts) : Evidence :=
  both (roleEvidence f.signer .committee)
    (both f.assemblySelection
      (both f.provider f.lawfulConclusion))

/-- 第939条所列两类订约路径。 -/
def route939 (f : BindingFacts) : Evidence :=
  either (preliminaryRoute f) (selectedRoute f)

/--
在合同有效、对象具有业主身份的前提下，
核验第939条所规定的约束力。
-/
def binding939 (f : BindingFacts) : Evidence :=
  both (both f.targetOwner f.effective) (route939 f)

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

private def developerCase : BindingFacts where
  signer := .developer
  preliminary := .yes
  provider := .yes
  lawfulConclusion := .yes
  assemblySelection := .no
  effective := .yes
  targetOwner := .yes
  ownerSigned := .no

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

/-! ## S2 — 第940条 -/

/--
事件证据状态：
at t：截至证据快照，已确认事件在时点 t 实际发生；
notOccurred：已确认尚未发生；
unknown：尚不能查明。

预定生效日期不等同于已发生的法律生效事件。
时间为统一尺度的精确自然数序号，并非直接采用日期标签。
-/
inductive Event where
  | at (time : Nat)
  | notOccurred
  | unknown
  deriving DecidableEq, Repr

/--
第940条的时间条件。

1. 仅签署、尚未生效，不触发提前终止。
2. 确认生效时点严格早于约定届满时点，才满足时间条件。
3. 生效恰逢届满，不属于届满前。
4. 缺失时间证据，不默认填零。
5. 生效早于订约或未订约却已生效的资料，
   留待核查追溯效力、其他成立方式或证据冲突。
-/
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
structure TransitionFacts where
  old : BindingFacts
  newSigner : Signer
  newProvider : Evidence
  signed : Event
  effective : Event
  expiry : Option Nat
  deriving DecidableEq, Repr

/-- 第940条认可的新合同订约主体路径。 -/
def replacementSigner (s : Signer) : Evidence :=
  either (roleEvidence s .committee)
    (roleEvidence s .owners)

/--
仅判断第940条的提前终止路径。
不满足本条不代表前期合同必然继续有效。
-/
def earlyTermination940 (f : TransitionFacts) : Evidence :=
  both (both (preliminaryRoute f.old) f.old.effective)
    (both (replacementSigner f.newSigner)
      (both f.newProvider
        (timing940 f.signed f.effective f.expiry)))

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

end CnLaw.Semantics.PropertyBinding
