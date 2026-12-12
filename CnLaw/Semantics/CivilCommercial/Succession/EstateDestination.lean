import CnLaw.Semantics.CivilCommercial.Succession.TestamentaryBequestDiscretion

/-!
# 无人继承又无人受遗赠的遗产归属与酌给诉请

依据《中华人民共和国民法典》第1131、1160条及
《最高人民法院关于适用〈中华人民共和国民法典〉继承编的解释（一）》
第41条，均自2021年1月1日起施行。

本模块区分遗产法定归属、酌给资格与法院适当分给义务。
所有事实均由外部核定，缺证不等于否定。
不计算具体份额，不修改既有遗产分配引擎。
-/

namespace CnLaw.Semantics.EstateDestination

/-- 已证实、已证否与待核定。 -/
inductive Evidence where
  | yes
  | no
  | pending
  deriving Repr, DecidableEq

namespace Evidence

def both : Evidence → Evidence → Evidence
  | .no, _ => .no
  | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .pending

def either : Evidence → Evidence → Evidence
  | .yes, _ => .yes
  | _, .yes => .yes
  | .no, .no => .no
  | _, _ => .pending

def ofBool : Bool → Evidence
  | true => .yes
  | false => .no

end Evidence

/-- 针对已经界定的待处理遗产，独立核定第1160条各项事实。 -/
structure EstateFacts where
  noHeir : Evidence
  noLegatee : Evidence
  collectiveMember : Evidence
  deriving Repr, DecidableEq

/-- 第1160条法定归属。
国家分支附公益用途要求；集体分支指死者生前所在集体。 -/
inductive Destination where
  | stateForPublicWelfare
  | memberCollective
  | notApplicable
  | pending
  deriving Repr, DecidableEq

/-- 第1160条：无人继承与无人受遗赠必须同时成立。 -/
def escheatGate (e : EstateFacts) : Evidence :=
  Evidence.both e.noHeir e.noLegatee

/-- 第1160条：按生前集体成员身份确定法定归属。 -/
def destination (e : EstateFacts) : Destination :=
  match escheatGate e with
  | .no => .notApplicable
  | .pending => .pending
  | .yes =>
    match e.collectiveMember with
    | .yes => .memberCollective
    | .no => .stateForPublicWelfare
    | .pending => .pending

/-- 第1131条资格事实与第41条取得遗产诉请分别核定。 -/
structure ClaimFacts where
  nonHeir : Evidence
  reliedOnDecedent : Evidence
  substantiallySupportedDecedent : Evidence
  seeksEstateInCourt : Evidence
  deriving Repr, DecidableEq

/-- 第1131条：继承人以外且满足两项扶养情形之一。 -/
def eligibility (n d s : Evidence) : Evidence :=
  Evidence.both n (Evidence.either d s)

def claimantEligibility (c : ClaimFacts) : Evidence :=
  eligibility c.nonHeir c.reliedOnDecedent
    c.substantiallySupportedDecedent

/-- 第41条规范义务，不代表具体判决或确定份额。 -/
inductive AllotmentDuty where
  | mustAllotAppropriately
  | notTriggered
  | pending
  deriving Repr, DecidableEq

/-- 第41条：法定归属场景、酌给资格及取得遗产诉请同时成立，
人民法院应当视情况适当分给遗产。
国家与集体两种归属均适用，具体归属主体待核不改变共同规则。 -/
def art41Duty (e : EstateFacts) (c : ClaimFacts) : AllotmentDuty :=
  match Evidence.both
    (Evidence.both (escheatGate e) (claimantEligibility c))
    c.seeksEstateInCourt with
  | .yes => .mustAllotAppropriately
  | .no => .notTriggered
  | .pending => .pending

/-! ## 一、第1160条双重条件与法定归属 -/

/-- 双重条件成立的充要条件。 -/
theorem art1160_gate_yes_iff (e : EstateFacts) :
    escheatGate e = .yes ↔
      e.noHeir = .yes ∧ e.noLegatee = .yes := by
  cases e with
  | mk h l m =>
    cases h <;> cases l <;> cases m <;> decide

/-- 任一条件被证否，即排除本条归属规则。 -/
theorem art1160_gate_no_iff (e : EstateFacts) :
    escheatGate e = .no ↔
      e.noHeir = .no ∨ e.noLegatee = .no := by
  cases e with
  | mk h l m =>
    cases h <;> cases l <;> cases m <;> decide

/-- 无已证否条件且至少一项待核时，双重条件待核。 -/
theorem art1160_gate_pending_iff (e : EstateFacts) :
    escheatGate e = .pending ↔
      e.noHeir ≠ .no ∧ e.noLegatee ≠ .no ∧
        (e.noHeir = .pending ∨ e.noLegatee = .pending) := by
  cases e with
  | mk h l m =>
    cases h <;> cases l <;> cases m <;> decide

/-- 双重条件成立且生前并非集体成员，归国家所有并用于公益事业。 -/
theorem art1160_state_iff (e : EstateFacts) :
    destination e = .stateForPublicWelfare ↔
      e.noHeir = .yes ∧ e.noLegatee = .yes ∧
        e.collectiveMember = .no := by
  cases e with
  | mk h l m =>
    cases h <;> cases l <;> cases m <;> decide

/-- 双重条件成立且生前为集体成员，归其所在集体所有。 -/
theorem art1160_collective_iff (e : EstateFacts) :
    destination e = .memberCollective ↔
      e.noHeir = .yes ∧ e.noLegatee = .yes ∧
        e.collectiveMember = .yes := by
  cases e with
  | mk h l m =>
    cases h <;> cases l <;> cases m <;> decide

/-- 双重条件不成立时，不适用第1160条。 -/
theorem art1160_not_applicable_iff (e : EstateFacts) :
    destination e = .notApplicable ↔
      escheatGate e = .no := by
  cases e with
  | mk h l m =>
    cases h <;> cases l <;> cases m <;> decide

/-- 双重条件待核，或双重条件成立但成员身份待核，
均不得直接确定具体归属分支。 -/
theorem art1160_destination_pending_iff (e : EstateFacts) :
    destination e = .pending ↔
      escheatGate e = .pending ∨
        (escheatGate e = .yes ∧ e.collectiveMember = .pending) := by
  cases e with
  | mk h l m =>
    cases h <;> cases l <;> cases m <;> decide

/-! ## 二、第1131条资格的三态扩展 -/

/-- 资格成立的完整充要条件。 -/
theorem art1131_eligibility_yes_iff (n d s : Evidence) :
    eligibility n d s = .yes ↔
      n = .yes ∧ (d = .yes ∨ s = .yes) := by
  cases n <;> cases d <;> cases s <;> decide

/-- 已证实不是继承人以外之人，或两项扶养情形均被证否，
则不具备本条资格。 -/
theorem art1131_eligibility_no_iff (n d s : Evidence) :
    eligibility n d s = .no ↔
      n = .no ∨ (d = .no ∧ s = .no) := by
  cases n <;> cases d <;> cases s <;> decide

/-- 非继承人条件及扶养择一条件均未被证否，
且至少一个条件待核时，资格待核。 -/
theorem art1131_eligibility_pending_iff (n d s : Evidence) :
    eligibility n d s = .pending ↔
      n ≠ .no ∧ Evidence.either d s ≠ .no ∧
        (n = .pending ∨ Evidence.either d s = .pending) := by
  cases n <;> cases d <;> cases s <;> decide

/-- 第一项扶养情形单独足以满足扶养条件。 -/
theorem art1131_dependent_sufficient (s : Evidence) :
    eligibility .yes .yes s = .yes := by
  cases s <;> decide

/-- 第二项扶养情形单独足以满足扶养条件。 -/
theorem art1131_supporter_sufficient (d : Evidence) :
    eligibility .yes d .yes = .yes := by
  cases d <;> decide

/-- 在布尔事实及主体分类口径一致时，与既有1131条资格模型相容。
本定理不把旧模型的法定继承人字段直接当成完整的继承人调查。 -/
theorem art1131_known_compatibility
    (c : CnLaw.Semantics.TestamentaryBequestDiscretion.Art1131EstateShareCase) :
    eligibility (Evidence.ofBool (!c.isStatutoryHeir))
      (Evidence.ofBool c.reliedOnDecedentSupport)
      (Evidence.ofBool c.supportedDecedentSubstantially) =
    Evidence.ofBool
      (CnLaw.Semantics.TestamentaryBequestDiscretion.isEligibleForArt1131Share c) := by
  cases c with
  | mk h d s net amt =>
    cases h <;> cases d <;> cases s <;> rfl

/-! ## 三、继承编解释（一）第41条 -/

/-- 应当视情况适当分给遗产的三项触发条件。 -/
theorem art41_required_iff (e : EstateFacts) (c : ClaimFacts) :
    art41Duty e c = .mustAllotAppropriately ↔
      escheatGate e = .yes ∧ claimantEligibility c = .yes ∧
        c.seeksEstateInCourt = .yes := by
  unfold art41Duty
  generalize escheatGate e = g
  generalize claimantEligibility c = k
  generalize c.seeksEstateInCourt = q
  cases g <;> cases k <;> cases q <;> decide

/-- 任一触发条件被证否，仅排除第41条特定义务的触发。 -/
theorem art41_not_triggered_iff (e : EstateFacts) (c : ClaimFacts) :
    art41Duty e c = .notTriggered ↔
      escheatGate e = .no ∨ claimantEligibility c = .no ∨
        c.seeksEstateInCourt = .no := by
  unfold art41Duty
  generalize escheatGate e = g
  generalize claimantEligibility c = k
  generalize c.seeksEstateInCourt = q
  cases g <;> cases k <;> cases q <;> decide

/-- 三项条件均未被证否，且至少一项待核时，义务待核。 -/
theorem art41_pending_iff (e : EstateFacts) (c : ClaimFacts) :
    art41Duty e c = .pending ↔
      escheatGate e ≠ .no ∧ claimantEligibility c ≠ .no ∧
      c.seeksEstateInCourt ≠ .no ∧
        (escheatGate e = .pending ∨
          claimantEligibility c = .pending ∨
          c.seeksEstateInCourt = .pending) := by
  unfold art41Duty
  generalize escheatGate e = g
  generalize claimantEligibility c = k
  generalize c.seeksEstateInCourt = q
  cases g <;> cases k <;> cases q <;> decide

/-- 第41条同时覆盖国家及集体归属。
仅变更生前集体成员事实，不改变其共同义务。 -/
theorem art41_membership_independent
    (e : EstateFacts) (c : ClaimFacts) (m : Evidence) :
    art41Duty { e with collectiveMember := m } c =
      art41Duty e c := by
  rfl

/-- 第1131条资格与第41条诉请是独立条件。 -/
theorem art1131_eligibility_claim_independent
    (c : ClaimFacts) (q : Evidence) :
    claimantEligibility { c with seeksEstateInCourt := q } =
      claimantEligibility c := by
  rfl

/-- 第41条要求酌给不等同于改变第1160条规定的归属分支。
此处只证明法定归属分类，不证明国家或集体实得全部遗产。 -/
theorem art41_required_implies_escheat_gate
    (e : EstateFacts) (c : ClaimFacts)
    (h : art41Duty e c = .mustAllotAppropriately) :
    escheatGate e = .yes :=
  ((art41_required_iff e c).mp h).1

/-! ## 四、边界反例 -/

/-- 无人继承不能替代无人受遗赠，反向亦然；缺证不能替代证实。 -/
theorem art1160_dual_gate_examples :
    destination ⟨.yes, .no, .no⟩ = .notApplicable ∧
    destination ⟨.no, .yes, .yes⟩ = .notApplicable ∧
    destination ⟨.yes, .pending, .no⟩ = .pending ∧
    destination ⟨.pending, .yes, .yes⟩ = .pending ∧
    destination ⟨.pending, .no, .pending⟩ = .notApplicable := by
  decide

/-- 仅切换生前集体成员事实，得到不同归属；缺证不默认归国家。 -/
theorem art1160_membership_examples :
    destination ⟨.yes, .yes, .no⟩ = .stateForPublicWelfare ∧
    destination ⟨.yes, .yes, .yes⟩ = .memberCollective ∧
    destination ⟨.yes, .yes, .pending⟩ = .pending := by
  decide

/-- 两项扶养分支均可独立成立；继承人排除及缺证独立保留。 -/
theorem art1131_eligibility_examples :
    eligibility .yes .yes .no = .yes ∧
    eligibility .yes .no .yes = .yes ∧
    eligibility .yes .yes .yes = .yes ∧
    eligibility .no .yes .yes = .no ∧
    eligibility .pending .yes .yes = .pending ∧
    eligibility .yes .pending .no = .pending ∧
    eligibility .yes .no .no = .no := by
  decide

/-- 国家、集体两种归属及具体成员身份待核时，
均可满足第41条共同触发条件。 -/
theorem art41_destination_examples :
    let c : ClaimFacts := ⟨.yes, .yes, .no, .yes⟩
    art41Duty ⟨.yes, .yes, .no⟩ c = .mustAllotAppropriately ∧
    art41Duty ⟨.yes, .yes, .yes⟩ c = .mustAllotAppropriately ∧
    art41Duty ⟨.yes, .yes, .pending⟩ c = .mustAllotAppropriately := by
  decide

/-- 仅变更取得遗产诉请事实，不改变资格，但改变第41条义务。 -/
theorem art41_claim_examples :
    let e : EstateFacts := ⟨.yes, .yes, .no⟩
    let c : ClaimFacts := ⟨.yes, .no, .yes, .yes⟩
    art41Duty e c = .mustAllotAppropriately ∧
    art41Duty e { c with seeksEstateInCourt := .no } = .notTriggered ∧
    art41Duty e { c with seeksEstateInCourt := .pending } = .pending ∧
    claimantEligibility { c with seeksEstateInCourt := .no } = .yes := by
  decide

/-- 提出诉请不能替代资格或双重归属条件；相关缺证不自动否定。 -/
theorem art41_missing_conditions_examples :
    art41Duty ⟨.yes, .yes, .no⟩ ⟨.no, .yes, .yes, .yes⟩ =
      .notTriggered ∧
    art41Duty ⟨.yes, .no, .no⟩ ⟨.yes, .yes, .no, .yes⟩ =
      .notTriggered ∧
    art41Duty ⟨.yes, .pending, .no⟩ ⟨.yes, .yes, .no, .yes⟩ =
      .pending ∧
    art41Duty ⟨.yes, .yes, .no⟩ ⟨.pending, .yes, .no, .yes⟩ =
      .pending := by
  decide

end CnLaw.Semantics.EstateDestination
