import Init

/-!
# 直系晚辈代位继承、多分与适当分给

民法典第1125、1128、1129条及继承编解释（一）第16至18条。
适用2021年1月1日起施行的规则。

补充 Basic.lean 的代位继承深度模型，以及
Disqualification.lean 的继承权丧失模型。

失权状态须已综合第1125条的全部适用事由及宽恕例外。
区分代位资格、多分许可、适当分给许可与丧偶姻亲第一顺序资格。
不计算份额，不替代事实认定或司法裁量。
-/

namespace CnLaw.Semantics.Succession.RepresentationRelief

/-- 确认成立、确认不成立、缺证待核、证据冲突待核。 -/
inductive Fact where
  | yes
  | no
  | unknown
  | conflict
  deriving DecidableEq, Repr

def both : Fact → Fact → Fact
  | .no, _ => .no
  | _, .no => .no
  | .yes, .yes => .yes
  | .conflict, _ => .conflict
  | _, .conflict => .conflict
  | _, _ => .unknown

def either : Fact → Fact → Fact
  | .yes, _ => .yes
  | _, .yes => .yes
  | .no, .no => .no
  | .conflict, _ => .conflict
  | _, .conflict => .conflict
  | _, _ => .unknown

def negate : Fact → Fact
  | .yes => .no
  | .no => .yes
  | .unknown => .unknown
  | .conflict => .conflict

private theorem both_yes_iff (a b : Fact) :
    both a b = .yes ↔ a = .yes ∧ b = .yes := by
  cases a <;> cases b <;> decide

private theorem both_no_iff (a b : Fact) :
    both a b = .no ↔ a = .no ∨ b = .no := by
  cases a <;> cases b <;> decide

private theorem either_yes_iff (a b : Fact) :
    either a b = .yes ↔ a = .yes ∨ b = .yes := by
  cases a <;> cases b <;> decide

private theorem either_no_iff (a b : Fact) :
    either a b = .no ↔ a = .no ∧ b = .no := by
  cases a <;> cases b <;> decide

private theorem negate_yes_iff (a : Fact) :
    negate a = .yes ↔ a = .no := by
  cases a <;> decide

private theorem negate_no_iff (a : Fact) :
    negate a = .no ↔ a = .yes := by
  cases a <;> decide

/-- 同一被继承人、被代位人及直系晚辈申请人的事实。 -/
structure Case where
  -- 被继承人的子女先于被继承人死亡。
  predeceased : Fact
  -- 符合直系晚辈代位的法定亲属关系。
  directDescendant : Fact
  -- 涉及依法按法定继承处理的遗产。
  statutoryPart : Fact
  -- 其他适用资格已核实，不包含本模块判断的失权障碍。
  otherEligible : Fact
  -- 被代位人依第1125条最终丧失继承权。
  predecessorLost : Fact
  lacksWorkCapacity : Fact
  lacksLivelihoodSource : Fact
  -- 申请人对被继承人尽过主要赡养义务。
  mainSupport : Fact
  -- 申请人对被继承人尽赡养义务较多。
  substantialSupport : Fact
  deriving DecidableEq, Repr

/-- 共同适用前提，不要求被代位人尚保有继承权。 -/
def baseEligibility (c : Case) : Fact :=
  both c.predeceased
    (both c.directDescendant
      (both c.statutoryPart c.otherEligible))

/-- 解释第16、17条共同的困难条件。 -/
def hardship (c : Case) : Fact :=
  both c.lacksWorkCapacity c.lacksLivelihoodSource

/-- 第1128条第一款及解释第17条第一句。 -/
def representation (c : Case) : Fact :=
  both (baseEligibility c) (negate c.predecessorLost)

/-- 解释第16条：可以多分，不表示必须多分。 -/
def moreShare (c : Case) : Fact :=
  both (representation c)
    (either (hardship c) c.mainSupport)

/-- 解释第17条第二句：可以适当分给，不恢复代位资格。 -/
def appropriateGrant (c : Case) : Fact :=
  both (baseEligibility c)
    (both c.predecessorLost
      (either (hardship c) c.substantialSupport))

theorem base_yes_iff (c : Case) :
    baseEligibility c = .yes ↔
      c.predeceased = .yes ∧
      c.directDescendant = .yes ∧
      c.statutoryPart = .yes ∧
      c.otherEligible = .yes := by
  simp only [baseEligibility, both_yes_iff]

theorem base_no_iff (c : Case) :
    baseEligibility c = .no ↔
      c.predeceased = .no ∨
      c.directDescendant = .no ∨
      c.statutoryPart = .no ∨
      c.otherEligible = .no := by
  simp only [baseEligibility, both_no_iff]

theorem hardship_yes_iff (c : Case) :
    hardship c = .yes ↔
      c.lacksWorkCapacity = .yes ∧
      c.lacksLivelihoodSource = .yes := by
  simp only [hardship, both_yes_iff]

theorem hardship_no_iff (c : Case) :
    hardship c = .no ↔
      c.lacksWorkCapacity = .no ∨
      c.lacksLivelihoodSource = .no := by
  simp only [hardship, both_no_iff]

theorem representation_yes_iff (c : Case) :
    representation c = .yes ↔
      baseEligibility c = .yes ∧
      c.predecessorLost = .no := by
  simp only [representation, both_yes_iff, negate_yes_iff]

theorem representation_no_iff (c : Case) :
    representation c = .no ↔
      baseEligibility c = .no ∨
      c.predecessorLost = .yes := by
  simp only [representation, both_no_iff, negate_no_iff]

theorem more_yes_iff (c : Case) :
    moreShare c = .yes ↔
      representation c = .yes ∧
      (hardship c = .yes ∨ c.mainSupport = .yes) := by
  simp only [moreShare, both_yes_iff, either_yes_iff]

theorem more_no_iff (c : Case) :
    moreShare c = .no ↔
      representation c = .no ∨
      (hardship c = .no ∧ c.mainSupport = .no) := by
  simp only [moreShare, both_no_iff, either_no_iff]

theorem grant_yes_iff (c : Case) :
    appropriateGrant c = .yes ↔
      baseEligibility c = .yes ∧
      c.predecessorLost = .yes ∧
      (hardship c = .yes ∨ c.substantialSupport = .yes) := by
  simp only [appropriateGrant, both_yes_iff, either_yes_iff]

theorem grant_no_iff (c : Case) :
    appropriateGrant c = .no ↔
      baseEligibility c = .no ∨
      c.predecessorLost = .no ∨
      (hardship c = .no ∧ c.substantialSupport = .no) := by
  simp only [appropriateGrant, both_no_iff, either_no_iff]

/-- 已确定失权，不受申请人的困难或赡养事实影响。 -/
theorem loss_blocks_representation (c : Case)
    (h : c.predecessorLost = .yes) :
    representation c = .no := by
  exact (representation_no_iff c).2 (Or.inr h)

/-- 适当分给许可既不恢复代位资格，也不触发代位多分规则。 -/
theorem grant_never_restores_representation (c : Case)
    (h : appropriateGrant c = .yes) :
    representation c = .no ∧ moreShare c = .no := by
  have hl := ((grant_yes_iff c).1 h).2.1
  have hr := loss_blocks_representation c hl
  exact ⟨hr, (more_no_iff c).2 (Or.inl hr)⟩

/-- 共同前提成立时，失权缺证或证据冲突不得视为未失权。 -/
theorem unresolved_loss_preserved (c : Case)
    (h : baseEligibility c = .yes) :
    (c.predecessorLost = .unknown →
      representation c = .unknown) ∧
    (c.predecessorLost = .conflict →
      representation c = .conflict) := by
  constructor
  · intro hl
    simp [representation, h, hl, negate, both]
  · intro hl
    simp [representation, h, hl, negate, both]

/-- 同一被继承人的丧偶儿媳或丧偶女婿事实。 -/
structure WidowCase where
  -- 对应公婆或岳父母的丧偶姻亲关系。
  widowedInLaw : Fact
  mainSupport : Fact
  -- 其他独立资格，不包含是否再婚。
  otherEligible : Fact
  remarried : Fact
  deriving DecidableEq, Repr

/-- 第1129条及解释第18条。再婚不是排除条件。 -/
def firstOrder (w : WidowCase) : Fact :=
  both w.widowedInLaw
    (both w.mainSupport w.otherEligible)

theorem first_order_yes_iff (w : WidowCase) :
    firstOrder w = .yes ↔
      w.widowedInLaw = .yes ∧
      w.mainSupport = .yes ∧
      w.otherEligible = .yes := by
  simp only [firstOrder, both_yes_iff]

theorem first_order_no_iff (w : WidowCase) :
    firstOrder w = .no ↔
      w.widowedInLaw = .no ∨
      w.mainSupport = .no ∨
      w.otherEligible = .no := by
  simp only [firstOrder, both_no_iff]

theorem remarriage_invariant (w : WidowCase) (r : Fact) :
    firstOrder { w with remarried := r } = firstOrder w := by
  rfl

/-- 分别保留子女代位路径及丧偶姻亲自身继承路径。 -/
structure Outcome where
  childRepresentation : Fact
  childMoreShare : Fact
  childAppropriateGrant : Fact
  widowFirstOrder : Fact
  deriving DecidableEq, Repr

/-- c 对应 w 的子女，二者指向同一被继承人。 -/
def evaluate (c : Case) (w : WidowCase) : Outcome :=
  ⟨representation c, moreShare c, appropriateGrant c, firstOrder w⟩

/-- 解释第18条：姻亲自身资格及其事实变化不排斥子女路径。 -/
theorem widow_independent (c : Case) (w v : WidowCase) :
    (evaluate c w).childRepresentation =
      (evaluate c v).childRepresentation ∧
    (evaluate c w).childMoreShare =
      (evaluate c v).childMoreShare ∧
    (evaluate c w).childAppropriateGrant =
      (evaluate c v).childAppropriateGrant := by
  exact ⟨rfl, rfl, rfl⟩

theorem widow_and_child_coexist (c : Case) (w : WidowCase)
    (hc : representation c = .yes)
    (hw : firstOrder w = .yes) :
    (evaluate c w).childRepresentation = .yes ∧
    (evaluate c w).widowFirstOrder = .yes := by
  exact ⟨hc, hw⟩

private def sample : Case :=
  ⟨.yes, .yes, .yes, .yes, .no, .no, .no, .no, .no⟩

private def widowSample : WidowCase :=
  ⟨.yes, .yes, .yes, .no⟩

/-- 两种赡养判断分别输入，不能相互代填。
    此处包括人为构造的证据状态错配，不断言其为已查明事实。 -/
theorem support_threshold_witness :
    moreShare { sample with mainSupport := .yes } = .yes ∧
    appropriateGrant { sample with predecessorLost := .yes, mainSupport := .yes } = .no ∧
    moreShare { sample with substantialSupport := .yes } = .no ∧
    appropriateGrant { sample with predecessorLost := .yes, substantialSupport := .yes } = .yes := by
  decide

/-- 困难条件须同时满足；单独一项不足以触发困难路径。 -/
theorem hardship_double_condition_witness :
    moreShare { sample with lacksWorkCapacity := .yes } = .no ∧
    appropriateGrant { sample with predecessorLost := .yes, lacksLivelihoodSource := .yes } = .no ∧
    moreShare { sample with lacksWorkCapacity := .yes, lacksLivelihoodSource := .yes } = .yes ∧
    appropriateGrant { sample with predecessorLost := .yes, lacksWorkCapacity := .yes, lacksLivelihoodSource := .yes } = .yes := by
  decide

/-- 失权待核时，两种利益均不能仅凭赡养事实确认为成立。 -/
theorem missing_and_conflict_witness :
    let a := { sample with predecessorLost := .unknown, mainSupport := .yes, substantialSupport := .yes }
    let b := { a with predecessorLost := .conflict }
    representation a = .unknown ∧
    moreShare a = .unknown ∧
    appropriateGrant a = .unknown ∧
    representation b = .conflict ∧
    moreShare b = .conflict ∧
    appropriateGrant b = .conflict := by
  decide

/-- 已确认的独立赡养路径不因困难证据缺失或冲突而失效。 -/
theorem decisive_support_witness :
    moreShare { sample with lacksWorkCapacity := .unknown, lacksLivelihoodSource := .conflict, mainSupport := .yes } = .yes ∧
    appropriateGrant { sample with predecessorLost := .yes, lacksWorkCapacity := .unknown, lacksLivelihoodSource := .conflict, substantialSupport := .yes } = .yes := by
  decide

/-- 明确不满足先死亡前提，不能借适当分给恢复本专题资格。 -/
theorem no_predecease_witness :
    let c := { sample with predeceased := .no, predecessorLost := .conflict, mainSupport := .yes, substantialSupport := .yes }
    representation c = .no ∧
    moreShare c = .no ∧
    appropriateGrant c = .no := by
  decide

/-- 再婚、再婚缺证或冲突均不改变已成立的第一顺序资格。 -/
theorem remarriage_witness :
    firstOrder widowSample = .yes ∧
    firstOrder { widowSample with remarried := .yes } = .yes ∧
    firstOrder { widowSample with remarried := .unknown } = .yes ∧
    firstOrder { widowSample with remarried := .conflict } = .yes := by
  decide

/-- 姻亲赡养缺证或冲突不传递给已确认的子女代位资格。 -/
theorem widow_evidence_witness :
    let a := evaluate sample { widowSample with mainSupport := .unknown }
    let b := evaluate sample { widowSample with mainSupport := .conflict }
    a.widowFirstOrder = .unknown ∧
    b.widowFirstOrder = .conflict ∧
    a.childRepresentation = .yes ∧
    b.childRepresentation = .yes := by
  decide

/-- 两条继承路径同时成立的非空见证。 -/
theorem coexistence_witness :
    let o := evaluate sample { widowSample with remarried := .yes }
    o.childRepresentation = .yes ∧
    o.widowFirstOrder = .yes := by
  decide

end CnLaw.Semantics.Succession.RepresentationRelief
