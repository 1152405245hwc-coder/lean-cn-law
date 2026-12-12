import Init

/-!
# 遗嘱实质效力、撤回与变更

依据《民法典》第1142条第1、2款、第1143条及
《最高人民法院关于适用〈中华人民共和国民法典〉继承编的解释（一）》
第26、28条，均自2021年1月1日起施行。

整体无效、局部无效、撤回及变更分别记录，不相互覆盖。
事实由外部依法认定，缺证或尚未解决的争议不视为否。
未触发本模块规则不等于遗嘱有效。

排除遗嘱形式、数份遗嘱排序、继承资格、必留份及遗产分配。
-/

namespace CnLaw.Semantics.WillDisposition

/-- 肯定、否定及待核事实；否定须有事实依据。 -/
inductive Finding where
  | yes
  | no
  | pending
  deriving DecidableEq, Repr

def either : Finding → Finding → Finding
  | .yes, _ => .yes
  | _, .yes => .yes
  | .no, .no => .no
  | _, _ => .pending

def both : Finding → Finding → Finding
  | .no, _ => .no
  | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .pending

theorem either_yes_iff (a b : Finding) :
    either a b = .yes ↔ a = .yes ∨ b = .yes := by
  cases a <;> cases b <;> decide

theorem either_no_iff (a b : Finding) :
    either a b = .no ↔ a = .no ∧ b = .no := by
  cases a <;> cases b <;> decide

theorem both_yes_iff (a b : Finding) :
    both a b = .yes ↔ a = .yes ∧ b = .yes := by
  cases a <;> cases b <;> decide

theorem both_no_iff (a b : Finding) :
    both a b = .no ↔ a = .no ∨ b = .no := by
  cases a <;> cases b <;> decide

/-! ## 一、整体无效：第1143条第1至3款、解释第28条 -/

inductive Capacity where
  | full
  | incapable
  | limited
  | unknown
  deriving DecidableEq, Repr

structure WillFacts where
  atMaking : Capacity
  laterCapacity : Capacity
  nonGenuine : Finding
  inducedByFraud : Finding
  inducedByCoercion : Finding
  forged : Finding
  deriving DecidableEq, Repr

/-- 第1143条第1款、解释第28条：仅以立遗嘱时的能力判断。 -/
def capacityInvalid : Capacity → Finding
  | .full => .no
  | .incapable | .limited => .yes
  | .unknown => .pending

/-- 各整体无效事由单独保留，不以首个命中原因替代其余原因。 -/
structure WholeReasons where
  capacity : Finding
  nonGenuine : Finding
  fraud : Finding
  coercion : Finding
  forgery : Finding
  deriving DecidableEq, Repr

def wholeReasons (w : WillFacts) : WholeReasons :=
  ⟨capacityInvalid w.atMaking, w.nonGenuine,
    w.inducedByFraud, w.inducedByCoercion, w.forged⟩

def WholeReasons.invalidity (r : WholeReasons) : Finding :=
  either r.capacity
    (either r.nonGenuine
      (either r.fraud (either r.coercion r.forgery)))

theorem capacity_invalid_iff (c : Capacity) :
    capacityInvalid c = .yes ↔
      c = .incapable ∨ c = .limited := by
  cases c <;> decide

theorem capacity_not_triggered_iff (c : Capacity) :
    capacityInvalid c = .no ↔ c = .full := by
  cases c <;> decide

theorem capacity_pending_iff (c : Capacity) :
    capacityInvalid c = .pending ↔ c = .unknown := by
  cases c <;> decide

/-- 事后恢复或丧失完全行为能力均不改变本遗嘱的整体事由。 -/
theorem later_capacity_independent (w : WillFacts) (c : Capacity) :
    wholeReasons { w with laterCapacity := c } = wholeReasons w := by
  rfl

theorem whole_invalid_iff (w : WillFacts) :
    (wholeReasons w).invalidity = .yes ↔
      (w.atMaking = .incapable ∨ w.atMaking = .limited) ∨
      w.nonGenuine = .yes ∨
      w.inducedByFraud = .yes ∨
      w.inducedByCoercion = .yes ∨
      w.forged = .yes := by
  simp only [WholeReasons.invalidity, wholeReasons,
    either_yes_iff, capacity_invalid_iff]

theorem whole_not_triggered_iff (w : WillFacts) :
    (wholeReasons w).invalidity = .no ↔
      w.atMaking = .full ∧
      w.nonGenuine = .no ∧
      w.inducedByFraud = .no ∧
      w.inducedByCoercion = .no ∧
      w.forged = .no := by
  simp only [WholeReasons.invalidity, wholeReasons,
    either_no_iff, capacity_not_triggered_iff]

/-! ## 二、局部无效：第1143条第4款、解释第26条 -/

/-- 每项输入限于可独立识别的处分内容。
混合财产权属应先按可识别的权属部分拆分，不在此计算份额。 -/
inductive Ownership where
  | own
  | state
  | collective
  | another
  | unknown
  deriving DecidableEq, Repr

def propertyInvalid : Ownership → Finding
  | .own => .no
  | .state | .collective | .another => .yes
  | .unknown => .pending

theorem foreign_property_iff (o : Ownership) :
    propertyInvalid o = .yes ↔
      o = .state ∨ o = .collective ∨ o = .another := by
  cases o <;> decide

theorem property_not_triggered_iff (o : Ownership) :
    propertyInvalid o = .no ↔ o = .own := by
  cases o <;> decide

theorem property_pending_iff (o : Ownership) :
    propertyInvalid o = .pending ↔ o = .unknown := by
  cases o <;> decide

/-! ## 三、撤回与变更：第1142条第1、2款 -/

/-- 单个候选行为针对当前处分内容的已认定事实。
仅有处分意向、第三人行为或者非民事法律行为均不足以
肯定触发第1142条第2款。
行为性质、归属、先后及相反关系均由外部认定。 -/
structure ContraryAct where
  byTestator : Finding
  afterMaking : Finding
  civilLegalAct : Finding
  opposesItem : Finding
  deriving DecidableEq, Repr

/-- 第1142条第2款：四项要素须同时具备。 -/
def contraryWithdrawal (a : ContraryAct) : Finding :=
  both a.byTestator
    (both a.afterMaking
      (both a.civilLegalAct a.opposesItem))

theorem contrary_withdrawal_iff (a : ContraryAct) :
    contraryWithdrawal a = .yes ↔
      a.byTestator = .yes ∧
      a.afterMaking = .yes ∧
      a.civilLegalAct = .yes ∧
      a.opposesItem = .yes := by
  simp only [contraryWithdrawal, both_yes_iff]

theorem contrary_not_triggered_iff (a : ContraryAct) :
    contraryWithdrawal a = .no ↔
      a.byTestator = .no ∨
      a.afterMaking = .no ∨
      a.civilLegalAct = .no ∨
      a.opposesItem = .no := by
  simp only [contraryWithdrawal, both_no_iff]

/-- 汇集针对同一处分的多个候选行为。
remaining 表示未列出的其他行为中是否存在符合条件的行为；
未穷尽调查时应为 pending，而不能默认 no。 -/
def contraryFrom (remaining : Finding) :
    List ContraryAct → Finding
  | [] => remaining
  | a :: rest =>
      either (contraryWithdrawal a) (contraryFrom remaining rest)

theorem contrary_empty (remaining : Finding) :
    contraryFrom remaining [] = remaining := by
  rfl

theorem contrary_cons_yes_iff (remaining : Finding)
    (a : ContraryAct) (rest : List ContraryAct) :
    contraryFrom remaining (a :: rest) = .yes ↔
      contraryWithdrawal a = .yes ∨
      contraryFrom remaining rest = .yes := by
  exact either_yes_iff _ _

theorem contrary_cons_no_iff (remaining : Finding)
    (a : ContraryAct) (rest : List ContraryAct) :
    contraryFrom remaining (a :: rest) = .no ↔
      contraryWithdrawal a = .no ∧
      contraryFrom remaining rest = .no := by
  exact either_no_iff _ _

/-- 每项处分独立提供事实。

explicitWithdrawal / explicitChange：依法认定遗嘱人对自己
所立遗嘱的该项内容已有效行使撤回或变更权。
第1142条第1款赋予权利，并非要求必须行使。
全遗嘱撤回或变更应将事实归入其覆盖的各项内容。
变更仅记录原内容被变更，不判断替代内容是否合法有效。

tampered：本项内容确被篡改，不等同整份遗嘱系伪造。 -/
structure ItemFacts where
  ownership : Ownership
  tampered : Finding
  explicitWithdrawal : Finding
  explicitChange : Finding
  contraryActs : List ContraryAct
  remainingContrary : Finding
  deriving DecidableEq, Repr

structure ItemReasons where
  foreignProperty : Finding
  tampering : Finding
  explicitWithdrawal : Finding
  explicitChange : Finding
  deemedWithdrawal : Finding
  deriving DecidableEq, Repr

def itemReasons (i : ItemFacts) : ItemReasons :=
  ⟨propertyInvalid i.ownership, i.tampered,
    i.explicitWithdrawal, i.explicitChange,
    contraryFrom i.remainingContrary i.contraryActs⟩

def ItemReasons.invalidity (r : ItemReasons) : Finding :=
  either r.foreignProperty r.tampering

def ItemReasons.withdrawal (r : ItemReasons) : Finding :=
  either r.explicitWithdrawal r.deemedWithdrawal

theorem item_invalid_iff (i : ItemFacts) :
    (itemReasons i).invalidity = .yes ↔
      (i.ownership = .state ∨ i.ownership = .collective ∨
        i.ownership = .another) ∨
      i.tampered = .yes := by
  simp only [ItemReasons.invalidity, itemReasons,
    either_yes_iff, foreign_property_iff]

theorem item_not_triggered_iff (i : ItemFacts) :
    (itemReasons i).invalidity = .no ↔
      i.ownership = .own ∧ i.tampered = .no := by
  simp only [ItemReasons.invalidity, itemReasons,
    either_no_iff, property_not_triggered_iff]

theorem withdrawal_iff (i : ItemFacts) :
    (itemReasons i).withdrawal = .yes ↔
      i.explicitWithdrawal = .yes ∨
      contraryFrom i.remainingContrary i.contraryActs = .yes := by
  simp only [ItemReasons.withdrawal, itemReasons, either_yes_iff]

theorem withdrawal_not_triggered_iff (i : ItemFacts) :
    (itemReasons i).withdrawal = .no ↔
      i.explicitWithdrawal = .no ∧
      contraryFrom i.remainingContrary i.contraryActs = .no := by
  simp only [ItemReasons.withdrawal, itemReasons, either_no_iff]

theorem explicit_change_preserved (i : ItemFacts) :
    (itemReasons i).explicitChange = i.explicitChange := by
  rfl

/-- 单独改变明确变更事实，不改变撤回或局部无效事由。 -/
theorem change_independent (i : ItemFacts) (f : Finding) :
    (itemReasons { i with explicitChange := f }).withdrawal =
      (itemReasons i).withdrawal ∧
    (itemReasons { i with explicitChange := f }).invalidity =
      (itemReasons i).invalidity := by
  exact ⟨rfl, rfl⟩

/-! ## 四、组合判断：保留全部原因及作用范围 -/

structure Report where
  whole : WholeReasons
  item : ItemReasons
  deriving DecidableEq, Repr

/-- 当前处分受整体无效或本项无效影响的汇总。
不将撤回、变更混同于无效，不输出最终有效性。 -/
def Report.invalidity (r : Report) : Finding :=
  either r.whole.invalidity r.item.invalidity

def assess (w : WillFacts) (i : ItemFacts) : Report :=
  ⟨wholeReasons w, itemReasons i⟩

def assessMany (w : WillFacts) (items : List ItemFacts) :
    List Report :=
  items.map (assess w)

theorem combined_invalidity_iff (w : WillFacts) (i : ItemFacts) :
    (assess w i).invalidity = .yes ↔
      (wholeReasons w).invalidity = .yes ∨
      (itemReasons i).invalidity = .yes := by
  exact either_yes_iff _ _

theorem combined_not_triggered_iff (w : WillFacts) (i : ItemFacts) :
    (assess w i).invalidity = .no ↔
      (wholeReasons w).invalidity = .no ∧
      (itemReasons i).invalidity = .no := by
  exact either_no_iff _ _

/-- 改变局部事实不会污染整体无效原因。 -/
theorem whole_reasons_independent (w : WillFacts) (i j : ItemFacts) :
    (assess w i).whole = (assess w j).whole := by
  rfl

/-- 整体无效事实变化不会抹去局部无效、撤回及变更原因。 -/
theorem item_reasons_independent (w v : WillFacts) (i : ItemFacts) :
    (assess w i).item = (assess v i).item := by
  rfl

/-- 修改任一处分前后的相邻处分不受影响。
前段和后段均可为任意长度。 -/
theorem unrelated_items_unchanged
    (w : WillFacts) (i j : ItemFacts)
    (beforeItems afterItems : List ItemFacts) :
    assessMany w (beforeItems ++ (i :: afterItems)) =
      assessMany w beforeItems ++ (assess w i :: assessMany w afterItems) ∧
    assessMany w (beforeItems ++ (j :: afterItems)) =
      assessMany w beforeItems ++ (assess w j :: assessMany w afterItems) := by
  simp [assessMany, List.map_append]

/-! ## 五、边界及并存原因算例 -/

def clearWill : WillFacts :=
  ⟨.full, .full, .no, .no, .no, .no⟩

def clearItem : ItemFacts :=
  ⟨.own, .no, .no, .no, [], .no⟩

def qualifyingAct : ContraryAct :=
  ⟨.yes, .yes, .yes, .yes⟩

/-- 后来恢复完全能力不能补正原遗嘱的能力缺陷；
后来丧失完全能力也不新增该缺陷。 -/
theorem capacity_changes_examples :
    (wholeReasons { clearWill with atMaking := .incapable }).invalidity = .yes ∧
    (wholeReasons { clearWill with atMaking := .limited }).invalidity = .yes ∧
    (wholeReasons { clearWill with laterCapacity := .incapable }).invalidity = .no ∧
    (wholeReasons { clearWill with laterCapacity := .limited }).invalidity = .no := by
  decide

/-- 缺证保持待核；已否定一个必要条件则该候选行为不触发。 -/
theorem missing_evidence_examples :
    (wholeReasons { clearWill with atMaking := .unknown }).invalidity = .pending ∧
    (itemReasons { clearItem with ownership := .unknown }).invalidity = .pending ∧
    contraryWithdrawal { qualifyingAct with afterMaking := .pending } = .pending ∧
    contraryWithdrawal { qualifyingAct with byTestator := .no, afterMaking := .pending } = .no ∧
    contraryFrom .pending [] = .pending ∧
    contraryFrom .pending [qualifyingAct] = .yes := by
  decide

/-- 非本人、非事后、非民事法律行为、不相反分别排除本款。 -/
theorem contrary_negative_examples :
    contraryWithdrawal { qualifyingAct with byTestator := .no } = .no ∧
    contraryWithdrawal { qualifyingAct with afterMaking := .no } = .no ∧
    contraryWithdrawal { qualifyingAct with civilLegalAct := .no } = .no ∧
    contraryWithdrawal { qualifyingAct with opposesItem := .no } = .no := by
  decide

/-- 三项财产：仅甲的内容被篡改，且存在相反行为。
乙与丙的局部结论不因甲的事实变化而改变。 -/
theorem three_items_isolated :
    let a : ItemFacts :=
      { clearItem with tampered := .yes, contraryActs := [qualifyingAct] }
    let b : ItemFacts :=
      { clearItem with contraryActs := [{ qualifyingAct with opposesItem := .no }] }
    let c : ItemFacts :=
      { clearItem with ownership := .unknown }
    assessMany clearWill [a, b, c] =
      [ ⟨⟨.no, .no, .no, .no, .no⟩, ⟨.no, .yes, .no, .no, .yes⟩⟩,
        ⟨⟨.no, .no, .no, .no, .no⟩, ⟨.no, .no, .no, .no, .no⟩⟩,
        ⟨⟨.no, .no, .no, .no, .no⟩, ⟨.pending, .no, .no, .no, .no⟩⟩ ] ∧
    (assess clearWill a).invalidity = .yes ∧
    (assess clearWill b).invalidity = .no ∧
    (assess clearWill c).invalidity = .pending ∧
    (assess clearWill a).item.withdrawal = .yes ∧
    (assess clearWill b).item.withdrawal = .no := by
  decide

/-- 伪造是整体事由，篡改仅是相关内容的局部事由。 -/
theorem forgery_tampering_scope :
    let forgedWill := { clearWill with forged := .yes }
    let altered := { clearItem with tampered := .yes }
    (assess forgedWill clearItem).invalidity = .yes ∧
    (assess forgedWill clearItem).item.invalidity = .no ∧
    (assess clearWill altered).invalidity = .yes ∧
    (assess clearWill altered).whole.invalidity = .no ∧
    (assess clearWill clearItem).invalidity = .no := by
  decide

/-- 压力算例：全部原因均输入肯定时，输出仍完整保留。
仅验证信息不丢失，不断言所有事实在个案中必然相容。 -/
theorem coexisting_reasons_preserved :
    let w : WillFacts :=
      ⟨.limited, .full, .yes, .yes, .yes, .yes⟩
    let i : ItemFacts :=
      ⟨.another, .yes, .yes, .yes, [qualifyingAct], .no⟩
    assess w i =
      ⟨⟨.yes, .yes, .yes, .yes, .yes⟩,
       ⟨.yes, .yes, .yes, .yes, .yes⟩⟩ ∧
    (assess w i).invalidity = .yes ∧
    (assess w i).item.withdrawal = .yes := by
  decide

/-- 已确定无效不掩盖其他待核事由。 -/
theorem established_and_pending_preserved :
    let w := { clearWill with forged := .yes, inducedByFraud := .pending }
    let i := { clearItem with ownership := .unknown, tampered := .yes }
    (assess w i).invalidity = .yes ∧
    (assess w i).whole.forgery = .yes ∧
    (assess w i).whole.fraud = .pending ∧
    (assess w i).item.foreignProperty = .pending ∧
    (assess w i).item.tampering = .yes := by
  decide

/-- 明确变更不被自动归类为撤回或无效。 -/
theorem change_is_not_automatic_withdrawal :
    let i := { clearItem with explicitChange := .yes }
    (assess clearWill i).item.explicitChange = .yes ∧
    (assess clearWill i).item.withdrawal = .no ∧
    (assess clearWill i).invalidity = .no := by
  decide

end CnLaw.Semantics.WillDisposition
