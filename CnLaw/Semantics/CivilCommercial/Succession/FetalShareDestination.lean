import Init

/-!
# 胎儿继承份额的保留、扣回与归属
民法典第16、1155条，继承编解释（一）第31条（2021-01-01施行）。
输入限于分割时依法应为胎儿保留的份额（或其未保留部分），
继承资格、应保留份额及事件时序由外部核定。本模块不计算份额。
-/
namespace CnLaw.Semantics.FetalShareDestination

/-- 分割时的历史事实，不随后来的出生结果而改变。 -/
inductive ReservationEvidence where
  | reserved | omitted | pending | conflict
  deriving DecidableEq, Repr

inductive ReservationAssessment where
  | reservedAsRequired | recoverFromInheritedEstate | pending | conflict
  deriving DecidableEq, Repr

/-- 第1155条第一句、解释（一）第31条第1款。
漏留时应从继承人所继承的遗产中扣回；不表示已经扣回。 -/
def reservationAssessment : ReservationEvidence → ReservationAssessment
  | .reserved => .reservedAsRequired
  | .omitted => .recoverFromInheritedEstate
  | .pending => .pending
  | .conflict => .conflict

/-- 分割时尚为胎儿；后续核验时点的出生及存亡证据。
已确认活产而后续存亡待核/冲突，与活产本身待核/冲突分别表示。 -/
inductive BirthEvidence where
  | unborn | liveAlive | liveThenDead | stillborn
  | liveStatusPending | liveStatusConflict | pending | conflict
  deriving DecidableEq, Repr

/-- 仅表示第16条在遗产继承中的拟制及其溯及效果，
不表示死亡后仍有民事权利能力。 -/
inductive CapacityEffect where
  | deemedForInheritance | liveBirthEstablished | absentFromStart
  | pending | conflict
  deriving DecidableEq, Repr

def capacityEffect : BirthEvidence → CapacityEffect
  | .unborn => .deemedForInheritance
  | .liveAlive | .liveThenDead | .liveStatusPending | .liveStatusConflict =>
      .liveBirthEstablished
  | .stillborn => .absentFromStart
  | .pending => .pending
  | .conflict => .conflict

inductive Destination where
  | holdForFetus | child | childHeirs | originalDecedentStatutoryHeirs
  | pending | conflict
  deriving DecidableEq, Repr

/-- 第16、1155条及解释（一）第31条第2款。
输出规范归属路径，并非实际交付结果；出生前继续保障该份额。
死体路径按原被继承人的法定继承办理，不经该胎儿的继承。 -/
def destination : BirthEvidence → Destination
  | .unborn => .holdForFetus
  | .liveAlive => .child
  | .liveThenDead => .childHeirs
  | .stillborn => .originalDecedentStatutoryHeirs
  | .liveStatusPending | .pending => .pending
  | .liveStatusConflict | .conflict => .conflict

structure ShareFacts where
  reservation : ReservationEvidence
  birth : BirthEvidence
  deriving DecidableEq, Repr

structure ShareAssessment where
  reservation : ReservationAssessment
  capacity : CapacityEffect
  destination : Destination
  deriving DecidableEq, Repr

def evaluate (f : ShareFacts) : ShareAssessment :=
  ⟨reservationAssessment f.reservation, capacityEffect f.birth, destination f.birth⟩

-- 分割时事实及扣回边界。
theorem reserved_iff (r : ReservationEvidence) :
    reservationAssessment r = .reservedAsRequired ↔ r = .reserved := by
  cases r <;> decide

theorem recovery_iff (r : ReservationEvidence) :
    reservationAssessment r = .recoverFromInheritedEstate ↔ r = .omitted := by
  cases r <;> decide

theorem reservation_evidence_iff (r : ReservationEvidence) :
    (reservationAssessment r = .pending ↔ r = .pending) ∧
    (reservationAssessment r = .conflict ↔ r = .conflict) := by
  cases r <;> decide

-- 第16条：拟制、活产不溯及否定、死体自始不存在。
theorem deemed_iff (b : BirthEvidence) :
    capacityEffect b = .deemedForInheritance ↔ b = .unborn := by
  cases b <;> decide

theorem live_birth_capacity_iff (b : BirthEvidence) :
    capacityEffect b = .liveBirthEstablished ↔
      b = .liveAlive ∨ b = .liveThenDead ∨
      b = .liveStatusPending ∨ b = .liveStatusConflict := by
  cases b <;> decide

theorem absent_from_start_iff (b : BirthEvidence) :
    capacityEffect b = .absentFromStart ↔ b = .stillborn := by
  cases b <;> decide

theorem capacity_evidence_iff (b : BirthEvidence) :
    (capacityEffect b = .pending ↔ b = .pending) ∧
    (capacityEffect b = .conflict ↔ b = .conflict) := by
  cases b <;> decide

-- 份额的后续归属及未决证据。
theorem hold_iff (b : BirthEvidence) :
    destination b = .holdForFetus ↔ b = .unborn := by
  cases b <;> decide

theorem child_iff (b : BirthEvidence) :
    destination b = .child ↔ b = .liveAlive := by
  cases b <;> decide

theorem child_heirs_iff (b : BirthEvidence) :
    destination b = .childHeirs ↔ b = .liveThenDead := by
  cases b <;> decide

theorem original_heirs_iff (b : BirthEvidence) :
    destination b = .originalDecedentStatutoryHeirs ↔ b = .stillborn := by
  cases b <;> decide

theorem destination_evidence_iff (b : BirthEvidence) :
    (destination b = .pending ↔ b = .pending ∨ b = .liveStatusPending) ∧
    (destination b = .conflict ↔ b = .conflict ∨ b = .liveStatusConflict) := by
  cases b <;> decide

theorem stillbirth_capacity_destination_iff (b : BirthEvidence) :
    destination b = .originalDecedentStatutoryHeirs ↔
      capacityEffect b = .absentFromStart := by
  cases b <;> decide

-- 两条规则分别读取分割时与后续事实，互不替代。
theorem reservation_independent (r : ReservationEvidence) (a b : BirthEvidence) :
    (evaluate ⟨r, a⟩).reservation = (evaluate ⟨r, b⟩).reservation := rfl

theorem destination_independent (r s : ReservationEvidence) (b : BirthEvidence) :
    (evaluate ⟨r, b⟩).destination = (evaluate ⟨s, b⟩).destination ∧
    (evaluate ⟨r, b⟩).capacity = (evaluate ⟨s, b⟩).capacity := ⟨rfl, rfl⟩

/-- 同一原被继承人案件内，以外部核定的独立胎儿编号索引。
不存在的编号返回 none，而非猜测出生结果。 -/
abbrev CaseFacts := Nat → Option ShareFacts

def evaluateFetus (fs : CaseFacts) (id : Nat) : Option ShareAssessment :=
  (fs id).map evaluate

/-- 仅替换指定编号的事实；也可用于补入此前缺失的记录。 -/
def updateFetus (fs : CaseFacts) (id : Nat) (f : ShareFacts) : CaseFacts :=
  fun query => if query = id then some f else fs query

theorem missing_fetus (fs : CaseFacts) (id : Nat) (h : fs id = none) :
    evaluateFetus fs id = none := by
  simp [evaluateFetus, h]

theorem updated_fetus (fs : CaseFacts) (id : Nat) (f : ShareFacts) :
    evaluateFetus (updateFetus fs id f) id = some (evaluate f) := by
  simp [evaluateFetus, updateFetus]

theorem other_fetus_unchanged (fs : CaseFacts) (id other : Nat)
    (f : ShareFacts) (h : other ≠ id) :
    evaluateFetus (updateFetus fs id f) other = evaluateFetus fs other := by
  simp [evaluateFetus, updateFetus, h]

-- 非空见证：漏留不预断归属，死体不消除历史漏留事实。
theorem omission_boundaries :
    evaluate ⟨.omitted, .unborn⟩ =
      ⟨.recoverFromInheritedEstate, .deemedForInheritance, .holdForFetus⟩ ∧
    evaluate ⟨.omitted, .liveAlive⟩ =
      ⟨.recoverFromInheritedEstate, .liveBirthEstablished, .child⟩ ∧
    evaluate ⟨.omitted, .liveThenDead⟩ =
      ⟨.recoverFromInheritedEstate, .liveBirthEstablished, .childHeirs⟩ ∧
    evaluate ⟨.omitted, .stillborn⟩ =
      ⟨.recoverFromInheritedEstate, .absentFromStart, .originalDecedentStatutoryHeirs⟩ := by
  decide

theorem evidence_boundaries :
    evaluate ⟨.omitted, .conflict⟩ =
      ⟨.recoverFromInheritedEstate, .conflict, .conflict⟩ ∧
    evaluate ⟨.pending, .stillborn⟩ =
      ⟨.pending, .absentFromStart, .originalDecedentStatutoryHeirs⟩ ∧
    evaluate ⟨.conflict, .liveStatusPending⟩ =
      ⟨.conflict, .liveBirthEstablished, .pending⟩ ∧
    evaluate ⟨.reserved, .liveStatusConflict⟩ =
      ⟨.reservedAsRequired, .liveBirthEstablished, .conflict⟩ := by
  decide

theorem mixed_twins :
    let fs : CaseFacts := fun id =>
      if id = 1 then some ⟨.reserved, .liveThenDead⟩
      else if id = 2 then some ⟨.omitted, .stillborn⟩ else none
    evaluateFetus fs 1 = some ⟨.reservedAsRequired, .liveBirthEstablished, .childHeirs⟩ ∧
    evaluateFetus fs 2 = some
      ⟨.recoverFromInheritedEstate, .absentFromStart, .originalDecedentStatutoryHeirs⟩ ∧
    evaluateFetus (updateFetus fs 1 ⟨.reserved, .liveAlive⟩) 2 = evaluateFetus fs 2 ∧
    evaluateFetus fs 3 = none := by
  decide

end CnLaw.Semantics.FetalShareDestination
