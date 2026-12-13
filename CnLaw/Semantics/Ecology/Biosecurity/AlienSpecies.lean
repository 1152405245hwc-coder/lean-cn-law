import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 中华人民共和国生物安全法 · 外来物种禁令与行政责任
2020-10-17 通过，2021-04-15 施行，2024-04-26 修正并于公布当日施行。
https://www.mee.gov.cn/ywgz/fgbz/fl/202612/t20261209_1189054.shtml
https://www.forestry.gov.cn/c/www/xxyd/559916.jhtml

第60条第3款按主体、行为及其批准范围判断禁令，第81条逐款核对附随措施和罚款（分）。
一次输入只对应一个行为。事实未明保留待核，不裁判管辖、一般减免或数行为的处罚合并。
-/

namespace CnLaw.Semantics.Biosecurity
open CnLaw CnLaw.Organization

@[legal_source] def art60p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_018", "2024-04-26", ⟨60, 0⟩, "3"⟩
  quotation := "任何单位和个人未经批准，不得擅自引进、释放或者丢弃外来物种。"

/-- 禁令同时约束单位和自然人。 -/
@[legal_model, legal_non_action] inductive Actor where
  | organization | individual
  deriving DecidableEq

@[legal_model] def actors : LegalModel (List Actor) :=
  ⟨{ source := art60p3
     methods := [.literal]
     conclusion := "任何分别修饰单位和个人，二者均受约束。"
     scopeNote := "只区分本款主体，不按营利目的细分。" }, [.organization, .individual]⟩

@[legal_model] def actorTerms : LegalModel.EnumerationMapping actors :=
  { entries := [("单位", [.organization]), ("个人", [.individual])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 引进、释放、丢弃分别核定，前一行为的批准不自动传递。 -/
@[legal_model, legal_action] inductive Act where
  | introduce | release | discard
  deriving DecidableEq

@[legal_model] def acts : LegalModel (List Act) :=
  ⟨{ source := art60p3
     methods := [.literal]
     conclusion := "或者连接三个独立行为，单项即可进入审查。"
     scopeNote := "仅指本款所涉外来物种的行为。" }, [.introduce, .release, .discard]⟩

@[legal_model] def actTerms : LegalModel.EnumerationMapping acts :=
  { entries := [("引进", [.introduce]), ("释放", [.release]), ("丢弃", [.discard])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 共享词汇只表达实施行为这一上位概念。具体动作在 Act 中保留。 -/
@[legal_model] def concepts : LegalModel (Act → List Shared.ActionVocabulary.Action) :=
  ⟨{ source := art60p3
     methods := [.literal]
     conclusion := "三项均指主体实施的行为，不指机关批准行为。"
     scopeNote := "共享 conduct 不决定处罚分流，也不表示三项同义。" }, fun _ => [.conduct]⟩

/-- alien 为外来物种属性，done 为该行为发生，approved 为批准覆盖本次行为。
将擅自理解为未获相应批准而自行实施，不另推定明知或危害结果。 -/
@[legal_model] def violation (who : Actor) (act : Act) (alien done approved : FactStatus) :
    FactStatus :=
  if who ∈ actors.expected ∧ act ∈ acts.expected then
    (alien.and done).and approved.not
  else .negated

@[legal_model] def ban : LegalModel (Actor → Act → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art60p3
     methods := [.literal]
     conclusion := "未经批准限定三项行为，客体是外来物种，不附加入侵物种名录条件。"
     scopeNote := "本款禁令，不据此反推批准制度或其他行为的合法性。"
     assumptions := ["擅自按未经相应批准自行实施理解。"]
     externalFacts := ["主体、物种属性、具体行为及批准的效力和范围逐项核定。"] }, violation⟩

/-- 对两类主体、三项行为都必须同时满足三项事实。 -/
theorem ban_iff (w : Actor) (a : Act) (x d p : FactStatus) :
    ban.expected w a x d p = .established ↔
      x = .established ∧ d = .established ∧ p = .negated := by
  have h : w ∈ actors.expected ∧ a ∈ acts.expected := by cases w <;> cases a <;> decide
  change violation w a x d p = _ ↔ _
  rw [violation, ite_eq_left h]
  cases x <;> cases d <;> cases p <;> decide

/-- 任一要件被排除即否定本款路径，未知批准不能充当未获批准。 -/
theorem excluded_iff (w : Actor) (a : Act) (x d p : FactStatus) :
    ban.expected w a x d p = .negated ↔
      x = .negated ∨ d = .negated ∨ p = .established := by
  have h : w ∈ actors.expected ∧ a ∈ acts.expected := by cases w <;> cases a <;> decide
  change violation w a x d p = _ ↔ _
  rw [violation, ite_eq_left h]
  cases x <;> cases d <;> cases p <;> decide

@[legal_source] def art81p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_018", "2024-04-26", ⟨81, 0⟩, "1"⟩
  quotation := "违反本法规定，未经批准，擅自引进外来物种的，由县级以上人民政府有关部门根据职责分工，没收引进的外来物种，并处五万元以上二十五万元以下的罚款。"

@[legal_source] def art81p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_018", "2024-04-26", ⟨81, 0⟩, "2"⟩
  quotation := "违反本法规定，未经批准，擅自释放或者丢弃外来物种的，由县级以上人民政府有关部门根据职责分工，责令限期捕回、找回释放或者丢弃的外来物种，处一万元以上五万元以下的罚款。"

/-- 对拟处罚金额的核对与两项措施分别输出。recovery 指责令限期捕回、找回，
不判定已经找回。金额不合档不消灭相关措施。 -/
@[legal_model] structure Check where
  confiscation : FactStatus
  recovery : FactStatus
  fineFits : FactStatus
  deriving DecidableEq

@[legal_model] def check (who : Actor) (act : Act) (alien done approved : FactStatus)
    (fen : Nat) : Check :=
  let v := ban.expected who act alien done approved
  match act with
  | .introduce =>
    ⟨v, .negated, if 5000000 ≤ fen ∧ fen ≤ 25000000 then v else .negated⟩
  | .release | .discard =>
    ⟨.negated, v, if 1000000 ≤ fen ∧ fen ≤ 5000000 then v else .negated⟩

@[legal_model] def sanction :
    LegalModel (Actor → Act → FactStatus → FactStatus → FactStatus → Nat → Check) :=
  ⟨{ source := art81p1
     supporting := [⟨art81p2, .relatedProvision, "释放、丢弃共用第二款的措施和金额。"⟩,
                    ⟨art60p3, .relatedProvision, "三行为对应同版禁令。"⟩]
     methods := [.literal, .systematic]
     conclusion := "引进没收，释放或丢弃责令限期捕回、找回。两款均须罚款，以上以下含本数。"
     scopeNote := "只核对本条通常法定幅度及措施，不认定具体执法机关和个案减免。"
     externalFacts := ["同一行为的第60条事实，拟罚金额以分计。"] }, check⟩

/-- 第1款的没收不取决于拟罚金额是否合档。 -/
theorem introduction (w : Actor) (x d p : FactStatus) (n : Nat) :
    let r := sanction.expected w .introduce x d p n
    r.confiscation = ban.expected w .introduce x d p ∧ r.recovery = .negated ∧
    (r.fineFits = .established ↔
      x = .established ∧ d = .established ∧ p = .negated ∧ 5000000 ≤ n ∧ n ≤ 25000000) := by
  simp [sanction, check] <;> split <;> simp_all [ban_iff]

/-- 两款分别列举的行为即使同额也不会触发相同的处置措施。 -/
theorem recovery_cases (w : Actor) (a : Act) (x d p : FactStatus) (n : Nat)
    (ha : a = .release ∨ a = .discard) :
    let r := sanction.expected w a x d p n
    r.confiscation = .negated ∧ r.recovery = ban.expected w a x d p ∧
    (r.fineFits = .established ↔
      x = .established ∧ d = .established ∧ p = .negated ∧ 1000000 ≤ n ∧ n ≤ 5000000) := by
  rcases ha with rfl | rfl <;>
    simp [sanction, check] <;> split <;> simp_all [ban_iff]

/-- 三项分别违法时，三者能共同接受的罚款恰为五万元。 -/
theorem shared_fine_iff (w : Actor) (n : Nat) :
    let fits := fun a => (sanction.expected w a .established .established .negated n).fineFits
    (fits .introduce = .established ∧ fits .release = .established ∧
     fits .discard = .established) ↔ n = 5000000 := by
  dsimp only
  rw [(introduction w _ _ _ n).2.2, (recovery_cases w .release _ _ _ n (.inl rfl)).2.2,
    (recovery_cases w .discard _ _ _ n (.inr rfl)).2.2]
  simp only [true_and]
  omega

/-- 批准待核时，合档金额仍待核，越界金额可以直接排除。 -/
theorem approval_pending (w : Actor) (a : Act) (n : Nat) :
    (sanction.expected w a .established .established .undetermined n).fineFits =
      if (if a = .introduce then 5000000 ≤ n ∧ n ≤ 25000000
          else 1000000 ≤ n ∧ n ≤ 5000000) then FactStatus.undetermined else .negated := by
  cases w <;> cases a <;>
    simp [sanction, check, ban, violation, actors, acts, FactStatus.and, FactStatus.not]

example :
    let test := fun a n => sanction.expected .individual a .established .established .negated n
    test .introduce 5000000 = ⟨.established, .negated, .established⟩ ∧
    test .release 5000000 = ⟨.negated, .established, .established⟩ ∧
    (test .introduce 4999999).fineFits = .negated ∧
    (test .discard 5000001).fineFits = .negated ∧
    (test .introduce 25000000).fineFits = .established ∧
    (test .introduce 25000001).fineFits = .negated ∧
    (test .release 1000000).fineFits = .established ∧
    (test .release 999999).fineFits = .negated ∧
    (test .discard 0).fineFits = .negated := by decide

example :
    let test := fun p => sanction.expected .organization .discard .established .established p 1000000
    test .established = ⟨.negated, .negated, .negated⟩ ∧
    test .undetermined = ⟨.negated, .undetermined, .undetermined⟩ := by decide

end CnLaw.Semantics.Biosecurity
