import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国水法（2016-07-02 修正）
生态环境部 https://www.mee.gov.cn/ywgz/fgbz/fl/201610/t20161008_365107.shtml

第53条第1款的建设义务与第71条的处罚条件分别核定。每次考察同一建设项目，
先查项目类型及各阶段的履行，再查擅自投入使用时的设施状态。金额单位为分。
不以投产推定擅自使用，不以尚未到期推定违反义务。
-/

namespace CnLaw.Semantics.Water.Facilities
open CnLaw CnLaw.Organization

@[legal_source] def art53p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_007", "2016-07-02", ⟨53, 0⟩, "1"⟩
  quotation := "新建、扩建、改建建设项目，应当制订节水措施方案，配套建设节水设施。节水设施应当与主体工程同时设计、同时施工、同时投产。"

/-- 仅区分本款明列的建设类型、已查明的其他类型及未核定类型。 -/
@[legal_model, legal_non_action] inductive Project where
  | newBuild | expansion | alteration | other | unknown
  deriving DecidableEq

attribute [legal_auxiliary "已查明不属于第53条第1款三类项目的范围外状态"] Project.other
attribute [legal_auxiliary "项目类型尚未核定的证据状态，原文未列作项目类别"] Project.unknown

@[legal_model] def listedProjects : LegalModel (List Project) :=
  ⟨{ source := art53p1
     methods := [.literal]
     conclusion := "本款以新建、扩建、改建限定负担节水设施建设义务的项目范围。"
     scopeNote := "仅列第53条第1款项目类型，不限定第71条的适用范围。"
     externalFacts := ["具体建设项目的类型另行核定。"] },
    [.newBuild, .expansion, .alteration]⟩

@[legal_model] def projectMapping : LegalModel.EnumerationMapping listedProjects where
  entries := [("新建", [.newBuild]), ("扩建", [.expansion]), ("改建", [.alteration])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 只对已核定的项目类型判断是否属于本款明列范围。 -/
@[legal_model] def covered : Project → FactStatus
  | .unknown => .undetermined
  | p => if p ∈ listedProjects.expected then .established else .negated

/-- 每项输入表示该项义务已违反。后三项分别相对于主体工程判断。 -/
@[legal_model] def breach (project : Project)
    (noPlan noFacilities designMismatch constructionMismatch productionMismatch : FactStatus) : FactStatus :=
  (covered project).and
    ((((noPlan.or noFacilities).or designMismatch).or constructionMismatch).or productionMismatch)

@[legal_model] def duties : LegalModel
    (Project → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art53p1
     methods := [.literal]
     conclusion := "三类项目均须制订方案并配建，设计、施工、投产三阶段均须同步，任一项违反即可判定未全面履行。"
     scopeNote := "仅核第1款，不判断第2款供水设施维护义务。"
     externalFacts := ["项目类别、各义务是否已届履行时点且未履行、各阶段不同步的认定。"]
     assumptions := ["尚不能判断是否违反时保留未定，不按迟延处理。"] }, breach⟩

theorem covered_iff (p : Project) :
    covered p = .established ↔ p = .newBuild ∨ p = .expansion ∨ p = .alteration := by
  cases p <;> decide

@[legal_auxiliary "三值逻辑析取成立的等价式，与具体法条及事实内容无关"]
private theorem eitherEstablished (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem breach_iff (p : Project) (a b d c t : FactStatus) :
    duties.expected p a b d c t = .established ↔
      (p = .newBuild ∨ p = .expansion ∨ p = .alteration) ∧
      (a = .established ∨ b = .established ∨ d = .established ∨
       c = .established ∨ t = .established) := by
  simp only [duties, breach, FactStatus.and_eq_established_iff, covered_iff,
    eitherEstablished, or_assoc]

/-- 未核定项目类型时，即便已知缺方案也不能确定适用本款。 -/
theorem scope_pending (b d c t : FactStatus) :
    duties.expected .unknown .established b d c t = .undetermined := by
  rfl

@[legal_source] def art71 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_007", "2016-07-02", ⟨71, 0⟩, "1"⟩
  quotation := "建设项目的节水设施没有建成或者没有达到国家规定的要求，擅自投入使用的，由县级以上人民政府有关部门或者流域管理机构依据职权，责令停止使用，限期改正，处五万元以上十万元以下的罚款。"

/-- 同一建设项目投入使用时的状态。建成与符合国家规定分别核定。 -/
@[legal_model] def trigger (built meetsStandard unauthorizedUse : FactStatus) : FactStatus :=
  (built.not.or meetsStandard.not).and unauthorizedUse

/-- 前两项为责令停止使用、限期改正；第三项核验拟处罚款是否符合本条。 -/
@[legal_model] structure Response where
  stopUse : FactStatus
  correctByDeadline : FactStatus
  fineAdmissible : FactStatus
  deriving DecidableEq

/-- 金额越界仅否定该提案，不影响两项命令。 -/
@[legal_model] def assess (built meetsStandard unauthorizedUse : FactStatus)
    (fen : Nat) : Response :=
  let applies := trigger built meetsStandard unauthorizedUse
  ⟨applies, applies, if 5000000 ≤ fen ∧ fen ≤ 10000000 then applies else .negated⟩

@[legal_model] def sanctions : LegalModel
    (FactStatus → FactStatus → FactStatus → Nat → Response) :=
  ⟨{ source := art71
     methods := [.literal, .systematic]
     supporting := [⟨art53p1, .relatedProvision, "同版建设义务用于区分履行瑕疵与本条处罚条件。"⟩]
     conclusion := "两种设施瑕疵择一，均须擅自投入使用。责令停止使用、限期改正并处罚款，含五万、十万元两端。"
     scopeNote := "限县级以上人民政府有关部门或者流域管理机构依职权适用本条，不将第53条项目分类追加为处罚前提。"
     assumptions := ["拟罚金额以非负整数分表示，未定表示证据不足。"]
     externalFacts := ["建设项目属性、建成、国家要求达标、擅自投入使用及具体机关职权另核。"] }, assess⟩

theorem trigger_iff (b s u : FactStatus) :
    trigger b s u = .established ↔
      (b = .negated ∨ s = .negated) ∧ u = .established := by
  cases b <;> cases s <;> cases u <;> decide

theorem orders_iff (b s u : FactStatus) (n : Nat) :
    ((sanctions.expected b s u n).stopUse = .established ∧
     (sanctions.expected b s u n).correctByDeadline = .established) ↔
      (b = .negated ∨ s = .negated) ∧ u = .established := by
  simp [sanctions, assess, trigger_iff]

theorem fine_iff (b s u : FactStatus) (n : Nat) :
    (sanctions.expected b s u n).fineAdmissible = .established ↔
      (b = .negated ∨ s = .negated) ∧ u = .established ∧
      5000000 ≤ n ∧ n ≤ 10000000 := by
  simp only [sanctions, assess]
  split <;> simp_all [trigger_iff]

/-- 事实未定与提案越界分开：只有区间内的提案还需等待事实核定。 -/
theorem fine_pending_iff (b s u : FactStatus) (n : Nat) :
    (sanctions.expected b s u n).fineAdmissible = .undetermined ↔
      (5000000 ≤ n ∧ n ≤ 10000000) ∧
      ((u = .undetermined ∧ ¬ (b = .established ∧ s = .established)) ∨
       (u = .established ∧ b ≠ .negated ∧ s ≠ .negated ∧
        (b = .undetermined ∨ s = .undetermined))) := by
  simp only [sanctions, assess]
  split
  · rename_i h
    simp only [h, true_and]
    cases b <;> cases s <;> cases u <;> decide
  · rename_i h
    simp [h]

/-- 即使未建成，也不能省去擅自投入使用这一共同要件。 -/
theorem no_use (b s : FactStatus) (n : Nat) :
    sanctions.expected b s .negated n = ⟨.negated, .negated, .negated⟩ := by
  simp only [sanctions, assess]
  split <;> cases b <;> cases s <;> decide

/- 合成对照：仅设计不同步，后来已建成且达标，不能单凭前者启动第71条。 -/
example (n : Nat) :
    duties.expected .expansion .negated .negated .established .negated .negated = .established ∧
    sanctions.expected .established .established .established n =
      ⟨.negated, .negated, .negated⟩ := by
  simp only [sanctions, assess]
  split <;> decide

-- 第71条罚款两端、相邻一分及零和一分的回归。
example :
    (sanctions.expected .negated .undetermined .established 0).fineAdmissible = .negated ∧
    (sanctions.expected .negated .undetermined .established 1).fineAdmissible = .negated ∧
    (sanctions.expected .negated .undetermined .established 4999999).fineAdmissible = .negated ∧
    (sanctions.expected .negated .undetermined .established 5000000).fineAdmissible = .established ∧
    (sanctions.expected .established .negated .established 10000000).fineAdmissible = .established ∧
    (sanctions.expected .established .negated .established 10000001).fineAdmissible = .negated := by
  decide

end CnLaw.Semantics.Water.Facilities
