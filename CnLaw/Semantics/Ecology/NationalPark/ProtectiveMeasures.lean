import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.FixedFine

/-!
# 《中华人民共和国国家公园法》· 必要措施与分区罚款
2025-09-12 通过，依第63条自2026-01-01施行。
国家林业和草原局 https://www.forestry.gov.cn/c/www/gklcfl/642172.jhtml

第30条分开检查手续、征求意见和保护义务，第58条检查改正、修复及罚款。
第16条提供分区前提，第60条定位处罚机关。一次检查同一园内一项活动。
-/
namespace CnLaw.Semantics.NationalPark.ProtectiveMeasures
open CnLaw CnLaw.Organization CnLaw.Semantics.FixedFine

@[legal_source] def procedureText : LawSource.SourceText where
  provision := ⟨.registered "cn_07_026", "2026-01-01", 30, "1"⟩
  quotation := "在国家公园区域内开展本法第二十七条、第二十八条规定的活动，依法需要办理相关手续的，有关单位和个人应当依法办理；涉及建设活动的，有关主管部门还应当征求国务院国家公园主管部门或者国家公园管理机构的意见。"

@[legal_source] def measuresText : LawSource.SourceText where
  provision := ⟨.registered "cn_07_026", "2026-01-01", 30, "2"⟩
  quotation := "在国家公园区域内开展本法第二十七条、第二十八条规定的活动，应当采取必要措施，避免或者减少对自然生态系统、生态廊道、重要栖息地以及自然和人文景观的不利影响。国家公园管理机构应当根据实际情况和需要，明确开展相关活动的边界、强度以及应当采取的保护性措施等。"

/-- 按当地分区核定活动是否属于第27、28条相应范围。依次返回单位或个人
办理手续、主管部门征求意见、活动方采取必要保护措施三项义务的触发状态。 -/
@[legal_model] def duties (covered paperwork construction : FactStatus) :
    FactStatus × FactStatus × FactStatus :=
  (covered.and paperwork, covered.and construction, covered)

@[legal_model] def dutiesBinding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := procedureText
     supporting := [⟨measuresText, .relatedProvision, "第二款第一句另定必要保护措施义务。"⟩]
     methods := [.literal, .systematic]
     conclusion := "法定手续和建设活动分别触发办理与征求意见。保护措施义务不以这两项的触发为前提。"
     scopeNote := "不核定活动准入、手续种类或征求意见的结果，不推定取得许可。"
     externalFacts := ["园内活动是否属于所在分区对应条文规定的活动、依法是否需要手续、是否涉及建设。"] },
   duties⟩

theorem procedure_iff (a p c : FactStatus) :
    ((duties a p c).1 = .established ↔ a = .established ∧ p = .established) ∧
    ((duties a p c).2.1 = .established ↔ a = .established ∧ c = .established) := by
  simp [duties, FactStatus.and_eq_established_iff]

theorem protection_without_procedure (p c : FactStatus) :
    duties .established p c = (p, c, .established) := by
  cases p <;> cases c <;> decide

example : duties .established .negated .negated = (.negated, .negated, .established) ∧
    duties .undetermined .negated .established = (.negated, .undetermined, .undetermined) := by
  decide

@[legal_source] def penaltyText : LawSource.SourceText where
  provision := ⟨.registered "cn_07_026", "2026-01-01", 58, "1"⟩
  quotation := "在国家公园区域内开展本法第二十七条、第二十八条规定的活动，未采取必要措施避免或者减少对自然生态系统、生态廊道、重要栖息地以及自然和人文景观的不利影响的，责令改正，可以处十万元以下的罚款；造成生态破坏的，责令限期修复或者采取其他补救措施，相关活动在核心保护区开展的，处十万元以上五十万元以下的罚款，在一般控制区开展的，处五万元以上二十万元以下的罚款。"

@[legal_source] def authorityText : LawSource.SourceText where
  provision := ⟨.registered "cn_07_026", "2026-01-01", 60, "1"⟩
  quotation := "本法第五十五条、第五十六条、第五十七条、第五十八条规定的违法行为，按照有关规定由国家公园管理机构处罚，并与国家公园所在地地方人民政府有关部门建立执法协作机制。"

/-- 第一分量是责令改正，第二分量是责令限期修复或者采取其他补救措施。
caused 要求因该违反义务行为造成生态破坏，仅见不利影响不自动等同于此。 -/
@[legal_model] def orders (covered measuresTaken caused : FactStatus) : FactStatus × FactStatus :=
  let breach := (duties covered .undetermined .undetermined).2.2.and measuresTaken.not
  (breach, breach.and caused)

@[legal_model] def ordersBinding :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := penaltyText
     supporting := [⟨measuresText, .relatedProvision, "第30条第二款第一句的防护义务。"⟩,
       ⟨authorityText, .relatedProvision, "第58条所列违法行为按有关规定由国家公园管理机构处罚。"⟩]
     methods := [.literal, .systematic]
     conclusion := "应采取而未采取必要措施触发责令改正。由此造成生态破坏时触发限期修复或其他补救。"
     scopeNote := "仅核对第58条，不将未办手续直接当作未采取必要措施，也不从发生破坏倒推未采取措施。"
     assumptions := ["按后句承接前句违法行为核验。两项指令分别列示，不判定如何合并执行。"]
     externalFacts := ["活动范围、必要措施及履行情况、生态破坏及因果关系。"] }, orders⟩

theorem orders_iff (a m d : FactStatus) :
    ((orders a m d).1 = .established ↔ a = .established ∧ m = .negated) ∧
    ((orders a m d).2 = .established ↔
      a = .established ∧ m = .negated ∧ d = .established) := by
  cases a <;> cases m <;> cases d <;> decide

theorem correction_pending_iff (a m d : FactStatus) :
    (orders a m d).1 = .undetermined ↔
      (a = .undetermined ∧ m ≠ .established) ∨ (a = .established ∧ m = .undetermined) := by
  cases a <;> cases m <;> cases d <;> decide

theorem damage_alone_insufficient (a d : FactStatus) :
    orders a .established d = (.negated, .negated) := by
  cases a <;> cases d <;> decide

example : orders .established .negated .undetermined = (.established, .undetermined) ∧
    orders .established .undetermined .established = (.undetermined, .undetermined) := by decide

/-- 第一分句单独核价。仅在已核实未采取必要措施且未造成生态破坏的场景查询。
零表示选择不罚，不是一项零元罚款。金额以分计。 -/
@[legal_model] def ordinaryProposal (fen : Nat) : Bool :=
  accepts (.band true 0 100000) fen

@[legal_model] def ordinaryBinding : LegalModel (Nat → Bool) :=
  ⟨{ source := penaltyText, methods := [.literal]
     conclusion := "一般情形可不罚，选择罚款时正额不超过十万元。"
     scopeNote := "先确认该款适用且未造成生态破坏。按分检验建议数额，不计算个案裁量。"
     assumptions := ["零作不罚的编码。以下含本数。"]
     externalFacts := ["违法事实、生态破坏与因果关系、拟处罚金额。"] }, ordinaryProposal⟩

theorem optional_iff (n : Nat) :
    ordinaryProposal n = true ↔ n = 0 ∨ (0 < n ∧ n ≤ 10000000) := by
  rw [ordinaryProposal, accepts_band]
  simp
  omega

@[legal_source] def zoneText : LawSource.SourceText where
  provision := ⟨.registered "cn_07_026", "2026-01-01", 16, "1"⟩
  quotation := "根据自然生态系统特性、功能定位和管理目标，国家公园划分为核心保护区和一般控制区。国家公园区域内自然生态系统保存完整、代表性强，核心资源集中分布，或者生态脆弱需要休养生息的区域划为核心保护区，核心保护区以外的区域划为一般控制区。"

/-- 已确认第58条的生态破坏情形，单独核验罚款金额。core 为肯定表示核心保护区，
否定表示已确认一般控制区。分区待核时只报告两种分区一致的判断。 -/
@[legal_model] def damageProposal (core : FactStatus) (fen : Nat) : FactStatus :=
  let protectedBand := accepts (.band false 100000 500000) fen
  let generalBand := accepts (.band false 50000 200000) fen
  match core with
  | .established => .ofBool protectedBand
  | .negated => .ofBool generalBand
  | .undetermined =>
    if protectedBand = generalBand then .ofBool protectedBand else .undetermined

@[legal_model] def damageBinding : LegalModel (FactStatus → Nat → FactStatus) :=
  ⟨{ source := penaltyText, methods := [.literal, .systematic]
     supporting := [⟨zoneText, .relatedProvision, "同一园内位置分属核心保护区或一般控制区。"⟩]
     conclusion := "造成生态破坏时，核心保护区十万至五十万元，一般控制区五万至二十万元。"
     scopeNote := "已确认适用第二分句，按分判断金额是否在档内。位置不明时核对两档，不据此选区或决定处罚。"
     assumptions := ["同一活动限一处分区。以上、以下均含本数。两档结论不同时保留待定。"]
     externalFacts := ["违法事实及其造成的生态破坏、活动所在分区、拟处罚金额。"] }, damageProposal⟩

theorem core_iff (n : Nat) : damageProposal .established n = .established ↔
    10000000 ≤ n ∧ n ≤ 50000000 := by
  change FactStatus.ofBool (accepts (.band false 100000 500000) n) = .established ↔ _
  have status (b : Bool) : FactStatus.ofBool b = .established ↔ b = true := by cases b <;> decide
  rw [status, accepts_band]
  simp

theorem general_iff (n : Nat) : damageProposal .negated n = .established ↔
    5000000 ≤ n ∧ n ≤ 20000000 := by
  change FactStatus.ofBool (accepts (.band false 50000 200000) n) = .established ↔ _
  have status (b : Bool) : FactStatus.ofBool b = .established ↔ b = true := by cases b <;> decide
  rw [status, accepts_band]
  simp

theorem uncertainty_spec (n : Nat) :
    (damageProposal .undetermined n = .established ↔ 10000000 ≤ n ∧ n ≤ 20000000) ∧
    (damageProposal .undetermined n = .negated ↔ n < 5000000 ∨ 50000000 < n) ∧
    (damageProposal .undetermined n = .undetermined ↔
      (5000000 ≤ n ∧ n < 10000000) ∨ (20000000 < n ∧ n ≤ 50000000)) := by
  have hc := core_iff n
  have hg := general_iff n
  unfold damageProposal at *
  cases h : accepts (.band false 100000 500000) n <;>
    cases k : accepts (.band false 50000 200000) n <;>
    simp [h, k, FactStatus.ofBool] at * <;> omega

/-- 同时核实第58条后句的事实门槛和两区均可支持的金额。落入交集不能补足因果证据。 -/
theorem damage_with_zone_pending (a m d : FactStatus) (n : Nat) :
    ((orders a m d).2.and (damageProposal .undetermined n)) = .established ↔
      a = .established ∧ m = .negated ∧ d = .established ∧
      10000000 ≤ n ∧ n ≤ 20000000 := by
  rw [FactStatus.and_eq_established_iff, (orders_iff a m d).2, (uncertainty_spec n).1]
  simp only [and_assoc]

theorem no_omission_after_damage (c : FactStatus) : damageProposal c 0 = .negated := by
  cases c <;> decide

theorem shared_boundary (n : Nat) :
    ordinaryProposal n = true ∧ damageProposal .established n = .established ↔
      n = 10000000 := by
  rw [optional_iff, core_iff]
  omega

example : ordinaryProposal 0 = true ∧ ordinaryProposal 10000001 = false ∧
    damageProposal .undetermined 4999999 = .negated ∧
    damageProposal .undetermined 5000000 = .undetermined ∧
    damageProposal .undetermined 9999999 = .undetermined ∧
    damageProposal .undetermined 10000000 = .established ∧
    damageProposal .undetermined 20000000 = .established ∧
    damageProposal .undetermined 20000001 = .undetermined ∧
    damageProposal .undetermined 50000000 = .undetermined ∧
    damageProposal .undetermined 50000001 = .negated := by decide

end CnLaw.Semantics.NationalPark.ProtectiveMeasures
