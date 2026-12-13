import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 中华人民共和国反有组织犯罪法（2021-12-24 通过，2022-05-01 施行）
国家市场监督管理总局 https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_585ed2375e814e0e89d604acc1e25918.html

第27条第二款的采取条件与立即解除 → 第71条的协助范围、责令改正和并罚。
单次措施按已核定的整秒数比较，不对零碎时间取整。罚款按分逐人核对。
事实未核定保留未定。只检验本条要件，不判断其他法源下的权限或个案最终处罚。
-/

namespace CnLaw.Semantics.AntiOrganizedCrime
open CnLaw Organization

@[legal_source] def art27p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_08_003", "2021-12-24", ⟨27, 0⟩, "2"⟩
  quotation := "公安机关核查黑社会性质组织犯罪线索，发现涉案财产有灭失、转移的紧急风险的，经设区的市级以上公安机关负责人批准，可以对有关涉案财产采取紧急止付或者临时冻结、临时扣押的紧急措施，期限不得超过四十八小时。期限届满或者适用紧急措施的情形消失的，应当立即解除紧急措施。"

/-- 按原文顺序分别为紧急止付、临时冻结、临时扣押。 -/
@[legal_model, legal_action] inductive Measure where
  | stopPayment | freeze | seize
  deriving DecidableEq

@[legal_model] def emergency : LegalModel (List Measure) :=
  ⟨{ source := art27p2
     methods := [.literal]
     conclusion := "三种措施逐一核对，不由一种推得可同时采取其余措施。"
     scopeNote := "仅第二款紧急措施，不含第一款信息查询。" },
   [.stopPayment, .freeze, .seize]⟩

@[legal_model] def emergencyMapping : LegalModel.EnumerationMapping emergency :=
  { entries := [("紧急止付", [.stopPayment]), ("临时冻结", [.freeze]), ("临时扣押", [.seize])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 涉案财产灭失、转移两类风险，均须紧急。 -/
@[legal_model, legal_non_action] inductive Risk where
  | loss | transfer
  deriving DecidableEq

@[legal_model] def risks : LegalModel (List Risk) :=
  ⟨{ source := art27p2
     methods := [.literal]
     conclusion := "分别核定两类风险，不要求同时发生。"
     scopeNote := "仅限公安机关核查中发现的紧急风险。" },
   [.loss, .transfer]⟩

@[legal_model] def risksMapping : LegalModel.EnumerationMapping risks :=
  { entries := [("灭失", [.loss]), ("转移", [.transfer])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 对同一笔有关涉案财产，核定公安机关核查的线索、发现的两类紧急风险及批准。 -/
@[legal_model] structure Grounds where
  mafiaInquiry : FactStatus
  urgent : Risk → FactStatus
  cityOrHigherChiefApproval : FactStatus

/-- 拟定期限的上限与采取条件。零秒仅通过上限比较，不产生可持续的时间。 -/
@[legal_model] def mayTake (g : Grounds) (term : Nat) : FactStatus :=
  if term > 48 * 3600 then .negated
  else g.mafiaInquiry.and (((g.urgent .loss).or (g.urgent .transfer)).and g.cityOrHigherChiefApproval)

@[legal_model] def permission : LegalModel (Grounds → Nat → FactStatus) :=
  ⟨{ source := art27p2
     methods := [.literal]
     conclusion := "灭失或转移任一紧急风险即满足风险要件，仍须达到设区的市级以上批准层级。不得超过含等值。"
     scopeNote := "逐项适用于本款三种措施。仅县级批准不够，成立仅表示可以采取。"
     externalFacts := ["公安机关核查黑社会性质组织犯罪线索、有关涉案财产的风险及批准人身份与批准事实。"] },
   mayTake⟩

/-- 对任意拟定期限，不能用一般有组织犯罪线索或单独的批准替代其余条件。 -/
theorem permission_iff (g : Grounds) (t : Nat) :
    mayTake g t = .established ↔ t ≤ 172800 ∧ g.mafiaInquiry = .established ∧
      (g.urgent .loss = .established ∨ g.urgent .transfer = .established) ∧
      g.cityOrHigherChiefApproval = .established := by
  have risk : (g.urgent .loss).or (g.urgent .transfer) = .established ↔
      g.urgent .loss = .established ∨ g.urgent .transfer = .established := by
    cases g.urgent .loss <;> cases g.urgent .transfer <;> decide
  unfold mayTake
  split
  · rename_i h
    simp [show ¬ t ≤ 172800 by omega]
  · rename_i h
    simp [show t ≤ 172800 by omega, FactStatus.and_eq_established_iff, risk]

/-- 对已采取的措施，按实际期限、已过时间（均从措施开始起算）和情形消失事实判断。 -/
@[legal_model] def releaseDue (term elapsed : Nat) (gone : FactStatus) : FactStatus :=
  if elapsed ≥ min term (48 * 3600) then .established else gone

@[legal_model] def release : LegalModel (Nat → Nat → FactStatus → FactStatus) :=
  ⟨{ source := art27p2
     methods := [.literal]
     conclusion := "短期限先届满即须解除，超长记载也不能推迟法定上限。情形消失独立触发，不等待届满。"
     scopeNote := "仅判断本款立即解除义务，不据未触发反推原措施合法。"
     externalFacts := ["实际期限、已过秒数及适用情形是否消失。"] },
   releaseDue⟩

/-- 包括短期、零期限、超限记载和提前消失。 -/
theorem release_iff (t e : Nat) (gone : FactStatus) :
    releaseDue t e gone = .established ↔ e ≥ t ∨ e ≥ 172800 ∨ gone = .established := by
  unfold releaseDue
  split
  · simp; omega
  · rename_i h
    simp [show ¬ e ≥ t by omega, show ¬ e ≥ 172800 by omega]

/-- 情形未定不妨碍届满时确定解除义务。 -/
theorem pending_iff (t e : Nat) :
    releaseDue t e .undetermined = .undetermined ↔ e < t ∧ e < 172800 := by
  unfold releaseDue
  split <;> simp <;> omega

example :
    let g : Grounds := ⟨.established, (fun | .loss => .undetermined | .transfer => .established), .established⟩
    mayTake g 172800 = .established ∧ mayTake g 172801 = .negated ∧
    mayTake {g with cityOrHigherChiefApproval := .negated} 172799 = .negated ∧
    releaseDue 172800 172799 .negated = .negated ∧
    releaseDue 172800 172800 .undetermined = .established ∧
    releaseDue 172800 1 .established = .established ∧
    releaseDue 60 60 .negated = .established := by decide

@[legal_source] def art71 : LawSource.SourceText where
  provision := ⟨.registered "cn_08_003", "2021-12-24", ⟨71, 0⟩, "1"⟩
  quotation := "金融机构等相关单位未依照本法第二十七条规定协助公安机关采取紧急止付、临时冻结措施的，由公安机关责令改正；拒不改正的，由公安机关处五万元以上二十万元以下罚款，并对直接负责的主管人员和其他直接责任人员处五万元以下罚款；情节严重的，公安机关可以建议有关主管部门对直接负责的主管人员和其他直接责任人员依法给予处分。"

@[legal_model] def assistance : LegalModel (List Measure) :=
  ⟨{ source := art71
     methods := [.literal, .systematic]
     conclusion := "转引限定为止付和冻结，未将临时扣押列入。"
     scopeNote := "限本条责令改正与罚款，不排除其他协助依据。"
     supporting := [⟨art27p2, .relatedProvision, "被转引的紧急措施范围。"⟩] },
   [.stopPayment, .freeze]⟩

@[legal_model] def assistanceMapping : LegalModel.EnumerationMapping assistance :=
  { entries := [("紧急止付", [.stopPayment]), ("临时冻结", [.freeze])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def concepts : LegalModel (Measure → List Shared.ActionVocabulary.Action) :=
  ⟨{ source := art27p2
     methods := [.literal]
     conclusion := "三项均属采取措施，具体种类由本地动作保留。"
     scopeNote := "共享概念不扩大协助范围。"
     supporting := [⟨art71, .relatedProvision, "两种被协助采取的措施。"⟩] },
   fun _ => [.takeMeasure]⟩

/-- 仅扣押在两张明列清单之差中。 -/
theorem scope_difference (m : Measure) :
    (m ∈ emergency.expected ∧ m ∉ assistance.expected) ↔ m = .seize := by
  cases m <;> decide

/-- 逐次请求核对。相关单位包括金融机构等，未协助和拒不改正分开核定。 -/
@[legal_model] structure Request where
  measure : Measure
  grounds : Grounds
  termSeconds : Nat
  relevantEntity : FactStatus
  failedToAssist : FactStatus
  refusedCorrection : FactStatus

/-- 依第27条采取该措施时，公安机关是否应责令相关单位改正。 -/
@[legal_model] def correction (r : Request) : FactStatus :=
  if r.measure ∈ assistance.expected then
    (mayTake r.grounds r.termSeconds).and (r.relevantEntity.and r.failedToAssist)
  else .negated

@[legal_model] def orderModel : LegalModel (Request → FactStatus) :=
  ⟨{ source := art71
     methods := [.literal, .systematic]
     conclusion := "依照第27条要求协助，先核对采取时的法定条件和措施种类，再核对单位身份及未协助事实。"
     scopeNote := "限采取时的协助，不从未协助推定拒不改正。"
     supporting := [⟨art27p2, .relatedProvision, "采取措施的批准、风险和期限限制。"⟩]
     externalFacts := ["相关单位身份、未协助事实和请求所涉措施的要件。"] },
   correction⟩

theorem correction_iff (r : Request) :
    correction r = .established ↔ (r.measure = .stopPayment ∨ r.measure = .freeze) ∧
      mayTake r.grounds r.termSeconds = .established ∧
      r.relevantEntity = .established ∧ r.failedToAssist = .established := by
  have mem : r.measure ∈ assistance.expected ↔
      r.measure = .stopPayment ∨ r.measure = .freeze := by cases r.measure <;> decide
  simp only [correction, mem]
  split <;> simp_all [FactStatus.and_eq_established_iff]

/-- 直接负责的主管人员、其他直接责任人员，均按人核定。 -/
@[legal_model, legal_non_action] inductive Role where
  | supervisor | otherResponsible
  deriving DecidableEq

@[legal_model] def roles : LegalModel (List Role) :=
  ⟨{ source := art71
     methods := [.literal]
     conclusion := "两类人员均在并罚范围，仅有一般雇佣关系不足。"
     scopeNote := "不从单位违法自动认定个人责任。" },
   [.supervisor, .otherResponsible]⟩

@[legal_model] def rolesMapping : LegalModel.EnumerationMapping roles :=
  { entries := [("直接负责的主管人员", [.supervisor]), ("其他直接责任人员", [.otherResponsible])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 核对单位与一名已核定直接责任人员的并罚方案。仅验明文数额界限，零分不代表已处罚。 -/
@[legal_model] def fineBounds (r : Request) (role : Role) (entity person : Nat) : FactStatus :=
  if role ∈ roles.expected ∧ 5000000 ≤ entity ∧ entity ≤ 20000000 ∧ person ≤ 5000000 then
    (correction r).and r.refusedCorrection
  else .negated

@[legal_model] def fineModel : LegalModel (Request → Role → Nat → Nat → FactStatus) :=
  ⟨{ source := art71
     methods := [.literal]
     conclusion := "拒不改正才触发并罚。单位上下界均含，个人按每人核对明示上限，不把上限当作合计额度。"
     scopeNote := "按分检验明示界限，不赋予零元罚款效力，不判断情节严重时建议处分的条件。"
     supporting := [⟨art27p2, .relatedProvision, "协助请求的基础措施。"⟩]
     externalFacts := ["拒不改正已经单独调查。个人为直接负责的主管人员或其他直接责任人员。"] },
   fineBounds⟩

theorem fine_iff (r : Request) (role : Role) (u p : Nat) :
    fineBounds r role u p = .established ↔ correction r = .established ∧
      r.refusedCorrection = .established ∧ 5000000 ≤ u ∧ u ≤ 20000000 ∧ p ≤ 5000000 := by
  have listed : role ∈ roles.expected := by cases role <;> decide
  unfold fineBounds
  split <;> simp_all only [FactStatus.and_eq_established_iff] <;> grind

/-- 任意金额都不能把拒不改正未定变成确定并罚。 -/
theorem refusal_pending (r : Request) (role : Role) (h : correction r = .established)
    (hr : r.refusedCorrection = .undetermined) (u p : Nat) :
    fineBounds r role u p = .undetermined ↔ 5000000 ≤ u ∧ u ≤ 20000000 ∧ p ≤ 5000000 := by
  have listed : role ∈ roles.expected := by cases role <;> decide
  simp [fineBounds, listed, h, hr, FactStatus.and]

example :
    let r : Request := ⟨.freeze, ⟨.established, (fun | .loss => .established | .transfer => .negated), .established⟩,
      3600, .established, .established, .established⟩
    correction {r with measure := .seize} = .negated ∧
    correction {r with refusedCorrection := .negated} = .established ∧
    fineBounds {r with refusedCorrection := .negated} .supervisor 5000000 1 = .negated ∧
    fineBounds r .supervisor 4999999 1 = .negated ∧ fineBounds r .supervisor 5000000 1 = .established ∧
    fineBounds r .otherResponsible 20000000 5000000 = .established ∧ fineBounds r .supervisor 20000001 1 = .negated ∧
    fineBounds r .supervisor 5000000 5000001 = .negated := by decide

end CnLaw.Semantics.AntiOrganizedCrime
