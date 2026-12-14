import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 著作权许可、转让与付酬
《中华人民共和国著作权法》2020年第三次修正，2021年6月1日起施行。
第10、25、26、27、29、30条。国家版权局公布文本
https://www.ncac.gov.cn/xxfb/flfg/flfg_532/202103/t20210309_50530.html

按同一作品、同一具体使用或拟转让的权利逐项判断。成立、否定、待核针对各个命题，
不把排除合同义务当作排除报酬义务，也不从形式要求推断合同效力。
-/
namespace CnLaw.Semantics.CopyrightContracts
open CnLaw CnLaw.Organization

/-- 第26条第1款的一般许可合同义务。例外指本法实际允许本次使用不经许可。 -/
@[legal_model] def licenceDue (usesAnother withoutPermissionAllowed : FactStatus) : FactStatus :=
  usesAnother.and withoutPermissionAllowed.not

@[legal_model] def licenceRule := LegalModel.mk
  { source := { provision := ⟨.registered "cn_03_004", "2021-06-01", 26, "1"⟩
                quotation := "使用他人作品应当同著作权人订立许可使用合同，本法规定可以不经许可的除外。" }
    methods := [.literal]
    conclusion := "确认使用他人作品且排除本法免许可事由，才确认本款订立许可使用合同的义务。"
    scopeNote := "不判断是否已订约、合同形式、是否付酬或其他义务。"
    externalFacts := ["使用他人作品的事实及本次使用可否适用本法规定的免许可事由。"] }
  licenceDue

theorem licence_due_iff (u e : FactStatus) :
    licenceDue u e = .established ↔ u = .established ∧ e = .negated := by
  cases u <;> cases e <;> decide

theorem exception_pending (u : FactStatus) :
    licenceDue u .undetermined = .undetermined ↔ u ≠ .negated := by
  cases u <;> decide

/-- 第25条第1款，限在教科书中汇编他人作品。
前三项为法定编写出版目的、已发表、作品种类及取用范围符合，第四项为其他免许可事由。
第一项结果核对一般许可合同义务，第二项仅核对本款付酬路径。 -/
@[legal_model] def textbook (purpose published covered : FactStatus)
    (anotherException : FactStatus) : FactStatus × FactStatus :=
  let qualifies := purpose.and (published.and covered)
  (licenceDue .established (qualifies.or anotherException), qualifies)

@[legal_model] def textbookRule := LegalModel.mk
  { source := { provision := ⟨.registered "cn_03_004", "2021-06-01", 25, "1"⟩
                quotation := "为实施义务教育和国家教育规划而编写出版教科书，可以不经著作权人许可，在教科书中汇编已经发表的作品片段或者短小的文字作品、音乐作品或者单幅的美术作品、摄影作品、图形作品，但应当按照规定向著作权人支付报酬，指明作者姓名或者名称、作品名称，并且不得侵犯著作权人依照本法享有的其他权利。" }
    methods := [.literal, .systematic]
    supporting := [⟨licenceRule.reading.source, .relatedProvision, "本款是第26条所指免许可事由之一。"⟩]
    conclusion := "教科书本款路径成立时免许可但仍须按规定付酬。其他免许可事由不能单独证明本款付酬义务。"
    scopeNote := "只核对第25条第1款文本，未将旧部门规章中的作者事先声明例外写入本款。另有免许可事由独立核实。不裁断既往未履行附随义务的法律后果。"
    assumptions := ["出版前的义务核对，未把已支付报酬作为适用前提。署名、指明作品名称和不得侵犯其他权利仍须另核。"]
    externalFacts := ["目的以法条整体核实，作品是否已发表，种类与取用范围及另有免许可事由。"] }
  textbook

theorem textbook_fee_iff (p a c e : FactStatus) :
    (textbook p a c e).2 = .established ↔
      p = .established ∧ a = .established ∧ c = .established := by
  simp only [textbook, FactStatus.and_eq_established_iff]

/-- 即使其他免许可事由尚未查明，第25条路径的付酬义务也可以独立确认。 -/
theorem textbook_no_licence_but_fee (e : FactStatus) :
    textbook .established .established .established e =
      (.negated, .established) := by cases e <;> decide

theorem textbook_other_exception (p a c : FactStatus) :
    (textbook p a c .established).1 = .negated ∧
    (textbook p a c .established).2 = (textbook p a c .negated).2 := by
  unfold textbook
  generalize p.and (a.and c) = f
  cases f <;> decide

example : textbook .established .undetermined .established .negated =
    (.undetermined, .undetermined) ∧
    textbook .established .negated .established .established =
      (.negated, .negated) := by decide

/-- 第10条第3款。核对单项权利是否落在可全部或部分转让的列明范围。
输入印刷项号。不明或误录为0、18及以上的项号不能参照有效项号判定。 -/
@[legal_model] def transferRange : Option Nat → FactStatus
  | none => .undetermined
  | some n =>
    if n = 0 ∨ 17 < n then .undetermined
    else .ofBool (decide (5 ≤ n))

@[legal_model] def rangeRule := LegalModel.mk
  { source := { provision := ⟨.registered "cn_03_004", "2021-06-01", 10, "3"⟩
                quotation := "著作权人可以全部或者部分转让本条第一款第五项至第十七项规定的权利，并依照约定或者本法有关规定获得报酬。" }
    methods := [.literal]
    conclusion := "第十条第一款第五至第十七项在本款全部或部分转让的列明范围内。"
    scopeNote := "只核对权利范围，不判断处分权限、合同效力或价金。"
    externalFacts := ["权利对应的法定项号，含第十七项下的具体归类。"] }
  transferRange

theorem transfer_range_iff (i : Option Nat) :
    transferRange i = .established ↔ ∃ n, i = some n ∧ 5 ≤ n ∧ n ≤ 17 := by
  cases i with
  | none => simp [transferRange]
  | some n =>
    by_cases out : n = 0 ∨ 17 < n
    · have h : ¬ (5 ≤ n ∧ n ≤ 17) := by omega
      simp [transferRange, out, h]
    · have h : n ≤ 17 := by omega
      by_cases lower : 5 ≤ n <;> simp [transferRange, out, FactStatus.ofBool, lower, h]

theorem outside_index (n : Nat) :
    transferRange (some n) = .undetermined ↔ n = 0 ∨ 17 < n := by
  by_cases h : n = 0 ∨ 17 < n
  · simp [transferRange, h]
  · by_cases lower : 5 ≤ n <;> simp [transferRange, h, FactStatus.ofBool, lower]

/-- 全部、部分转让均按具体权利核对书面要求。 -/
@[legal_model] def transferWriting (transfer : FactStatus) (item : Option Nat) : FactStatus :=
  transfer.and (transferRange item)

@[legal_model] def transferRule := LegalModel.mk
  { source := { provision := ⟨.registered "cn_03_004", "2021-06-01", 27, "1"⟩
                quotation := "转让本法第十条第一款第五项至第十七项规定的权利，应当订立书面合同。" }
    methods := [.literal, .systematic]
    supporting := [⟨rangeRule.reading.source, .relatedProvision, "全部或部分转让均按具体所涉权利核对。"⟩]
    conclusion := "转让第五至第十七项权利须订立书面合同，含两端。"
    scopeNote := "只判断第27条第1款书面要求。未命中不表示其他权利可转让，也不判断许可形式或合同效力。"
    externalFacts := ["拟议交易是否为全部或部分转让，以及权利项号。"] }
  transferWriting

theorem writing_iff (t : FactStatus) (i : Option Nat) :
    transferWriting t i = .established ↔
      t = .established ∧ ∃ n, i = some n ∧ 5 ≤ n ∧ n ≤ 17 := by
  simp only [transferWriting, FactStatus.and_eq_established_iff, transfer_range_iff]

theorem unknown_index (t : FactStatus) :
    transferWriting t none = .undetermined ↔ t ≠ .negated := by
  cases t <;> decide

theorem partial_transfer_edges (t : FactStatus) :
    transferWriting t (some 4) = .negated ∧
    transferWriting t (some 5) = t ∧ transferWriting t (some 17) = t := by
  cases t <;> decide

example : transferWriting .established (some 0) = .undetermined ∧
    transferWriting .established (some 18) = .undetermined ∧
    transferWriting .established (some 12) = .established := by decide

/-- 第29条，限许可或转让合同的另一方。两项证据分别是合同明确授予该权利、著作权人另行同意行使。 -/
@[legal_model] def exerciseBar (expressGrant separateConsent : FactStatus) : FactStatus :=
  (expressGrant.or separateConsent).not

@[legal_model] def exerciseRule := LegalModel.mk
  { source := { provision := ⟨.registered "cn_03_004", "2021-06-01", 29, "1"⟩
                quotation := "许可使用合同和转让合同中著作权人未明确许可、转让的权利，未经著作权人同意，另一方当事人不得行使。" }
    methods := [.literal]
    conclusion := "未明示授予且未经同意时，本条禁止另一方行使该权利。"
    scopeNote := "逐项评价同一权利，不能以合同已书面订立代替明确授权。否定只排除本条禁令。"
    externalFacts := ["合同范围及针对该项权利的同意事实。"] }
  exerciseBar

theorem exercise_bar_iff (g c : FactStatus) :
    exerciseBar g c = .established ↔ g = .negated ∧ c = .negated := by
  cases g <;> cases c <;> decide

theorem consent_changes_result (c : FactStatus) :
    exerciseBar .negated c = c.not ∧ exerciseBar .established c = .negated := by
  cases c <;> decide

/-- 拟转让同一项权利，即使需要书面形式，合同最终没有明确授予时仍要核定同意。 -/
theorem writing_and_exercise (n : Nat) (lo : 5 ≤ n) (hi : n ≤ 17) (c : FactStatus) :
    transferWriting .established (some n) = .established ∧
    exerciseBar .negated c = c.not :=
  ⟨(writing_iff _ _).mpr ⟨rfl, n, rfl, lo, hi⟩, (consent_changes_result c).1⟩

/-- 第30条第二句。先查使用作品是否负有付酬义务，再查付酬标准是否确属约定不明确。 -/
@[legal_model] def mandatoryStandard (feeDue unclearAgreement : FactStatus) : FactStatus :=
  feeDue.and unclearAgreement

@[legal_model] def paymentRule := LegalModel.mk
  { source := { provision := ⟨.registered "cn_03_004", "2021-06-01", 30, "1"⟩
                quotation := "使用作品的付酬标准可以由当事人约定，也可以按照国家著作权主管部门会同有关部门制定的付酬标准支付报酬。当事人约定不明确的，按照国家著作权主管部门会同有关部门制定的付酬标准支付报酬。" }
    methods := [.literal]
    conclusion := "付酬义务成立且当事人约定不明确时，应适用主管部门会同有关部门制定的付酬标准。"
    scopeNote := "仅核对第二句强制路径，不排除第一句可选标准。无约定是否属于约定不明确另核，不处理转让价金。"
    externalFacts := ["使用作品的付酬义务、约定不明确的认定。未见协议材料时不得直接认定约定不明确。"] }
  mandatoryStandard

theorem mandatory_standard_iff (f u : FactStatus) :
    mandatoryStandard f u = .established ↔ f = .established ∧ u = .established :=
  FactStatus.and_eq_established_iff f u

theorem fee_unresolved (u : FactStatus) :
    mandatoryStandard .undetermined u ≠ .established ∧
    mandatoryStandard .established u = u := by
  cases u <;> decide

example : exerciseBar .negated .undetermined = .undetermined ∧
    mandatoryStandard .established .undetermined = .undetermined ∧
    mandatoryStandard .established .established = .established := by decide

end CnLaw.Semantics.CopyrightContracts
