import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国黄河保护法（2022-10-30 通过，2023-04-01 施行）
生态环境部 https://www.mee.gov.cn/ywgz/fgbz/fl/202210/t20221030_998324.shtml

第55条第1款末句的禁令 → 第116条执法主体、限期整改、罚款与吊证。
同一次取用行为，金额以分计。仅核对条文规定的后果，不作个案处罚决定。
-/

namespace CnLaw.Semantics.YellowRiver.Irrigation
open CnLaw CnLaw.Organization

@[legal_source] def art55p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_022", "2022-10-30", ⟨55, 0⟩, "1"⟩
  quotation := "黄河流域县级以上地方人民政府应当组织发展高效节水农业，加强农业节水设施和农业用水计量设施建设，选育推广低耗水、高耐旱农作物，降低农业耗水量。禁止取用深层地下水用于农业灌溉。"

/-- 三个事实分别为黄河流域内、实际取用深层地下水、该水用于农业灌溉。 -/
@[legal_model] def ban : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art55p1
     methods := [.literal]
     conclusion := "末句按水源和用途共同限定禁令，首句政府组织职责不限制取用主体。"
     scopeNote := "只判断黄河流域内该项取用，不推论其他取水合法。"
     externalFacts := ["流域归属按本法第2条核定，水层、实际取用和用途须查明。"] },
   fun basin deep irrigation => (basin.and deep).and irrigation⟩

/-- 任一要件被否定即排除该禁令，缺证本身不排除。 -/
theorem ban_iff (b d i : FactStatus) :
    (ban.expected b d i = .established ↔
      b = .established ∧ d = .established ∧ i = .established) ∧
    (ban.expected b d i = .negated ↔
      b = .negated ∨ d = .negated ∨ i = .negated) := by
  cases b <;> cases d <;> cases i <;> decide

@[legal_source] def art116 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_022", "2022-10-30", ⟨116, 0⟩, "1"⟩
  quotation := "违反本法规定，黄河流域农业灌溉取用深层地下水的，由县级以上地方人民政府水行政主管部门或者黄河流域管理机构及其所属管理机构责令限期整改，可以处十万元以下罚款；情节严重的，处十万元以上五十万元以下罚款，吊销取水许可证。"

/-- 本条列举的执法机关类别。 -/
@[legal_model, legal_non_action] inductive Authority where
  | localWater -- 县级以上地方人民政府水行政主管部门
  | basin -- 黄河流域管理机构
  | subordinate -- 该流域管理机构所属管理机构
  deriving DecidableEq

@[legal_model] def authorities : LegalModel (List Authority) :=
  ⟨{ source := art116
     methods := [.literal]
     conclusion := "或者连接地方与流域两侧，流域一侧包括所属管理机构。"
     scopeNote := "仅列机关类型，不分配具体案件管辖。" },
   [.localWater, .basin, .subordinate]⟩

@[legal_model] def authorityMapping : LegalModel.EnumerationMapping authorities :=
  { entries := [("县级以上地方人民政府水行政主管部门", [.localWater]),
                ("黄河流域管理机构及其所属管理机构", [.basin, .subordinate])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 只检验候选罚款。none 表示不处罚款，some 0 表示提出零金额。
严重性未定时，仅两档共同接受或共同排除的方案能确定。 -/
@[legal_model] def fine : LegalModel (FactStatus → Option Nat → FactStatus) :=
  ⟨{ source := art116
     methods := [.literal]
     conclusion := "可以处保留不罚款选项，严重档必须罚款。以上、以下均含本数。"
     scopeNote := "已触及本条时的金额检验，不从罚款推定是否吊证。"
     assumptions := ["实际罚款为正整数分，未设额外法定最低额。"]
     externalFacts := ["情节严重须另行认定。"] },
   fun serious proposed =>
     let ordinary := match proposed with
       | none => true
       | some n => decide (0 < n ∧ n ≤ 10000000)
     let aggravated := match proposed with
       | none => false
       | some n => decide (10000000 ≤ n ∧ n ≤ 50000000)
     match serious with
     | .negated => .ofBool ordinary
     | .established => .ofBool aggravated
     | .undetermined =>
       if ordinary == aggravated then .ofBool ordinary else .undetermined⟩

/-- 两档的全部正金额边界，包括对零金额的排除。 -/
theorem bands_iff (n : Nat) :
    (fine.expected .negated (some n) = .established ↔ 0 < n ∧ n ≤ 10000000) ∧
    (fine.expected .established (some n) = .established ↔
      10000000 ≤ n ∧ n ≤ 50000000) := by
  by_cases lo : 0 < n ∧ n ≤ 10000000 <;>
    by_cases hi : 10000000 ≤ n ∧ n ≤ 50000000 <;>
    simp [fine, -Bool.decide_and, lo, hi, FactStatus.ofBool] <;> omega

/-- 十万元是唯一共用金额。严重性未核时，超出两档或零金额均可排除。 -/
theorem pending_iff (n : Nat) :
    (fine.expected .undetermined (some n) = .established ↔ n = 10000000) ∧
    (fine.expected .undetermined (some n) = .negated ↔ n = 0 ∨ 50000000 < n) := by
  by_cases lo : 0 < n ∧ n ≤ 10000000 <;>
    by_cases hi : 10000000 ≤ n ∧ n ≤ 50000000 <;>
    simp [fine, -Bool.decide_and, lo, hi, FactStatus.ofBool] <;> omega

/-- 三项分别检验本条是否要求限期整改、是否接受候选罚款、是否要求吊证。
否定表示本条不支持该项。 -/
@[legal_model] structure Effects where
  rectify : FactStatus
  fineAccepted : FactStatus
  revoke : FactStatus
  deriving DecidableEq

@[legal_model] def response :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Option Nat → Effects) :=
  ⟨{ source := art116
     supporting := [⟨art55p1, .relatedProvision, "同版第55条第1款末句规定取用禁令。"⟩]
     methods := [.literal]
     conclusion := "限期整改针对违法取用，严重时改用必罚档并吊证，未以逾期未整改为前提。"
     scopeNote := "按本条所列机关的规范后果核对，不判断有无可吊销的证件或一般减免事由。"
     externalFacts := ["前三项同禁令，第四项为情节严重，第五项为拟处罚款。"] },
   fun b d i serious proposed =>
     let violation := ban.expected b d i
     ⟨violation, violation.and (fine.expected serious proposed), violation.and serious⟩⟩

/-- 吊证比整改多一个严重性条件。 -/
theorem orders_iff (b d i s : FactStatus) (p : Option Nat) :
    let r := response.expected b d i s p
    (r.rectify = .established ↔ b = .established ∧ d = .established ∧ i = .established) ∧
    (r.revoke = .established ↔ r.rectify = .established ∧ s = .established) :=
  ⟨(ban_iff b d i).1, FactStatus.and_eq_established_iff _ _⟩

/-- 不罚款仅在已确认违法且已排除严重时，才是本条确定可选的方案。 -/
theorem omission_iff (b d i s : FactStatus) :
    (response.expected b d i s none).fineAccepted = .established ↔
      (b = .established ∧ d = .established ∧ i = .established) ∧ s = .negated := by
  change (FactStatus.and (ban.expected b d i) (fine.expected s none)) = _ ↔ _
  rw [FactStatus.and_eq_established_iff, (ban_iff b d i).1]
  cases s <;> simp [fine, FactStatus.ofBool]

/-- 金额落在相应区间仍须核实全部取用要件。 -/
theorem proposed_iff (b d i s : FactStatus) (n : Nat) :
    (response.expected b d i s (some n)).fineAccepted = .established ↔
      (b = .established ∧ d = .established ∧ i = .established) ∧
      match s with
      | .negated => 0 < n ∧ n ≤ 10000000
      | .established => 10000000 ≤ n ∧ n ≤ 50000000
      | .undetermined => n = 10000000 := by
  change (FactStatus.and (ban.expected b d i) (fine.expected s (some n))) = _ ↔ _
  rw [FactStatus.and_eq_established_iff, (ban_iff b d i).1]
  cases s <;> simp only [(bands_iff n).1, (bands_iff n).2, (pending_iff n).1]

/-- 对任意严重性，十万元均满足金额条件，吊证要求仍随严重性变化。 -/
theorem shared_endpoint (s : FactStatus) :
    response.expected .established .established .established s (some 10000000) =
      ⟨.established, .established, s⟩ := by
  cases s <;> decide

example : ban.expected .established .undetermined .established = .undetermined ∧
    ban.expected .established .established .negated = .negated := by decide

example : fine.expected .negated (some 0) = .negated ∧
    fine.expected .negated (some 1) = .established ∧
    fine.expected .established (some 9999999) = .negated ∧
    fine.expected .negated (some 10000001) = .negated ∧
    fine.expected .established (some 50000000) = .established ∧
    fine.expected .established (some 50000001) = .negated := by decide

example : response.expected .established .established .established .undetermined none =
    ⟨.established, .undetermined, .undetermined⟩ := by decide

end CnLaw.Semantics.YellowRiver.Irrigation
