import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.FixedFine

/-!
# 《中华人民共和国海上交通安全法》进出口岸与进出港报告
2021年4月29日修订，2021年9月1日起施行。江苏海事局公布文本
https://www.js.msa.gov.cn/art/2021/9/9/art_842_842.html

第46条三款分别判断申请并受检、临时进入许可、国内报告；第104条依次判断
严重情形吊证、国内未依法报告罚款。国际航行罚款沿用 FixedFine.VesselClearance。
限本法一般规则，每次查询一个进出事件、一个已识别的受罚身份。特殊制度另核。
-/
namespace CnLaw.Semantics.MaritimeTraffic.PortPassage
open CnLaw CnLaw.Organization CnLaw.Semantics.FixedFine

/-! ## 第46条第1款 -/

@[legal_source] def internationalText : LawSource.SourceText where
  provision := ⟨.registered "cn_04_005", "2021-09-01", ⟨46, 0⟩, "1"⟩
  quotation := "国际航行船舶进出口岸，应当依法向海事管理机构申请许可并接受海事管理机构及其他口岸查验机构的监督检查。海事管理机构应当自受理申请之日起五个工作日内作出许可或者不予许可的决定。"

/-- 国际航行属性与进出口岸行为分别核定。申请许可和接受监督检查同时要求。 -/
@[legal_model] def applicationAndInspection (international passage : FactStatus) : FactStatus :=
  international.and passage

@[legal_model] def applicationBinding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := internationalText, methods := [.literal]
     conclusion := "以航行性质及口岸进出为条件，并字连接申请许可与接受海事管理机构及其他口岸查验机构监督检查两项义务。"
     scopeNote := "仅判断两项共同义务，不由申请推断许可已取得。"
     externalFacts := ["国际航行属性及进出口岸事实，不以船籍替代航行属性。"] },
   applicationAndInspection⟩

theorem application_iff (i p : FactStatus) :
    applicationAndInspection i p = .established ↔ i = .established ∧ p = .established :=
  FactStatus.and_eq_established_iff i p

/-- 核验已作出的许可或不予许可决定。输入为自受理起核定的工作日数，缺计数时待定。 -/
@[legal_model] def timelyDecision : Option Nat → FactStatus
  | none => .undetermined
  | some days => if days ≤ 5 then .established else .negated

@[legal_model] def decisionBinding : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := internationalText, methods := [.literal]
     conclusion := "自受理起算，许可与不予许可共用含第五个工作日的上限。"
     scopeNote := "仅国际航行船舶口岸申请已受理且海事管理机构已作决定的时限核验，不推定逾期许可。"
     assumptions := ["输入为已按适用规则计算的非负工作日数，零表示受理当日作出。"]
     externalFacts := ["受理与决定时间、工作日历及依法应扣除的时间。"] }, timelyDecision⟩

theorem decision_iff (d : Option Nat) :
    (timelyDecision d = .established ↔ ∃ n, d = some n ∧ n ≤ 5) ∧
    (timelyDecision d = .negated ↔ ∃ n, d = some n ∧ 5 < n) ∧
    (timelyDecision d = .undetermined ↔ d = none) := by
  cases d with
  | none => simp [timelyDecision]
  | some n => by_cases h : n ≤ 5 <;> simp [timelyDecision, h] <;> omega

example :
    timelyDecision (some 0) = .established ∧ timelyDecision (some 4) = .established ∧
    timelyDecision (some 5) = .established ∧ timelyDecision (some 6) = .negated ∧
    timelyDecision none = .undetermined := by decide

/-! ## 第46条第2、3款 -/

@[legal_source] def temporaryText : LawSource.SourceText where
  provision := ⟨.registered "cn_04_005", "2021-09-01", ⟨46, 0⟩, "2"⟩
  quotation := "外国籍船舶临时进入非对外开放水域，应当依照国务院关于船舶进出口岸的规定取得许可。"

/-- 临时进入非对外开放水域的独立许可要求。 -/
@[legal_model] def temporaryPermit (foreignFlag temporaryEntry nonOpen : FactStatus) : FactStatus :=
  foreignFlag.and (temporaryEntry.and nonOpen)

@[legal_model] def temporaryBinding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := temporaryText, methods := [.literal]
     conclusion := "外国籍、临时进入和非对外开放水域须同时成立，触发依国务院有关规定取得许可的要求。"
     scopeNote := "不移用第一款五工作日时限，不推断已获准进入。"
     externalFacts := ["船籍、临时进入事实和水域开放状态。"] }, temporaryPermit⟩

theorem temporary_iff (f t w : FactStatus) :
    temporaryPermit f t w = .established ↔
      f = .established ∧ t = .established ∧ w = .established := by
  simp only [temporaryPermit, FactStatus.and_eq_established_iff]

@[legal_source] def reportText : LawSource.SourceText where
  provision := ⟨.registered "cn_04_005", "2021-09-01", ⟨46, 0⟩, "3"⟩
  quotation := "国内航行船舶进出港口、港外装卸站，应当向海事管理机构报告船舶的航次计划、适航状态、船员配备和客货载运等情况。"

/-- 进出港口、进出港外装卸站是两个独立触发地点。 -/
@[legal_model] def reportDue (domestic port station : FactStatus) : FactStatus :=
  domestic.and (port.or station)

@[legal_model] def reportBinding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := reportText, methods := [.literal]
     conclusion := "国内航行船舶进出任一列举地点即须向海事管理机构报告航次计划、适航状态、船员配备和客货载运等情况。"
     scopeNote := "只判义务触发，等字不封闭报告内容，不因一项记录缺失直接认定违法。"
     externalFacts := ["国内航行属性、进出港口及进出港外装卸站事实。"] }, reportDue⟩

@[legal_model, legal_non_action] inductive ReportPlace where
  | port | station
  deriving DecidableEq

@[legal_model] def reportPlaces : LegalModel (List ReportPlace) :=
  ⟨{ source := reportText, methods := [.literal]
     conclusion := "港口与港外装卸站并列，任一地点均可单独满足地点条件。"
     scopeNote := "仅列进出地点，不封闭报告事项。"
     externalFacts := ["进出地点的性质。"] },
   [.port, .station]⟩

@[legal_model] def reportPlaceMapping : LegalModel.EnumerationMapping reportPlaces :=
  { entries := [("港口", [.port]), ("港外装卸站", [.station])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

theorem report_iff (d p s : FactStatus) :
    reportDue d p s = .established ↔
      d = .established ∧ (p = .established ∨ s = .established) := by
  cases d <;> cases p <;> cases s <;> decide

-- 将明列地点逐一代入，核对每一地点单独触发报告义务的结果。
example (place : ReportPlace) :
    place ∈ reportPlaces.expected ↔
      reportDue .established (if place = .port then .established else .negated)
        (if place = .station then .established else .negated) = .established := by
  cases place <;> decide

example :
    applicationAndInspection .established .negated = .negated ∧
    temporaryPermit .established .established .undetermined = .undetermined ∧
    temporaryPermit .established .established .established = .established ∧
    reportDue .established .negated .established = .established ∧
    reportDue .established .negated .undetermined = .undetermined ∧
    reportDue .established .negated .negated = .negated := by decide

/-! ## 第104条第1款，吊证对象小于罚款对象范围 -/

@[legal_source] def revocationText : LawSource.SourceText where
  provision := ⟨.registered "cn_04_005", "2021-09-01", ⟨104, 0⟩, "1"⟩
  quotation := "国际航行船舶未经许可进出口岸的，由海事管理机构对违法船舶的所有人、经营人或者管理人处三千元以上三万元以下的罚款，对船长、责任船员或者其他责任人员，处二千元以上二万元以下的罚款；情节严重的，吊销船长、责任船员的船员适任证书。"

/-- 本次核验的法定身份组。其他责任人员指仅以该身份受查者。 -/
@[legal_model, legal_non_action] inductive Party where
  | ownerOperatorManager
  | masterOrResponsibleCrew
  | otherResponsible
  deriving DecidableEq

/-- 按实际进出时有无许可判断，严重程度独立核定。 -/
@[legal_model] def revoke (international passage licensed serious : FactStatus)
    (party : Party) : FactStatus :=
  match party with
  | .masterOrResponsibleCrew =>
    (applicationAndInspection international passage).and (licensed.not.and serious)
  | _ => .negated

@[legal_model] def revokeBinding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → Party → FactStatus) :=
  ⟨{ source := revocationText, methods := [.literal, .systematic]
     supporting := [⟨internationalText, .relatedProvision, "第一款的申请义务与本款未经许可进出口岸对应，申请本身不代替获准。"⟩]
     conclusion := "未经许可进出口岸且情节严重时，海事管理机构吊销船长、责任船员的船员适任证书。吊证列举未含其他责任人员。"
     scopeNote := "仅本款吊证，否定不排除罚款。"
     externalFacts := ["航行属性、实际进出口岸、许可效力、情节严重性和责任身份。"] }, revoke⟩

@[legal_model] def revocationParties : LegalModel (List Party) :=
  ⟨{ source := revocationText, methods := [.literal]
     conclusion := "吊证分句仅列船长、责任船员，两者归入同一身份组。"
     scopeNote := "仅核对吊证身份，不由罚款对象推定吊证对象。" },
   [.masterOrResponsibleCrew]⟩

@[legal_model] def revocationPartyMapping : LegalModel.EnumerationMapping revocationParties :=
  { entries := [("船长、责任船员", [.masterOrResponsibleCrew])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

theorem revoke_iff (i p l s : FactStatus) (a : Party) :
    revoke i p l s a = .established ↔
      a = .masterOrResponsibleCrew ∧ i = .established ∧ p = .established ∧
      l = .negated ∧ s = .established := by
  cases a <;> cases l <;>
    simp [revoke, FactStatus.and_eq_established_iff, application_iff, FactStatus.not, and_assoc]

example (a : Party) :
    a ∈ revocationParties.expected ↔
      revoke .established .established .negated .established a = .established := by
  cases a <;> decide

example :
    revoke .established .established .negated .established .masterOrResponsibleCrew = .established ∧
    revoke .established .established .negated .established .otherResponsible = .negated ∧
    revoke .established .established .negated .undetermined .masterOrResponsibleCrew = .undetermined ∧
    revoke .established .established .established .established .masterOrResponsibleCrew = .negated := by decide

/-! ## 第104条第2款，国内航行罚款 -/

@[legal_source] def fineText : LawSource.SourceText where
  provision := ⟨.registered "cn_04_005", "2021-09-01", ⟨104, 0⟩, "2"⟩
  quotation := "国内航行船舶进出港口、港外装卸站未依法向海事管理机构报告的，由海事管理机构对违法船舶的所有人、经营人或者管理人处三千元以上三万元以下的罚款，对船长、责任船员或者其他责任人员处五百元以上五千元以下的罚款。"

/-- 已核定身份的普通罚款档。是否进入本款另由报告义务及履行事实决定。 -/
@[legal_model] def domesticBand : Party → Route
  | .ownerOperatorManager => .band false 3000 30000
  | .masterOrResponsibleCrew | .otherResponsible => .band false 500 5000

/-- 从实际罚款函数取得身份与罚款档的配对，保留吊证所需的身份区分。 -/
@[legal_model] def domesticBands : LegalModel (List (Party × Route)) :=
  ⟨{ source := fineText, methods := [.literal, .systematic]
     supporting := [⟨revocationText, .relatedProvision, "第一款吊证分句单列船长、责任船员，故与其他责任人员分组。"⟩]
     conclusion := "所有人、经营人或者管理人适用三千至三万元档，船长、责任船员和其他责任人员同适用五百至五千元档。"
     scopeNote := "仅列第二款普通罚款，按元记上下限，不判断是否违法。"
     externalFacts := ["本次受查身份。"] },
   [Party.ownerOperatorManager, .masterOrResponsibleCrew, .otherResponsible].map
     (fun a => (a, domesticBand a))⟩

@[legal_model] def domesticBandMapping : LegalModel.EnumerationMapping domesticBands :=
  { entries := [("所有人、经营人或者管理人", [(.ownerOperatorManager, .band false 3000 30000)]),
                ("船长、责任船员", [(.masterOrResponsibleCrew, .band false 500 5000)]),
                ("其他责任人员", [(.otherResponsible, .band false 500 5000)])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- reported 表示已依法向海事管理机构报告。未核定是否违法时保留待定。
否定表示本款不支持该提案，不区分未触发与金额不符。 -/
@[legal_model] def domesticFine (domestic port station reported : FactStatus)
    (party : Party) (fen : Nat) : FactStatus :=
  match (reportDue domestic port station).and reported.not with
  | .established => if accepts (domesticBand party) fen then .established else .negated
  | status => status

@[legal_model] def fineBinding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → Party → Nat → FactStatus) :=
  ⟨{ source := fineText, methods := [.literal, .systematic]
     supporting := [⟨reportText, .relatedProvision, "以第三款报告义务确定国内航行及进出地点范围。"⟩]
     conclusion := "应报而未依法报告，海事管理机构对违法船舶所有人、经营人或者管理人处三千至三万元，对船长、责任船员或者其他责任人员处五百至五千元。上下限均含。"
     scopeNote := "分别核验各身份，不合计，不处理个案减免或其他法律责任。"
     assumptions := ["金额为整数分，零表示省略罚款。先核违法事实，再核金额。"]
     externalFacts := ["航行性质、进出地点、是否依法报告及被处罚人身份。"] }, domesticFine⟩

theorem domesticFine_iff (d p s r : FactStatus) (a : Party) (n : Nat) :
    domesticFine d p s r a n = .established ↔
      d = .established ∧ (p = .established ∨ s = .established) ∧ r = .negated ∧
      ((a = .ownerOperatorManager ∧ 300000 ≤ n ∧ n ≤ 3000000) ∨
       (a ≠ .ownerOperatorManager ∧ 50000 ≤ n ∧ n ≤ 500000)) := by
  have gate : domesticFine d p s r a n = .established ↔
      (reportDue d p s).and r.not = .established ∧ accepts (domesticBand a) n = true := by
    unfold domesticFine
    cases (reportDue d p s).and r.not <;> simp
  rw [gate, FactStatus.and_eq_established_iff, report_iff]
  cases r <;> cases a <;> simp [FactStatus.not, domesticBand, accepts_band, and_assoc]

/-- 对任意身份和金额，缺证只在尚无决定性排除事实时保留。 -/
theorem fine_pending_iff (d p s r : FactStatus) (a : Party) (n : Nat) :
    domesticFine d p s r a n = .undetermined ↔
      (reportDue d p s = .undetermined ∧ r ≠ .established) ∨
      (reportDue d p s = .established ∧ r = .undetermined) := by
  unfold domesticFine
  cases reportDue d p s <;> cases r <;> simp [FactStatus.and, FactStatus.not]
  split <;> decide

example :
    domesticFine .established .negated .established .negated .otherResponsible 49999 = .negated ∧
    domesticFine .established .negated .established .negated .otherResponsible 50000 = .established ∧
    domesticFine .established .established .negated .negated .masterOrResponsibleCrew 500000 = .established ∧
    domesticFine .established .established .negated .negated .masterOrResponsibleCrew 500001 = .negated ∧
    domesticFine .established .established .negated .established .masterOrResponsibleCrew 500000 = .negated ∧
    domesticFine .established .established .negated .undetermined .masterOrResponsibleCrew 500000 = .undetermined ∧
    domesticFine .established .established .negated .negated .ownerOperatorManager 0 = .negated ∧
    domesticFine .established .established .negated .negated .ownerOperatorManager 1 = .negated ∧
    domesticFine .established .established .negated .negated .ownerOperatorManager 299999 = .negated ∧
    domesticFine .established .established .negated .negated .ownerOperatorManager 300000 = .established ∧
    domesticFine .established .established .negated .negated .ownerOperatorManager 3000000 = .established ∧
    domesticFine .established .established .negated .negated .ownerOperatorManager 3000001 = .negated := by decide

end CnLaw.Semantics.MaritimeTraffic.PortPassage
