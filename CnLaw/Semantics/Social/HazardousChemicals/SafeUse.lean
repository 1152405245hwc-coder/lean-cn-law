import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国危险化学品安全法》安全使用许可与无证生产用料
2025-12-27 通过，第127条规定自 2026-05-01 施行，按全国目录以施行日标版。
国家市场监督管理总局 https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2026/art_4e160e51cc134696a183a5f531f097e5.html
先按第48条核对同一适用标准下的用量与主体，再按第100条第2款区分首次处置与逾期效果。
限本法适用范围内的单项判断，不自行确定目录、折算或多品种汇总规则，不推断个案最终处罚。
-/

namespace CnLaw.Semantics.HazardousChemicals
open CnLaw CnLaw.Organization

@[legal_source] def art48p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_030", "2026-05-01", ⟨48, 0⟩, "1"⟩
  quotation := "使用国家规定种类的危险化学品从事生产并且使用量达到规定数量的化工企业（属于危险化学品生产企业的除外，下同），应当依照本法的规定取得危险化学品安全使用许可证。"

@[legal_source] def art48p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_030", "2026-05-01", ⟨48, 0⟩, "2"⟩
  quotation := "前款规定的危险化学品种类及其使用量的数量标准，由国务院应急管理部门会同公安、农业农村部门确定并公布。"

/-- 同一使用行为。数量对依次为实际使用量和规定数量，按同一期间、单位精确整数化。
任一数值或可比性未核均传 none。生产用途和企业本身属于危化品生产企业分别核定。 -/
@[legal_model] structure UseFacts where
  chemicalEnterprise : FactStatus
  hazardousProducer : FactStatus
  forProduction : FactStatus
  prescribedKind : FactStatus
  quantities : Option (Nat × Nat)

/-- “达到”包括本数。缺少可比数量时，另有确定排除条件仍能否定本项触发。 -/
@[legal_model] def duty (f : UseFacts) : FactStatus :=
  f.hazardousProducer.not.and (f.chemicalEnterprise.and (f.forProduction.and
    (f.prescribedKind.and (match f.quantities with
      | none => .undetermined
      | some (used, threshold) => FactStatus.ofBool (decide (threshold ≤ used))))))

@[legal_model] def permit : LegalModel (UseFacts → FactStatus) :=
  ⟨{ source := art48p1
     methods := [.literal, .systematic]
     supporting := [⟨art48p2, .relatedProvision, "种类与数量均由法定部门确定并公布。"⟩]
     conclusion := "化工企业生产用料须同时满足规定种类和含本数的用量门槛，危险化学品生产企业除外。"
     scopeNote := "仅判断本项安全使用许可义务，不能据此免除安全生产许可或其他义务。"
     assumptions := ["两数共用精确计量尺度，未核事实保留未定。"]
     externalFacts := ["本法适用性、企业身份、生产用途、公布标准适用种类及同口径用量。"] },
   duty⟩

/-- 已核数量时，任何一个主体、用途或种类条件均不能由达量替代。 -/
theorem duty_iff (c p u k : FactStatus) (x t : Nat) :
    permit.expected ⟨c,p,u,k,some (x,t)⟩ = .established ↔
      p = .negated ∧ c = .established ∧ u = .established ∧ k = .established ∧ t ≤ x := by
  by_cases ht : t ≤ x <;> cases p <;> simp [permit, duty, FactStatus.and_eq_established_iff, FactStatus.not,
    FactStatus.ofBool, ht]

/-- 生产企业例外独立于用量证据。 -/
theorem producer_excluded (c u k : FactStatus) (q : Option (Nat × Nat)) :
    permit.expected ⟨c,.established,u,k,q⟩ = .negated := by
  rfl

/-- 缺量不能肯定触发，其他条件齐备时也不能断言豁免。 -/
theorem missing_quantity (c p u k : FactStatus) :
    permit.expected ⟨c,p,u,k,none⟩ ≠ .established ∧
    (p = .negated → c = .established → u = .established → k = .established →
      permit.expected ⟨c,p,u,k,none⟩ = .undetermined) := by
  constructor
  · simp [permit, duty, FactStatus.and_eq_established_iff]
  · rintro rfl rfl rfl rfl
    rfl

/-- 无数量证据时，恰在有其他决定性排除事实时才能否定本项义务。 -/
theorem missing_exclusion_iff (c p u k : FactStatus) :
    permit.expected ⟨c,p,u,k,none⟩ = .negated ↔
      p = .established ∨ c = .negated ∨ u = .negated ∨ k = .negated := by
  cases c <;> cases p <;> cases u <;> cases k <;> decide

-- 合成门槛 10，不代表任何实际品种的公布标准。
example :
    let check := fun x => permit.expected ⟨.established,.negated,.established,.established,some (x,10)⟩
    check 9 = .negated ∧ check 10 = .established ∧ check 11 = .established := by decide

@[legal_source] def art100p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_030", "2026-05-01", ⟨100, 0⟩, "2"⟩
  quotation := "违反本法规定，化工企业未取得危险化学品安全使用许可证，使用危险化学品从事生产的，由应急管理部门责令限期改正，处十万元以上五十万元以下的罚款；逾期不改正的，责令停产整顿。"

/-- 应急管理部门各项法定处置的触发状态及拟罚金额（分）是否落在本款法定幅度内。 -/
@[legal_model] structure Response where
  orderCorrection : FactStatus
  imposeFine : FactStatus
  orderSuspensionForRectification : FactStatus
  fineInBand : Bool
  deriving DecidableEq

/-- held 为相应安全使用许可证取得情况，overdue 为限期届满仍未改正。
金额检验独立于责任是否成立，不能由金额合规反推有权处罚。 -/
@[legal_model] def assess (f : UseFacts) (held overdue : FactStatus) (fen : Nat) : Response :=
  let violation := (permit.expected f).and held.not
  ⟨violation, violation, violation.and overdue, decide (10000000 ≤ fen ∧ fen ≤ 50000000)⟩

@[legal_model] def enforcement : LegalModel (UseFacts → FactStatus → FactStatus → Nat → Response) :=
  ⟨{ source := art100p2
     methods := [.literal, .systematic]
     supporting := [⟨art48p1, .relatedProvision, "违反本法规定回接应取证范围，且生产企业除外下同。"⟩]
     conclusion := "应取证而未取证触发限期改正及并处罚款，逾期不改正再触发停产整顿，罚款含两端。"
     scopeNote := "仅本款通常法定效果，不判断一般行政处罚减免、程序、裁量或实际执行。"
     assumptions := ["一元为一百分，金额只检验区间。"]
     externalFacts := ["同一行为对应的持证情况、改正期限及履行情况、拟罚金额。"] },
   assess⟩

/-- 限期改正与罚款同条件，均不以逾期为前提。 -/
theorem initial_iff (f : UseFacts) (h d : FactStatus) (n : Nat) :
    let r := enforcement.expected f h d n
    r.orderCorrection = r.imposeFine ∧
    (r.imposeFine = .established ↔ permit.expected f = .established ∧ h = .negated) := by
  cases h <;> simp [enforcement, assess, FactStatus.and_eq_established_iff, FactStatus.not]

/-- 逾期不改正本身不足以触发本款停产整顿。 -/
theorem suspension_iff (f : UseFacts) (h d : FactStatus) (n : Nat) :
    (enforcement.expected f h d n).orderSuspensionForRectification = .established ↔
      (permit.expected f = .established ∧ h = .negated) ∧ d = .established := by
  cases h <;> simp [enforcement, assess, FactStatus.and_eq_established_iff, FactStatus.not]

/-- 从法条以万元表示的上下限独立换算，刻画全部越界金额。 -/
theorem outside_band_iff (f : UseFacts) (h d : FactStatus) (n : Nat) :
    (enforcement.expected f h d n).fineInBand = false ↔
      n < 10 * 10000 * 100 ∨ 50 * 10000 * 100 < n := by
  simp [enforcement, assess]
  omega

example :
    let f : UseFacts := ⟨.established,.negated,.established,.established,some (10,10)⟩
    let r := enforcement.expected f .negated
    r .negated 10000000 = ⟨.established,.established,.negated,true⟩ ∧
    r .established 50000000 = ⟨.established,.established,.established,true⟩ ∧
    (r .established 9999999).fineInBand = false ∧
    (r .established 50000001).fineInBand = false ∧
    enforcement.expected f .undetermined .established 0 =
      ⟨.undetermined,.undetermined,.undetermined,false⟩ ∧
    enforcement.expected { f with hazardousProducer := .established } .negated .established 1 =
      ⟨.negated,.negated,.negated,false⟩ := by decide

end CnLaw.Semantics.HazardousChemicals
