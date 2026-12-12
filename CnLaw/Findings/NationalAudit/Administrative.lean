/-!
# 全国 300 部现行法律语义体检（部门 4：行政法）纯 Lean 4 形式化证明

本模块对 `reports/national_300_semantic_audit/04_administrative.md`（91 项，其中 2 项高优先级
`a3a0a0d1bd55` 与 `e04ac3256fb6` 已由 `NationalZ3Discoveries.lean` 证成并在 `proof_index_part_a.json`
中交叉索引）中全部 **26 项待证高优先级疑似立法技术瑕疵**及 **34 项可严格形式化的标准待复核条目**
（共 **60 项全新候选条目**）给出纯 Lean 4.36.0 形式化模型、反例见证、全称刻画与修法补丁证明。

全部证明严格遵循纯内核铁律：零 Mathlib、零 `sorry`、零 `admit`、零 `native_decide`、
零 `set_option maxRecDepth`、零自定义 `axiom`、零编译告警，仅依赖标准逻辑公理
`{propext, Classical.choice, Quot.sound}`。
-/

namespace CnLaw.Findings.NationalAudit.Administrative

/-! ## 一、罚则基数归零、断崖跃升与轻重倒挂（《公务员法》《治安管理处罚法》《公共文化服务保障法》《教育法》《测绘法》《药品管理法》《律师法》《道路交通安全法》《行政处罚法》） -/

/-- `4aa2037341bc`：《公务员法》第 107 条对违规接收单位的罚款为“被处罚人员违法所得 1 倍以上 5 倍以下”，无定额下限。 -/
def civilServantArt107FineMin (personalGainFen : Nat) : Nat := personalGainFen
def civilServantArt107FineMax (personalGainFen : Nat) : Nat := 5 * personalGainFen

theorem civilServant_art107_zero_personal_gain_collapses_employer_fine :
    civilServantArt107FineMin 0 = 0 ∧ civilServantArt107FineMax 0 = 0 := by
  decide

def civilServantArt107PatchedMax (personalGainFen : Nat) : Nat :=
  max 10_000_000 (5 * personalGainFen)

theorem civilServant_art107_patched_positive_floor (g : Nat) :
    civilServantArt107PatchedMax g ≥ 10_000_000 := by
  unfold civilServantArt107PatchedMax
  omega

/-- `244d3d66716a`：《治安管理处罚法》（2025 修订）第 27 条考试作弊罚则：
一般情形处违法所得 1–5 倍罚款（无所得或不足 1,000 元处 1,000–3,000 元）；
“情节较重”仅处 5–15 日拘留、未规定并处罚款（罚款上限降为 0 元）。 -/
def securityArt27NormalFineMinYuan (gainYuan : Nat) : Nat :=
  if gainYuan < 1_000 then 1_000 else gainYuan

def securityArt27NormalFineMaxYuan (gainYuan : Nat) : Nat :=
  if gainYuan < 1_000 then 3_000 else 5 * gainYuan

def securityArt27AggravatedFineMaxYuan (_gainYuan : Nat) : Nat := 0

theorem security_art27_aggravated_fine_inverts_for_all_gains (gainYuan : Nat) :
    securityArt27AggravatedFineMaxYuan gainYuan < securityArt27NormalFineMinYuan gainYuan ∧
    securityArt27AggravatedFineMaxYuan gainYuan < securityArt27NormalFineMaxYuan gainYuan := by
  unfold securityArt27AggravatedFineMaxYuan securityArt27NormalFineMinYuan securityArt27NormalFineMaxYuan
  split <;> omega

theorem security_art27_one_million_witness :
    securityArt27NormalFineMinYuan 1_000_000 = 1_000_000 ∧
    securityArt27NormalFineMaxYuan 1_000_000 = 5_000_000 ∧
    securityArt27AggravatedFineMaxYuan 1_000_000 = 0 := by
  decide

/-- 修法补丁：“情节较重”增补并处同等幅度罚款，保证罚款上限单调不降且不低于 3,000 元。 -/
def securityArt27AggravatedFinePatchedMax (gainYuan : Nat) : Nat :=
  if gainYuan < 1_000 then 3_000 else 5 * gainYuan

theorem security_art27_patched_preserves_monetary_order (gainYuan : Nat) :
    securityArt27NormalFineMaxYuan gainYuan ≤ securityArt27AggravatedFinePatchedMax gainYuan ∧
    securityArt27AggravatedFinePatchedMax gainYuan ≥ 3_000 := by
  unfold securityArt27NormalFineMaxYuan securityArt27AggravatedFinePatchedMax
  split <;> omega

/-- `5b2a714e0a57`：《公共文化服务保障法》第 62 条强制罚款下限断崖（区别于 `NationalZ3Discoveries` 的 5,000 元重叠证明）：
4,999 元适用“可以处一万元以下”（强制下限 0 元、上限 10,000 元），
5,001 元适用“并处两倍以上五倍以下”（强制下限 10,002 元，直接击穿低档全额上限 10,000 元）。 -/
def publicCultureArt62MandatoryFloorYuan (gainYuan : Nat) : Nat :=
  if gainYuan ≥ 5_000 then 2 * gainYuan else 0

def publicCultureArt62LowTierCeilYuan : Nat := 10_000

theorem publicCulture_art62_floor_cliff_4999_to_5001 :
    publicCultureArt62MandatoryFloorYuan 4_999 = 0 ∧
    publicCultureArt62MandatoryFloorYuan 5_001 = 10_002 ∧
    publicCultureArt62MandatoryFloorYuan 5_001 > publicCultureArt62LowTierCeilYuan := by
  decide

/-- `61ef340a68b7`：《教育法》第 77 条顶替入学禁考年限（年）：
第 2 款直接顶替者 2–5 年，第 3 款串通出借身份者 1–3 年，第 4 款组织/指使者 0 年（未配置禁考）。 -/
inductive AdmissionImpersonationRole where
  | directImpersonator
  | colludingLender
  | organizerInstigator
  deriving DecidableEq, Repr

def educationArt77BanMinYears : AdmissionImpersonationRole → Nat
  | .directImpersonator  => 2
  | .colludingLender     => 1
  | .organizerInstigator => 0

def educationArt77BanMaxYears : AdmissionImpersonationRole → Nat
  | .directImpersonator  => 5
  | .colludingLender     => 3
  | .organizerInstigator => 0

theorem education_art77_organizer_lighter_than_lender :
    educationArt77BanMaxYears .organizerInstigator < educationArt77BanMinYears .colludingLender ∧
    educationArt77BanMaxYears .organizerInstigator < educationArt77BanMinYears .directImpersonator := by
  decide

def educationArt77PatchedBanMinYears : AdmissionImpersonationRole → Nat
  | .directImpersonator  => 2
  | .colludingLender     => 1
  | .organizerInstigator => 2

theorem education_art77_patched_organizer_at_least_lender :
    educationArt77PatchedBanMinYears .colludingLender ≤
      educationArt77PatchedBanMinYears .organizerInstigator := by
  decide

/-- `691d587c7330`：《药品管理法》第 117 条零售小货值中药饮片轻重倒挂（单位：元）：
第 1 款一般劣药零售（影响安全性/有效性）：不足 1 万元按 1 万元计，处 10–20 倍罚款（上限 `20 * max 10000 v`）；
第 2 款中药饮片尚不影响安全性/有效性：定额 10 万–50 万元（上限 500,000 元）。 -/
def drugArt117Para1RetailCeilYuan (valueYuan : Nat) : Nat :=
  20 * max 10_000 valueYuan

def drugArt117Para2HerbalCeilYuan : Nat := 500_000

theorem drug_art117_retail_9000_inversion_witness :
    drugArt117Para1RetailCeilYuan 9_000 = 200_000 ∧
    drugArt117Para2HerbalCeilYuan = 500_000 ∧
    drugArt117Para1RetailCeilYuan 9_000 < drugArt117Para2HerbalCeilYuan := by
  decide

theorem drug_art117_retail_inversion_band (valueYuan : Nat) (hLt : valueYuan < 25_000) :
    drugArt117Para1RetailCeilYuan valueYuan < drugArt117Para2HerbalCeilYuan := by
  unfold drugArt117Para1RetailCeilYuan drugArt117Para2HerbalCeilYuan
  omega

def drugArt117Para2PatchedRetailCeilYuan (valueYuan : Nat) : Nat :=
  min 500_000 (drugArt117Para1RetailCeilYuan valueYuan)

theorem drug_art117_patched_no_retail_inversion (valueYuan : Nat) :
    drugArt117Para2PatchedRetailCeilYuan valueYuan ≤ drugArt117Para1RetailCeilYuan valueYuan := by
  unfold drugArt117Para2PatchedRetailCeilYuan
  omega

/-- `6fd77daaf6cb`：《律师法》第 59 条无证执业罚款为违法所得 1–5 倍，无定额兜底。 -/
def lawyerArt59FineMaxYuan (gainYuan : Nat) : Nat := 5 * gainYuan

theorem lawyer_art59_zero_gain_zero_fine :
    lawyerArt59FineMaxYuan 0 = 0 ∧ lawyerArt59FineMaxYuan 1 = 5 := by
  decide

/-- `0a685fb5f000`：《道路交通安全法》第 94 条第 2 款虚假检验罚款为所收检验费用 5–10 倍，零收费归零。 -/
def trafficArt94FineMinYuan (feeYuan : Nat) : Nat := 5 * feeYuan
def trafficArt94FineMaxYuan (feeYuan : Nat) : Nat := 10 * feeYuan

theorem traffic_art94_free_inspection_zero_fine :
    trafficArt94FineMinYuan 0 = 0 ∧ trafficArt94FineMaxYuan 0 = 0 := by
  decide

/-- `0ba52fae25ed` 与 `86b81548f8d1`：《测绘法》第 65 条：
(1) 无测绘资质保管利用单位泄露国家秘密时，第 1 款后段强制并处资质降级/吊证无执行对象且罚款上限 0 元，反低于前段未登记最高 20 万元；
(2) 第 2 款非法获取/提供涉密地理信息按违法所得 2 倍以下罚款，0 元归零且 `< 10 万元` 时上限低于第 1 款未登记 20 万元。 -/
def surveyingArt65CanExecuteQualPenalty (hasLicense : Bool) : Bool := hasLicense
def surveyingArt65NonRegistrationMaxYuan : Nat := 200_000
def surveyingArt65LeakFineMaxYuan : Nat := 0
def surveyingArt65Para2MaxYuan (gainYuan : Nat) : Nat := 2 * gainYuan

theorem surveying_art65_unlicensed_leak_unexecutable_and_inverted :
    surveyingArt65CanExecuteQualPenalty false = false ∧
    surveyingArt65LeakFineMaxYuan < surveyingArt65NonRegistrationMaxYuan := by
  decide

theorem surveying_art65_para2_zero_and_inversion_band (gainYuan : Nat) (hLt : gainYuan < 100_000) :
    surveyingArt65Para2MaxYuan 0 = 0 ∧
    surveyingArt65Para2MaxYuan gainYuan < surveyingArt65NonRegistrationMaxYuan := by
  unfold surveyingArt65Para2MaxYuan surveyingArt65NonRegistrationMaxYuan
  omega

/-- `ccd3a1757471`：《行政处罚法》第 66、72 条第 1 款第（一）项分期罚款部分逾期（总罚 10,000、逾期 1,000）按总额与按未缴额加处差 10 倍。 -/
def adminPenaltyArt72DailySurcharge (baseYuan : Nat) : Nat := baseYuan * 3 / 100

theorem adminPenalty_art72_installment_base_tenfold_divergence :
    adminPenaltyArt72DailySurcharge 10_000 = 300 ∧
    adminPenaltyArt72DailySurcharge 1_000 = 30 ∧
    adminPenaltyArt72DailySurcharge 10_000 = 10 * adminPenaltyArt72DailySurcharge 1_000 := by
  decide

/-! ## 二、期限倒挂、起算冲突与程序死锁（《出境入境管理法》《核安全法》《现役军官法》《行政处罚法》《行政许可法》《公务员法》《治安管理处罚法》《监狱法》） -/

/-- `8e4fe227e627`：《出境入境管理法》第 60 条拘留审查上限 60 日，但身份不明者自查清国籍身份之日起算。 -/
def exitEntryArt60OverdueLiteral (ascertainedAt : Option Nat) (now : Nat) : Prop :=
  ∃ k, ascertainedAt = some k ∧ now > k + 60

theorem exitEntry_art60_unidentified_defeats_60day_cap (now : Nat) :
    ¬ exitEntryArt60OverdueLiteral none now := by
  rintro ⟨k, h, _⟩
  cases h

theorem exitEntry_art60_delayed_ascertainment_exceeds_60days (k : Nat) (hPos : k > 0) :
    ¬ exitEntryArt60OverdueLiteral (some k) (k + 60) ∧ k + 60 > 60 := by
  refine ⟨?_, by omega⟩
  rintro ⟨k', hEq, hGt⟩
  injection hEq with hk
  omega

def exitEntryArt60OverduePatched (now : Nat) : Prop := now > 60

theorem exitEntry_art60_patched_enforces_absolute_cap :
    exitEntryArt60OverduePatched 90 := by
  unfold exitEntryArt60OverduePatched
  omega

/-- `863abda24d76`：《核安全法》第 27、28 条：运行许可证有效期等于设计寿期，延期申请须于届满前 5 年提出。
当设计寿期不足 5 年（如 3 年）时，申请截止时刻严格早于许可证生效时刻。 -/
def nuclearArt28RenewalDeadlineYear (startYear designLifeYears : Int) : Int :=
  startYear + designLifeYears - 5

theorem nuclear_art28_short_design_life_deadline_before_start (startYear designLifeYears : Int)
    (hShort : designLifeYears < 5) :
    nuclearArt28RenewalDeadlineYear startYear designLifeYears < startYear := by
  unfold nuclearArt28RenewalDeadlineYear
  omega

theorem nuclear_art28_3year_witness :
    nuclearArt28RenewalDeadlineYear 2025 3 = 2023 ∧
    nuclearArt28RenewalDeadlineYear 2025 3 < 2025 := by
  decide

/-- `25d30ddcc197`：《行政处罚法》第 72 条第 2 款（分期结束日起 3 个月申请强制执行）×
《行政强制法》第 53 条（须待 6 个月法定起诉期限届满后方可申请）：
只要分期结束月 `m < 3`（如第 1 个月结束），合法申请时间窗严格为空集！ -/
def adminPenaltyArt72EnforcementWindow (installmentEndMonth t : Nat) : Prop :=
  6 ≤ t ∧ t ≤ installmentEndMonth + 3

theorem adminPenalty_art72_enforcement_window_empty (installmentEndMonth : Nat)
    (hEarly : installmentEndMonth < 3) :
    ∀ t : Nat, ¬ adminPenaltyArt72EnforcementWindow installmentEndMonth t := by
  intro t h
  unfold adminPenaltyArt72EnforcementWindow at h
  omega

def adminPenaltyArt72PatchedWindow (installmentEndMonth t : Nat) : Prop :=
  max 6 installmentEndMonth ≤ t ∧ t ≤ max 6 installmentEndMonth + 3

theorem adminPenalty_art72_patched_window_always_nonempty (installmentEndMonth : Nat) :
    ∃ t : Nat, adminPenaltyArt72PatchedWindow installmentEndMonth t := by
  refine ⟨max 6 installmentEndMonth, ?_⟩
  unfold adminPenaltyArt72PatchedWindow
  omega

/-- `08ecbc089e16`：《行政处罚法》第 61 条 7 日送达完成期限与民事诉讼法公告送达 30 日视为送达冲突。 -/
theorem adminPenalty_art61_7day_vs_30day_public_notice_unsat (noticeStartDay : Nat) :
    ¬ (noticeStartDay + 30 ≤ 7) := by
  omega

/-- `e9757eca06f3`：《行政许可法》第 50 条延续许可申请须于届满前 30 日提出，有效期不足 30 日时截止日早于取得日。 -/
def licensingArt50RenewalDeadlineDay (grantDay validityDays : Int) : Int :=
  grantDay + validityDays - 30

theorem licensing_art50_short_permit_deadline_before_grant (grantDay validityDays : Int)
    (hShort : validityDays < 30) :
    licensingArt50RenewalDeadlineDay grantDay validityDays < grantDay := by
  unfold licensingArt50RenewalDeadlineDay
  omega

/-- `d6a92d77ef48`：《行政许可法》第 42、43 条下级用满 20 日初审期限时，若上级 20 日仍自下级受理日起算，上级剩余审查时间为 0 日。 -/
theorem licensing_art42_art43_zero_remaining_days_for_superior (lowerUsedDays : Nat)
    (hFull : lowerUsedDays = 20) :
    20 - lowerUsedDays = 0 ∧ ∀ superiorExtra : Nat, superiorExtra ≥ 1 → lowerUsedDays + superiorExtra > 20 := by
  exact ⟨by omega, fun _ _ => by omega⟩

/-- `46b636f05c16`：《公务员法》第 95、96 条：第 29 日申请复核且原机关超 30 日逾期未决（`decisionAt = none`），
第 60 日时直接申诉 30 日窗口已过期且复核后申诉入口因无决定未开启，双通道均锁死。 -/
def civilServantArt95DirectAppealOpen (now : Nat) : Prop := now ≤ 30
def civilServantArt95PostReviewAppealOpen (decisionAt : Option Nat) (now : Nat) : Prop :=
  ∃ d, decisionAt = some d ∧ d ≤ now ∧ now ≤ d + 15

theorem civilServant_art95_art96_overdue_review_locks_both_appeals (now : Nat) (hAfter : now > 30) :
    ¬ civilServantArt95DirectAppealOpen now ∧
    ¬ civilServantArt95PostReviewAppealOpen none now := by
  refine ⟨?_, ?_⟩
  · unfold civilServantArt95DirectAppealOpen; omega
  · rintro ⟨d, h, _, _⟩; cases h

/-- `b12b2180ca99`：《治安管理处罚法》第 105 条（无主扣押物满 180 日拍卖）与第 118 条（鉴定/听证期间不计入 90 日办案期）冲突。 -/
def securityArt118CaseDurationDays (baseDays appraisalDays hearingDays : Nat) : Nat :=
  baseDays + appraisalDays + hearingDays

def securityArt105AuctionDay : Nat := 180

theorem security_art105_art118_auction_before_case_close (appraisalDays hearingDays : Nat)
    (hOver : appraisalDays + hearingDays > 90) :
    securityArt118CaseDurationDays 90 appraisalDays hearingDays > securityArt105AuctionDay := by
  unfold securityArt118CaseDurationDays securityArt105AuctionDay
  omega

theorem security_art105_art118_witness_270_vs_180 :
    securityArt118CaseDurationDays 90 120 60 = 270 ∧
    securityArt118CaseDurationDays 90 120 60 > securityArt105AuctionDay := by
  decide

/-- `ccfc919e5a09`：《监狱法》第 31 条送监期自收件日起 30 日内，未羁押罪犯超 30 日追捕归案后送监必然迟于截止日。 -/
theorem prison_art31_fugitive_capture_after_30days_unsat (recvDay captureDay deliverDay : Nat)
    (hLate : captureDay > recvDay + 30) (hDeliver : deliverDay ≥ captureDay) :
    ¬ (deliverDay ≤ recvDay + 30) := by
  omega

/-- `77743d706c5e`：《现役军官法》（2000-12-28 公布）第 54 条误植原条例施行日 1989-01-01，形成 12 年溯及力冲突窗口。 -/
def officerLawArt54EffectiveYearLiteral : Nat := 1989
def officerLawPromulgationYear : Nat := 2000

theorem activeDutyOfficer_art54_1989_vs_2000_conflict (year : Nat)
    (hLo : 1989 ≤ year) (hHi : year < 2000) :
    (year ≥ officerLawArt54EffectiveYearLiteral) ∧ ¬ (year ≥ officerLawPromulgationYear) := by
  unfold officerLawArt54EffectiveYearLiteral officerLawPromulgationYear
  omega

/-- `745727cf2367`：《医师法》第 16 条第（二）项禁注期字面锚定“刑罚执行完毕不满二年”，刑罚执行期间本身未落入字面区间。 -/
def physicianArt16CriminalBarLiteral (sentenceEnd t : Nat) : Bool :=
  decide (sentenceEnd ≤ t ∧ t < sentenceEnd + 2)

theorem physician_art16_during_sentence_gap (sentenceEnd t : Nat) (hDuring : t < sentenceEnd) :
    physicianArt16CriminalBarLiteral sentenceEnd t = false ∧
    physicianArt16CriminalBarLiteral sentenceEnd sentenceEnd = true := by
  unfold physicianArt16CriminalBarLiteral
  simp only [decide_eq_false_iff_not, decide_eq_true_eq]
  omega

/-! ## 三、机构顶层空集、层级错配与区划缺失（《海警法》《食品安全法》《律师法》《中医药法》《枪支管理法》《行政复议法》《反恐怖主义法》） -/

/-- 《海警法》四级层级与顶层中国海警局无上一级海警机构（`69c52abac8a7`, `3d791888713d`）。 -/
inductive CoastGuardLevel where
  | station
  | municipal
  | provincial
  | chinaCoastGuard
  deriving DecidableEq, Repr

def parentCoastGuard : CoastGuardLevel → Option CoastGuardLevel
  | .station         => some .municipal
  | .municipal       => some .provincial
  | .provincial      => some .chinaCoastGuard
  | .chinaCoastGuard => none

/-- `69c52abac8a7`：《海警法》第 43 条指定居所监视居住须经上一级海警机构批准，中国海警局直接办案时无批准主体。 -/
theorem coastGuard_art43_national_apex_approval_empty :
    ∀ approver : CoastGuardLevel, parentCoastGuard .chinaCoastGuard ≠ some approver := by
  intro a h
  cases h

/-- `3d791888713d`：《海警法》第 76 条向上一级海警机构申请行政复议，对中国海警局本级行为无上一级海警机构。 -/
theorem coastGuard_art76_national_reconsideration_empty :
    parentCoastGuard .chinaCoastGuard = none := by
  rfl

/-- `19898b0ba66b`：《食品安全法》第 16 条要求向“上级人民政府卫生行政部门”报告，国务院卫生行政部门无上级。 -/
inductive HealthDeptLevel where
  | county
  | municipal
  | provincial
  | stateCouncilHealth
  deriving DecidableEq, Repr

def parentHealthDept : HealthDeptLevel → Option HealthDeptLevel
  | .county             => some .municipal
  | .municipal          => some .provincial
  | .provincial         => some .stateCouncilHealth
  | .stateCouncilHealth => none

theorem foodSafety_art16_state_council_no_superior_health_dept :
    ∀ sup : HealthDeptLevel, parentHealthDept .stateCouncilHealth ≠ some sup := by
  intro sup h
  cases h

/-- `e0970e02d781`：《律师法》第 11 条部级特殊准入（层级 2）× 第 12 条一律由省级撤销（层级 1 < 2）层级倒置。 -/
def justiceOrganRank : Bool → Nat
  | true  => 2  -- 国务院司法行政部门
  | false => 1  -- 省级司法行政部门

theorem lawyer_art11_art12_provincial_cannot_revoke_ministry_grant :
    justiceOrganRank false < justiceOrganRank true := by
  decide

/-- `0b92a912c319`（《中医药法》第 28 条）与 `3f285a6c8e9d`（《枪支管理法》第 9、10、30 条）：
直辖市与省直辖县级行政区不设“设区的市级人民政府”。 -/
inductive AdminDivisionType where
  | prefectureLevelCity
  | directMunicipality
  | provinciallyAdministeredCounty
  deriving DecidableEq, Repr

def hasPrefectureCityGov : AdminDivisionType → Bool
  | .prefectureLevelCity            => true
  | .directMunicipality             => false
  | .provinciallyAdministeredCounty => false

theorem tcm_art28_and_firearms_art30_prefecture_city_gap :
    hasPrefectureCityGov .directMunicipality = false ∧
    hasPrefectureCityGov .provinciallyAdministeredCounty = false := by
  decide

/-- `393593acde2f`：《行政复议法》第 19、30 条：原机关被撤销且无职权承继机关（`successor = none`）时无适格被申请人。 -/
def reconArt19Respondent (abolished : Bool) (orig : Nat) (successor : Option Nat) : Option Nat :=
  if abolished then successor else some orig

theorem recon_art19_art30_abolished_no_successor_unadmissible (orig : Nat) :
    reconArt19Respondent true orig none = none := by
  rfl

/-- `1799f24893d6`：《反恐怖主义法》第 7 条仅要求设区的市级以上必设领导机构，县级“根据需要”设立；
县级合法不设时，第 31 条报“本级”领导机构备案主体为空集。 -/
inductive CounterTerrorLevel where
  | provincial
  | municipal
  | county
  deriving DecidableEq, Repr

def counterTerrorArt7Valid (lvl : CounterTerrorLevel) (officeExists : Bool) : Bool :=
  match lvl with
  | .provincial => officeExists
  | .municipal  => officeExists
  | .county     => true

def counterTerrorArt31Target (lvl : CounterTerrorLevel) (officeExists : Bool) :
    Option CounterTerrorLevel :=
  if officeExists then some lvl else none

theorem counterTerror_art7_art31_county_office_absent_gap :
    counterTerrorArt7Valid .county false = true ∧
    counterTerrorArt31Target .county false = none := by
  decide

/-! ## 四、义务—罚则/后果错配、穷尽清单漏项与规范冲突 -/

/-- `dd4a0191ca6a`：《行政复议法》第 39 条第 1 款与第 41 条第（五）项：
第 41 条第（五）项仅列第 39 条第 1、2、4 项满 60 日终止，漏列第 3 项“申请人下落不明”。 -/
inductive ReconSuspensionGround where
  | item1Death
  | item2Incapacity
  | item3Missing
  | item4EntityTerminated
  deriving DecidableEq, Repr

def reconArt41Item5TerminatesLiteral (g : ReconSuspensionGround) (days : Nat) : Bool :=
  decide (days ≥ 60) &&
    match g with
    | .item1Death            => true
    | .item2Incapacity       => true
    | .item3Missing          => false
    | .item4EntityTerminated => true

theorem recon_art41_omits_item3_missing_for_all_days (days : Nat) :
    reconArt41Item5TerminatesLiteral .item3Missing days = false := by
  unfold reconArt41Item5TerminatesLiteral
  simp

def reconArt41Item5TerminatesPatched (_g : ReconSuspensionGround) (days : Nat) : Bool :=
  decide (days ≥ 60)

theorem recon_art41_patched_terminates_all_grounds (g : ReconSuspensionGround) (days : Nat)
    (hGe : days ≥ 60) :
    reconArt41Item5TerminatesPatched g days = true := by
  unfold reconArt41Item5TerminatesPatched
  simp [hGe]

/-- `12a372087964`：《行政复议法》第 65、67、72 条第 2 款无赔偿请求时的返还责令漏列“确认无效”。 -/
inductive ReconDecisionKind where
  | revoke
  | partialRevoke
  | modify
  | confirmVoid
  deriving DecidableEq, Repr

def reconArt72Para2OrdersRestitution : ReconDecisionKind → Bool
  | .revoke        => true
  | .partialRevoke => true
  | .modify        => true
  | .confirmVoid   => false

theorem recon_art72_omits_confirm_void_restitution :
    reconArt72Para2OrdersRestitution .confirmVoid = false := by
  rfl

/-- `eca9ced0b90d`：《核安全法》第 79、93 条：第 93 条将核设施营运单位限定为“申请或者持有许可证”，
从未申请且无证擅自建造运行者落于定义之外，规避第 79 条第（一）项。 -/
def nuclearArt93IsOperator (applied holding : Bool) : Bool := applied || holding
def nuclearArt79AppliesLiteral (applied holding : Bool) : Bool :=
  nuclearArt93IsOperator applied holding

theorem nuclear_art93_never_applied_unlicensed_escapes_art79 :
    nuclearArt93IsOperator false false = false ∧
    nuclearArt79AppliesLiteral false false = false := by
  decide

/-- `d5bd7d3c5737`：《现役军官法》第 43、45、47 条：排级军官服役 5 年（低于第 43 条最低 8 年）、未达最高年龄，
因受编制员额限制不能调整使用（第 47 条第 3 项，不在第 45 条 5 项封闭例外内），同时触发禁退与应退。 -/
inductive OfficerDischargeReason where
  | art45Disability
  | art45Incompetent
  | art45SeriousError
  | art45TransferCivilian
  | art45ForceRestructure
  | art47EstablishmentCap
  deriving DecidableEq, Repr

def officerArt45InException : OfficerDischargeReason → Bool
  | .art47EstablishmentCap => false
  | _                      => true

def officerArt45ForbidsRetire (servedYears minYears : Nat) (r : OfficerDischargeReason) : Bool :=
  decide (servedYears < minYears) && !officerArt45InException r

def officerArt47MandatesRetire (belowMaxAge : Bool) (r : OfficerDischargeReason) : Bool :=
  belowMaxAge && (r == .art47EstablishmentCap)

theorem activeDutyOfficer_art45_art47_direct_deontic_conflict :
    officerArt45ForbidsRetire 5 8 .art47EstablishmentCap = true ∧
    officerArt47MandatesRetire true .art47EstablishmentCap = true := by
  decide

/-- `fae10209690b` 与 `2ccd01cc0ed7`（第 53×54 条）及 `797cb5428794`（第 51×54 条）：
《预备役人员法》第 53 条前提为 `¬minMet ∨ ¬maxAgeMet`，第 54 条前提为 `minMet ∨ maxAgeMet`；
当且仅当 `minMet ≠ maxAgeMet` 时两条前提严格重叠！ -/
def reserveArt53Premise (minMet maxAgeMet : Bool) : Bool := (!minMet) || (!maxAgeMet)
def reserveArt54Premise (minMet maxAgeMet : Bool) : Bool := minMet || maxAgeMet

theorem reserve_art53_art54_premise_overlap_iff (minMet maxAgeMet : Bool) :
    (reserveArt53Premise minMet maxAgeMet = true ∧ reserveArt54Premise minMet maxAgeMet = true) ↔
      minMet ≠ maxAgeMet := by
  cases minMet <;> cases maxAgeMet <;> decide

/-- `797cb5428794`：未满最低年限但已达最高年龄（`minMet = false, maxAgeMet = true`），第 51 条禁止申请退出而第 54 条后款允许申请退出。 -/
def reserveArt51ForbidsApply (minMet : Bool) : Bool := !minMet
def reserveArt54Para2AllowsApply (minMet maxAgeMet : Bool) : Bool := minMet || maxAgeMet

theorem reserve_art51_art54_max_age_under_min_years_clash :
    reserveArt51ForbidsApply false = true ∧
    reserveArt54Para2AllowsApply false true = true := by
  decide

/-- `3a24049225a6`：《军事设施保护法》第 34、57 条：第 34 条禁止搭建民用设施，第 57 条罚则仅列拆除、移动。 -/
inductive BorderFacilityAct where
  | dismantle
  | move
  | buildCivilianFacility
  deriving DecidableEq, Repr

def militaryArt34Prohibits (_a : BorderFacilityAct) : Bool := true
def militaryArt57SanctionsLiteral : BorderFacilityAct → Bool
  | .dismantle             => true
  | .move                  => true
  | .buildCivilianFacility => false

theorem militaryFacilities_art34_art57_build_facility_gap :
    militaryArt34Prohibits .buildCivilianFacility = true ∧
    militaryArt57SanctionsLiteral .buildCivilianFacility = false := by
  decide

/-- `175a9fddfda9`：《文物保护法》第 70、71、90 条：禁止“从事经营”与“设立关联企业”，第 90 条仅罚前者。 -/
inductive RelicProhibitedAct where
  | operateCrossBusiness
  | establishAffiliatedEnterprise
  deriving DecidableEq, Repr

def relicArt70Art71Prohibits (_a : RelicProhibitedAct) : Bool := true
def relicArt90SanctionsLiteral : RelicProhibitedAct → Bool
  | .operateCrossBusiness          => true
  | .establishAffiliatedEnterprise => false

theorem culturalRelics_art70_art90_establish_sanction_gap :
    relicArt70Art71Prohibits .establishAffiliatedEnterprise = true ∧
    relicArt90SanctionsLiteral .establishAffiliatedEnterprise = false := by
  decide

/-- `c699079bf8c2`：《文物保护法》第 74、93 条：第 74 条要求购买、销售、拍卖均作记录，第 93 条第（九）项仅罚销售、拍卖。 -/
inductive RelicRecordActivity where
  | purchase
  | sale
  | auction
  deriving DecidableEq, Repr

def relicArt74RequiresRecord (_a : RelicRecordActivity) : Bool := true
def relicArt93Item9SanctionsLiteral : RelicRecordActivity → Bool
  | .purchase => false
  | .sale     => true
  | .auction  => true

theorem culturalRelics_art74_art93_purchase_record_gap :
    relicArt74RequiresRecord .purchase = true ∧
    relicArt93Item9SanctionsLiteral .purchase = false := by
  decide

/-- `9fa704318b40`：《档案法》第 48、49 条：非公职人员/无单位个人实施第 48 条第 6–10 项违法行为时，
既不适用第 48 条公职处分，又不在第 49 条第 1–5 项罚款范围内。 -/
def archivesArt48DisciplineApplicable (isPublicOfficial : Bool) : Bool := isPublicOfficial
def archivesArt49FineApplicable (itemNo : Nat) : Bool := decide (1 ≤ itemNo ∧ itemNo ≤ 5)

theorem archives_art48_art49_items6to10_non_official_sanction_gap (itemNo : Nat)
    (hLo : 6 ≤ itemNo) (hHi : itemNo ≤ 10) :
    archivesArt48DisciplineApplicable false = false ∧
    archivesArt49FineApplicable itemNo = false := by
  refine ⟨rfl, ?_⟩
  unfold archivesArt49FineApplicable
  simp only [decide_eq_false_iff_not]
  omega

/-- `29edd307e42e`：《精神卫生法》第 30、35、44 条：依第 30 条第 2 款第（二）项住院者经第 44 条第 5 款评估
“不需要继续住院”时，仅规定通知，无第 44 条第 2 款或第 35 条强制出院后果。 -/
inductive MentalHealthAdmissionBasis where
  | art30Item1SelfHarm
  | art30Item2HarmOthers
  deriving DecidableEq, Repr

def mentalHealthArt44Para2CanDemandDischarge : MentalHealthAdmissionBasis → Bool
  | .art30Item1SelfHarm => true
  | .art30Item2HarmOthers => false

def mentalHealthArt44Para5MandatesDischarge : Bool := false

theorem mentalHealth_art44_para5_item2_discharge_gap :
    mentalHealthArt44Para2CanDemandDischarge .art30Item2HarmOthers = false ∧
    mentalHealthArt44Para5MandatesDischarge = false := by
  decide

/-- `07df4dd3fec5`：《预备役人员法》第 37、61 条：第 37 条优先运送义务覆盖单位和个人，第 61 条罚则仅限单位。 -/
inductive TransportProvider where
  | unitOrg
  | individualOperator
  deriving DecidableEq, Repr

def reserveArt37DutyCovers (_p : TransportProvider) : Bool := true
def reserveArt61SanctionCoversLiteral : TransportProvider → Bool
  | .unitOrg            => true
  | .individualOperator => false

theorem reserve_art37_art61_individual_transport_sanction_gap :
    reserveArt37DutyCovers .individualOperator = true ∧
    reserveArt61SanctionCoversLiteral .individualOperator = false := by
  decide

/-- `aecd00f51c54`：《食品安全法》第 97 条：中文标签义务覆盖预包装食品与食品添加剂，末句“不得进口”仅列预包装食品。 -/
inductive ImportedFoodItem where
  | prepackagedFood
  | foodAdditive
  deriving DecidableEq, Repr

def foodSafetyArt97RequiresChineseLabel (_x : ImportedFoodItem) : Bool := true
def foodSafetyArt97ImportBanLiteral : ImportedFoodItem → Bool
  | .prepackagedFood => true
  | .foodAdditive    => false

theorem foodSafety_art97_food_additive_import_ban_gap :
    foodSafetyArt97RequiresChineseLabel .foodAdditive = true ∧
    foodSafetyArt97ImportBanLiteral .foodAdditive = false := by
  decide

/-- `f3fe33b5bcfd`：《食品安全法》第 103、104、128 条：报告义务覆盖事故单位和接收治疗单位，第 128 条处罚仅限事故单位。 -/
inductive FoodAccidentReporter where
  | accidentUnit
  | receivingHospital
  deriving DecidableEq, Repr

def foodSafetyArt103ReportDuty (_r : FoodAccidentReporter) : Bool := true
def foodSafetyArt128SanctionLiteral : FoodAccidentReporter → Bool
  | .accidentUnit      => true
  | .receivingHospital => false

theorem foodSafety_art103_art128_hospital_report_sanction_gap :
    foodSafetyArt103ReportDuty .receivingHospital = true ∧
    foodSafetyArt128SanctionLiteral .receivingHospital = false := by
  decide

/-- `18416ab3b6d0`：《食品安全法》第 81、82 条：第 81 条覆盖全部婴幼儿配方食品，第 82 条仅列乳粉与液态乳，漏列其他形态（如配方谷粉）。 -/
inductive InfantFormulaForm where
  | powder
  | liquidMilk
  | cerealOrOther
  deriving DecidableEq, Repr

def foodSafetyArt81RequiresFiling (_f : InfantFormulaForm) : Bool := true
def foodSafetyArt82LocksFormulaLiteral : InfantFormulaForm → Bool
  | .powder        => true
  | .liquidMilk    => true
  | .cerealOrOther => false

theorem foodSafety_art81_art82_other_infant_formula_gap :
    foodSafetyArt81RequiresFiling .cerealOrOther = true ∧
    foodSafetyArt82LocksFormulaLiteral .cerealOrOther = false := by
  decide

/-- `3633d3080395`：《体育法》第 97、98 条：裁决被第 98 条撤销后，第 97 条字面未设“被撤销除外”，仍排斥再仲裁与起诉。 -/
def sportsArt97BarsForumLiteral (awardMade : Bool) : Bool := awardMade
def sportsArt97BarsForumPatched (awardMade awardVacated : Bool) : Bool :=
  awardMade && !awardVacated

theorem sports_art97_art98_vacated_award_still_barred_literally :
    sportsArt97BarsForumLiteral true = true ∧
    sportsArt97BarsForumPatched true true = false := by
  decide

/-- `4ad788346184`：《律师法》第 42 条（“本人或者其近亲属”）与第 51 条第（三）项（“本人及其近亲属”）联结词差异。 -/
def lawyerArt42ConflictProhibited (selfConflict relativeConflict : Bool) : Bool :=
  selfConflict || relativeConflict

def lawyerArt51Item3SanctionLiteral (selfConflict relativeConflict : Bool) : Bool :=
  selfConflict && relativeConflict

theorem lawyer_art42_art51_or_vs_and_gap :
    (lawyerArt42ConflictProhibited true false = true ∧
      lawyerArt51Item3SanctionLiteral true false = false) ∧
    (lawyerArt42ConflictProhibited false true = true ∧
      lawyerArt51Item3SanctionLiteral false true = false) := by
  decide

/-- `bac8945dd692`：《律师法》第 44 条第 1 款禁令仅限曾任法官/检察官的律师，第 51 条第（四）项字面扩大至全体法院/检察院离任人员。 -/
inductive FormerJudicialRole where
  | judgeOrProsecutor
  | courtClerkOrAdmin
  deriving DecidableEq, Repr

def lawyerArt44Para1Prohibits : FormerJudicialRole → Bool
  | .judgeOrProsecutor => true
  | .courtClerkOrAdmin => false

def lawyerArt51Item4SanctionsLiteral (_r : FormerJudicialRole) : Bool := true

theorem lawyer_art44_art51_sanction_broader_than_prohibition :
    lawyerArt44Para1Prohibits .courtClerkOrAdmin = false ∧
    lawyerArt51Item4SanctionsLiteral .courtClerkOrAdmin = true := by
  decide

/-- `705bc1f4291e`：《行政处罚法》第 33 条（“可以不予处罚”，允许裁量处罚或不罚）与第 57 条第（二）项（强制“不予处罚”）模态冲突。 -/
inductive AdminPenaltyChoice where
  | imposePenalty
  | noPenalty
  deriving DecidableEq, Repr

def adminPenaltyArt33Permits : AdminPenaltyChoice → Bool
  | .imposePenalty => true
  | .noPenalty     => true

def adminPenaltyArt57Item2PermitsLiteral : AdminPenaltyChoice → Bool
  | .imposePenalty => false
  | .noPenalty     => true

theorem adminPenalty_art33_art57_discretion_vs_mandate_clash :
    ∃ c : AdminPenaltyChoice,
      adminPenaltyArt33Permits c = true ∧ adminPenaltyArt57Item2PermitsLiteral c = false :=
  ⟨.imposePenalty, rfl, rfl⟩

/-- `f35c16872c8b`：《公务员法》第 84 条禁止扣减或拖欠工资，第 95 条第（七）项申诉范围仅列确定/扣减，遗漏拖欠。 -/
inductive SalaryViolation where
  | misdetermine
  | deduct
  | delayPayment
  deriving DecidableEq, Repr

def civilServantArt84Prohibits : SalaryViolation → Bool
  | .misdetermine => true
  | .deduct       => true
  | .delayPayment => true

def civilServantArt95Item7CoversLiteral : SalaryViolation → Bool
  | .misdetermine => true
  | .deduct       => true
  | .delayPayment => false

theorem civilServant_art84_art95_salary_delay_appeal_gap :
    civilServantArt84Prohibits .delayPayment = true ∧
    civilServantArt95Item7CoversLiteral .delayPayment = false := by
  decide

/-- `eca0a7ae4cb5`：《核安全法》第 66 条并列“征求意见 + 适当形式反馈”，第 77 条第（五）项仅罚“未征求意见”。 -/
def nuclearArt66Compliant (solicited gaveFeedback : Bool) : Bool := solicited && gaveFeedback
def nuclearArt77Item5PenalizesLiteral (solicited : Bool) : Bool := !solicited

theorem nuclear_art66_art77_no_feedback_unsanctioned :
    nuclearArt66Compliant true false = false ∧
    nuclearArt77Item5PenalizesLiteral true = false := by
  decide

/-- `97f03b48ff68`：《保守国家秘密法》第 20 条并列保密期限/解密时间/解密条件，第 24 条自行解密仅覆盖保密期限已满。 -/
inductive DeclassificationMode where
  | fixedDuration
  | specificDate
  | triggerCondition
  deriving DecidableEq, Repr

def secretsArt20Permits (_m : DeclassificationMode) : Bool := true
def secretsArt24AutoDeclassifiesLiteral : DeclassificationMode → Bool
  | .fixedDuration    => true
  | .specificDate     => false
  | .triggerCondition => false

theorem secrets_art20_art24_date_and_condition_gap :
    secretsArt24AutoDeclassifiesLiteral .specificDate = false ∧
    secretsArt24AutoDeclassifiesLiteral .triggerCondition = false := by
  decide

/-- `3a5474962fa5`：《防震减灾法》第 29 条地震预报发布权限遗漏“跨省短期/临震预报”。 -/
inductive ForecastScope where
  | singleProvince
  | crossProvinceOrNational
  deriving DecidableEq, Repr

inductive ForecastHorizon where
  | longOrMedium
  | shortOrImminent
  deriving DecidableEq, Repr

def earthquakeArt29PublisherLiteral (s : ForecastScope) (h : ForecastHorizon) : Option Bool :=
  match s, h with
  | .crossProvinceOrNational, .longOrMedium    => some true   -- 国务院
  | .singleProvince, _                         => some false  -- 省级人民政府
  | .crossProvinceOrNational, .shortOrImminent => none

theorem earthquake_art29_cross_province_short_term_no_publisher :
    earthquakeArt29PublisherLiteral .crossProvinceOrNational .shortOrImminent = none := by
  rfl

/-- `f9707215fa27`：《人民警察警衔条例》第 19、22 条警衔去向穷尽清单遗漏“辞退”。 -/
inductive PoliceSeparationKind where
  | retire
  | transferOut
  | resignOrQuit
  | expel
  | dismiss
  deriving DecidableEq, Repr

def policeRankArt19Art22CoversLiteral : PoliceSeparationKind → Bool
  | .retire       => true
  | .transferOut  => true
  | .resignOrQuit => true
  | .expel        => true
  | .dismiss      => false

theorem policeRank_art19_art22_omits_dismissal :
    policeRankArt19Art22CoversLiteral .dismiss = false := by
  rfl

/-- `8c2a4f921ed1`：《消防法》第 46、49 条：免收费义务覆盖火灾与非火灾应急救援，政府损耗补偿仅限扑救外单位火灾。 -/
inductive FireBrigadeMission where
  | externalFire
  | nonFireEmergencyRescue
  deriving DecidableEq, Repr

def fireArt49FreeOfCharge (_m : FireBrigadeMission) : Bool := true
def fireArt49CompensatedLiteral : FireBrigadeMission → Bool
  | .externalFire           => true
  | .nonFireEmergencyRescue => false

theorem fireLaw_art46_art49_non_fire_rescue_compensation_gap :
    fireArt49FreeOfCharge .nonFireEmergencyRescue = true ∧
    fireArt49CompensatedLiteral .nonFireEmergencyRescue = false := by
  decide

/-- `1d59a067e0c5`：《基本医疗卫生与健康促进法》第 99 条第 2 款将“吊销医疗机构执业许可证”统一配置为
伪造、变造、买卖、出租、出借五类行为的唯一加重档，但无证伪造者并不持有合法许可证，加重后果无适用对象。 -/
inductive HealthLicenseOffense where
  | forge
  | alter
  | trade
  | lease
  | lend
  deriving DecidableEq, Repr

def healthArt99RequiresRevocation (_off : HealthLicenseOffense) (severe : Bool) : Bool := severe
def healthArt99RevocationExecutable (licenseId : Option Nat) : Bool := licenseId.isSome

theorem healthLaw_art99_forger_without_license_cannot_revoke :
    healthArt99RequiresRevocation .forge true = true ∧
    healthArt99RevocationExecutable none = false := by
  decide

/-- `e1e5408d945b`：《职业教育法》第 55 条允许省级仅制定公用经费标准，致民办学校“参照生均经费标准”来源落空。 -/
def vocEdArt55ProvinceValid (hasPerStudent hasPublicOperating : Bool) : Bool :=
  hasPerStudent || hasPublicOperating

def vocEdArt55PrivateReferenceAvailable (hasPerStudent : Bool) : Bool := hasPerStudent

theorem vocEd_art55_public_only_standard_leaves_private_reference_empty :
    vocEdArt55ProvinceValid false true = true ∧
    vocEdArt55PrivateReferenceAvailable false = false := by
  decide

/-! ## 五、历史制度废止与跨法失效引用（《人民警察法》第 2、18 条；《户口登记条例》第 4 条；《精神卫生法》第 83 条） -/

/-- `b1f6c33e8fca`：《人民警察法》第 2、18 条仍列 2013 年 12 月 28 日已废止的劳动教养管理机关人民警察。 -/
inductive PoliceBranchArt2 where
  | publicSecurity
  | stateSecurity
  | prison
  | rtlAdminAbolished2013
  | judicialPolice
  deriving DecidableEq, Repr

def policeBranchExistsAfter2013 : PoliceBranchArt2 → Bool
  | .rtlAdminAbolished2013 => false
  | _                      => true

theorem policeLaw_art2_art18_lists_abolished_rtl_branch :
    policeBranchExistsAfter2013 .rtlAdminAbolished2013 = false := by
  rfl

/-- `d60755110c4a`：《户口登记条例》第 4 条限定农村按合作社发户口簿且“合作社以外的户口不发给户口簿”，合作社废止后发放落空。 -/
def hukouArt4IssuesBookletLiteral (isUrban inRuralCooperative : Bool) : Bool :=
  isUrban || inRuralCooperative

theorem hukou_art4_post_cooperative_rural_household_denied_booklet :
    hukouArt4IssuesBookletLiteral false false = false := by
  rfl

def hukouArt4IssuesBookletPatched (_isUrban _inRuralCooperative : Bool) : Bool := true

theorem hukou_art4_patched_covers_all_households (u c : Bool) :
    hukouArt4IssuesBookletPatched u c = true := by
  rfl

/-- `99b360c24e69`：《精神卫生法》第 83 条监护人定义仍指向 2021 年 1 月 1 日已废止的《民法通则》。 -/
inductive GuardianStatuteRef where
  | gpcl1986Repealed2021
  | civilCode2020Effective
  deriving DecidableEq, Repr

def guardianStatuteEffective : GuardianStatuteRef → Bool
  | .gpcl1986Repealed2021  => false
  | .civilCode2020Effective => true

theorem mentalHealth_art83_stale_gpcl_guardian_ref :
    guardianStatuteEffective .gpcl1986Repealed2021 = false ∧
    guardianStatuteEffective .civilCode2020Effective = true := by
  decide

end CnLaw.Findings.NationalAudit.Administrative
