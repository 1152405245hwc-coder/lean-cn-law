/-!
# 国务院 584 部现行行政法规 M3.4 Z3 数值、罚则与期限全网体检：纯 Lean 4.36.0 形式化证明

本模块对面向全国现行有效 **584 部国务院行政法规**（`22,155` 条编号条文、`33,156` 款，另含 `22` 部无条号全文
`2,379` 行，锚定司法部国家行政法规库对账锁文件 `corpus/catalog/admin_regulations_lock.json` 与官方逐字镜像
`lexifina/china-law@8cfb75cfc5`）开展全网确定性 Z3 自动求解（`scripts/admin_regs_z3_sweep.py`）所检出的
全部核心规范缺陷与诚实阴性对照，给出纯 Lean 4.36.0 形式化模型、精确反例见证、全称区间刻画与单调/无冲突修法补丁证明：

1. **Class A · 罚则阈值上限与下限倒挂（11 处）**：
   - 《互联网信息服务管理办法》（2025-01-20）第 19 条 & 《电信条例》（2016-02-06）第 69 条（5 万元分界上限由 100 万元骤降至 25 万元）；
   - 《电信条例》第 67、68、70 条（1 万元分界上限由 10 万元骤降至 5 万元 / 3 万元）；
   - 《两用物项出口管制条例》（2024-12-01）第 42 条（50 万元分界上限由 300 万元降至 250 万元）；
   - 《统计法实施条例》（2017-08-01）第 54 条（50 万元分界上限由 200 万元降至 150 万元）；
   - 《证券公司监督管理条例》（2014-07-29）第 84、86、87 条（3 万元 / 10 万元分界上限由 30 万→15 万、60 万→50 万）；
   - **【纯下限倒挂】**《道路运输条例》（2026-03-20）第 74 条第 1 款（1 万元分界最低罚款由 3 万元骤降至 2 万元，`[1 万, 1.5 万)` 下限倒挂）；
2. **Class A · 较重情节与零基数兜底全区间倒挂（39 处，覆盖 12 个监管领域）**：
   - 《麻醉药品和精神药品管理条例》（2025-01-20）第 82 条（一般档 `[5 万, 10 万]` vs 情节严重 `[2x, 5x]` 全区间倒挂）与第 81 条（零所得 `[2 万, 5 万]` vs 正所得 `[2x, 5x]`）；
   - 《消费者权益保护法实施条例》（2024-07-01）第 50 条第 1、2 款（30 万→5 元、50 万→10 元）；
   - 《殡葬管理条例》（2026-03-30）第 68 条 & 《价格违法行为行政处罚规定》（2010-12-04）第 4–10 条；
   - 《血液制品管理条例》第 34、37、39 条、《人民币管理条例》第 39、40、43 条、《博物馆条例》第 39、40 条、
     《水生/陆生野生动物保护实施条例》第 26/32 条、《世界博览会标志保护条例》第 11 条、《特殊标志管理条例》第 16 条、
     《金融违法行为处罚办法》（1999-02-22）第 7–28 条（15 处）；
3. **Class C · 严格不等号边界真空与含本数边界重叠（10 处）**：
   - 严格真空：《危险废物经营许可证管理办法》第 23 条（10 万元真空）、《道路运输条例》（2026-03-20）第 63 条第（一）（二）（三）项（1 万/2 万元真空）、
     《飞行基本规则》第 72 条（水平能见度恰好 8 公里飞行指挥真空）；
   - 实质重叠：《地质灾害防治条例》（2004-03-01）第 4 条遗漏“以下不包括本数”致四级地质灾害全部 6 个临界点（死亡 3/10/30 人、损失 100/500/1000 万元）重叠、
     《公共文化体育设施条例》第 31 条（5,000 元三维度冲突）、《著作权法实施条例》第 36 条 & 《信息网络传播权保护条例》第 18/19 条（5 万元上限连续但下限 5 万 vs 0 元冲突）；
4. **Class D · 跨层级 15 日行政复议与直接起诉期限冲突（35 处）**：
   - 20 部现行行政法规 21 处 15 日复议期 vs 《行政复议法》（2023 修订）第 20 条（法律位阶保留 + 60 日底线，第 16–60 日 45 日冲突窗口）；
   - 14 部现行行政法规 14 处 15 日直接起诉期 vs 《行政诉讼法》（2017 修正）第 46 条（法律位阶保留 + 6 个月底线，第 16–180 日冲突窗口；兼证第 45 条复议后 15 日不冲突）；
5. **Class B 诚实阴性对照与反假阳性守门证明**：
   - 构造性证明《上海航运交易所管理规定》第 6 条、《医疗事故处理条例》第 25 条、《人体器官捐献和移植条例》第 18 条离散席位/比例规则在自然数域可满足；
   - 全称证明《人类遗传资源管理条例》（2024-05-01）第 36/41/42 条单调不降，以及 1955 年《退职退休工作年限暂行规定》第九条“六个月和不满六个月”无边界真空。

全部证明严格零 `sorry`、零 `admit`、零 `native_decide`、零全局 `maxRecDepth` 放宽、零自定义 `axiom`，
仅依赖标准逻辑公理 `{propext, Classical.choice, Quot.sound}`。
-/

namespace CnLaw.Findings.AdminRegsZ3Discoveries

/-! ## 一、通用精确数值罚则模型（单位：分，`1 元 = 100 分`） -/

/-- 分段定额转倍数罚则上限模型：`x < thresholdFen` 适用定额上限 `fixCapFen`，
`x ≥ thresholdFen` 适用比例上限 `multHi * x`。 -/
def thresholdCapFineFen (thresholdFen fixCapFen multHi baseFen : Nat) : Nat :=
  if baseFen < thresholdFen then fixCapFen else multHi * baseFen

/-- 零基数兜底罚则区间模型：`x = 0` 适用定额区间 `(fixLoFen, fixHiFen)`，
`x > 0` 适用比例区间 `(multLo * x, multHi * x)`。 -/
def zeroFallbackRangeFen (fixLoFen fixHiFen multLo multHi baseFen : Nat) : Nat × Nat :=
  if baseFen = 0 then (fixLoFen, fixHiFen) else (multLo * baseFen, multHi * baseFen)

/-- 单调保底上限补丁：`max fixCapFen (multHi * baseFen)`。 -/
def patchedCapFineFen (fixCapFen multHi baseFen : Nat) : Nat :=
  max fixCapFen (multHi * baseFen)

/-- 通用保底上限补丁全局单调不降定理。 -/
theorem patchedCapFineFen_monotone (fixCapFen multHi x1 x2 : Nat) (h : x1 ≤ x2) :
    patchedCapFineFen fixCapFen multHi x1 ≤ patchedCapFineFen fixCapFen multHi x2 := by
  unfold patchedCapFineFen
  have hm : multHi * x1 ≤ multHi * x2 := Nat.mul_le_mul_left multHi h
  omega

/-- 通用零基数兜底保底区间补丁：`x` 取 `(max fixLo (multLo * x), max fixHi (multHi * x))`。 -/
def patchedZeroFallbackRangeFen (fixLoFen fixHiFen multLo multHi baseFen : Nat) : Nat × Nat :=
  (max fixLoFen (multLo * baseFen), max fixHiFen (multHi * baseFen))

theorem patchedZeroFallbackRangeFen_monotone (fixLo fixHi mLo mHi x1 x2 : Nat)
    (hRange : fixLo ≤ fixHi) (hMult : mLo ≤ mHi) (h : x1 ≤ x2) :
    (patchedZeroFallbackRangeFen fixLo fixHi mLo mHi x1).1 ≤
      (patchedZeroFallbackRangeFen fixLo fixHi mLo mHi x2).1 ∧
    (patchedZeroFallbackRangeFen fixLo fixHi mLo mHi x1).2 ≤
      (patchedZeroFallbackRangeFen fixLo fixHi mLo mHi x2).2 ∧
    (patchedZeroFallbackRangeFen fixLo fixHi mLo mHi x1).1 ≤
      (patchedZeroFallbackRangeFen fixLo fixHi mLo mHi x1).2 := by
  unfold patchedZeroFallbackRangeFen
  have h1 : mLo * x1 ≤ mLo * x2 := Nat.mul_le_mul_left mLo h
  have h2 : mHi * x1 ≤ mHi * x2 := Nat.mul_le_mul_left mHi h
  have h3 : mLo * x1 ≤ mHi * x1 := Nat.mul_le_mul_right x1 hMult
  omega

/-! ## 二、Class A 阈值上限倒挂：数字电信、出口管制、统计与证券监管 -/

/-- 《互联网信息服务管理办法》（2025-01-20）第 19 条第 1 款 & 《电信条例》（2016-02-06）第 69 条第 1 款：
违法所得不足 5 万元上限 100 万元，刚满 5 万元按 5 倍计罚上限暴跌至 25 万元（直降 75 万元，为原上限 1/4）。 -/
def internetInfoArt19MaxFineFen (gainFen : Nat) : Nat :=
  thresholdCapFineFen 5_000_000 100_000_000 5 gainFen

theorem internetInfo_art19_telecom_art69_ceiling_inversion :
    internetInfoArt19MaxFineFen 4_999_900 = 100_000_000 ∧
    internetInfoArt19MaxFineFen 5_000_000 = 25_000_000 ∧
    internetInfoArt19MaxFineFen 5_000_000 * 4 = internetInfoArt19MaxFineFen 4_999_900 := by
  decide

theorem internetInfo_art19_telecom_art69_inversion_band (gainFen : Nat)
    (hLo : 5_000_000 ≤ gainFen) (hHi : gainFen < 20_000_000) :
    internetInfoArt19MaxFineFen gainFen < internetInfoArt19MaxFineFen 0 := by
  unfold internetInfoArt19MaxFineFen thresholdCapFineFen
  have hnot : ¬ gainFen < 5_000_000 := by omega
  simp [hnot]
  omega

def internetInfoArt19PatchedMaxFineFen (gainFen : Nat) : Nat :=
  thresholdCapFineFen 20_000_000 100_000_000 5 gainFen

theorem internetInfo_art19_telecom_art69_patch_monotone (g1 g2 : Nat) (h : g1 ≤ g2) :
    internetInfoArt19PatchedMaxFineFen g1 ≤ internetInfoArt19PatchedMaxFineFen g2 := by
  unfold internetInfoArt19PatchedMaxFineFen thresholdCapFineFen
  split <;> split <;> omega

/-- 《电信条例》（2016-02-06）第 67 条第 1 款、第 68 条第 1 款：
违法所得不足 1 万元上限 10 万元，刚满 1 万元按 5 倍计罚上限腰斩至 5 万元（`[1 万, 2 万)` 倒挂）。 -/
def telecomArt67MaxFineFen (gainFen : Nat) : Nat :=
  thresholdCapFineFen 1_000_000 10_000_000 5 gainFen

theorem telecom_art67_art68_ceiling_inversion :
    telecomArt67MaxFineFen 999_900 = 10_000_000 ∧
    telecomArt67MaxFineFen 1_000_000 = 5_000_000 ∧
    telecomArt67MaxFineFen 1_000_000 * 2 = telecomArt67MaxFineFen 999_900 := by
  decide

theorem telecom_art67_art68_inversion_band (gainFen : Nat)
    (hLo : 1_000_000 ≤ gainFen) (hHi : gainFen < 2_000_000) :
    telecomArt67MaxFineFen gainFen < telecomArt67MaxFineFen 0 := by
  unfold telecomArt67MaxFineFen thresholdCapFineFen
  have hnot : ¬ gainFen < 1_000_000 := by omega
  simp [hnot]
  omega

/-- 《电信条例》（2016-02-06）第 70 条第 1 款：
违法所得不足 1 万元上限 10 万元，刚满 1 万元按 3 倍计罚上限骤降至 3 万元（倒挂 7 万元）。 -/
def telecomArt70MaxFineFen (gainFen : Nat) : Nat :=
  thresholdCapFineFen 1_000_000 10_000_000 3 gainFen

theorem telecom_art70_ceiling_inversion :
    telecomArt70MaxFineFen 999_900 = 10_000_000 ∧
    telecomArt70MaxFineFen 1_000_000 = 3_000_000 ∧
    telecomArt70MaxFineFen 1_000_000 + 7_000_000 = telecomArt70MaxFineFen 999_900 := by
  decide

theorem telecom_art70_inversion_band (gainFen : Nat)
    (hLo : 1_000_000 ≤ gainFen) (hHi : 3 * gainFen < 10_000_000) :
    telecomArt70MaxFineFen gainFen < telecomArt70MaxFineFen 0 := by
  unfold telecomArt70MaxFineFen thresholdCapFineFen
  have hnot : ¬ gainFen < 1_000_000 := by omega
  simp [hnot]
  omega

/-- 《两用物项出口管制条例》（2024-12-01）第 42 条第 1 款：
违法经营额不足 50 万元上限 300 万元，刚满 50 万元按 5 倍计罚上限直降 50 万元至 250 万元（`[50 万, 60 万)` 倒挂）。 -/
def dualUseExportArt42MaxFineFen (turnoverFen : Nat) : Nat :=
  thresholdCapFineFen 50_000_000 300_000_000 5 turnoverFen

theorem dualUseExport_art42_ceiling_inversion :
    dualUseExportArt42MaxFineFen 49_999_900 = 300_000_000 ∧
    dualUseExportArt42MaxFineFen 50_000_000 = 250_000_000 ∧
    dualUseExportArt42MaxFineFen 50_000_000 + 50_000_000 = dualUseExportArt42MaxFineFen 49_999_900 := by
  decide

theorem dualUseExport_art42_inversion_band (turnoverFen : Nat)
    (hLo : 50_000_000 ≤ turnoverFen) (hHi : turnoverFen < 60_000_000) :
    dualUseExportArt42MaxFineFen turnoverFen < dualUseExportArt42MaxFineFen 0 := by
  unfold dualUseExportArt42MaxFineFen thresholdCapFineFen
  have hnot : ¬ turnoverFen < 50_000_000 := by omega
  simp [hnot]
  omega

def dualUseExportArt42PatchedMaxFineFen (turnoverFen : Nat) : Nat :=
  thresholdCapFineFen 60_000_000 300_000_000 5 turnoverFen

theorem dualUseExport_art42_patch_monotone (t1 t2 : Nat) (h : t1 ≤ t2) :
    dualUseExportArt42PatchedMaxFineFen t1 ≤ dualUseExportArt42PatchedMaxFineFen t2 := by
  unfold dualUseExportArt42PatchedMaxFineFen thresholdCapFineFen
  split <;> split <;> omega

/-- 《统计法实施条例》（2017-08-01）第 54 条第 1 款：
涉外统计调查违法所得不足 50 万元上限 200 万元，刚满 50 万元按 3 倍计罚上限骤降至 150 万元（`[50 万, 200/3 万)` 倒挂）。 -/
def statisticsRegArt54MaxFineFen (gainFen : Nat) : Nat :=
  thresholdCapFineFen 50_000_000 200_000_000 3 gainFen

theorem statisticsReg_art54_ceiling_inversion :
    statisticsRegArt54MaxFineFen 49_999_900 = 200_000_000 ∧
    statisticsRegArt54MaxFineFen 50_000_000 = 150_000_000 ∧
    statisticsRegArt54MaxFineFen 50_000_000 + 50_000_000 = statisticsRegArt54MaxFineFen 49_999_900 := by
  decide

theorem statisticsReg_art54_inversion_band (gainFen : Nat)
    (hLo : 50_000_000 ≤ gainFen) (hHi : 3 * gainFen < 200_000_000) :
    statisticsRegArt54MaxFineFen gainFen < statisticsRegArt54MaxFineFen 0 := by
  unfold statisticsRegArt54MaxFineFen thresholdCapFineFen
  have hnot : ¬ gainFen < 50_000_000 := by omega
  simp [hnot]
  omega

/-- 《证券公司监督管理条例》（2014-07-29）第 84 条：3 万元临界点上限腰斩（30 万 → 15 万，`[3 万, 6 万)` 倒挂）。 -/
def securitiesFirmArt84MaxFineFen (gainFen : Nat) : Nat :=
  thresholdCapFineFen 3_000_000 30_000_000 5 gainFen

theorem securitiesFirm_art84_ceiling_inversion :
    securitiesFirmArt84MaxFineFen 2_999_900 = 30_000_000 ∧
    securitiesFirmArt84MaxFineFen 3_000_000 = 15_000_000 ∧
    securitiesFirmArt84MaxFineFen 3_000_000 * 2 = securitiesFirmArt84MaxFineFen 2_999_900 := by
  decide

theorem securitiesFirm_art84_inversion_band (gainFen : Nat)
    (hLo : 3_000_000 ≤ gainFen) (hHi : gainFen < 6_000_000) :
    securitiesFirmArt84MaxFineFen gainFen < securitiesFirmArt84MaxFineFen 0 := by
  unfold securitiesFirmArt84MaxFineFen thresholdCapFineFen
  have hnot : ¬ gainFen < 3_000_000 := by omega
  simp [hnot]
  omega

/-- 《证券公司监督管理条例》（2014-07-29）第 86、87 条：10 万元临界点上限由 60 万降至 50 万（`[10 万, 12 万)` 倒挂）。 -/
def securitiesFirmArt86MaxFineFen (gainFen : Nat) : Nat :=
  thresholdCapFineFen 10_000_000 60_000_000 5 gainFen

theorem securitiesFirm_art86_art87_ceiling_inversion :
    securitiesFirmArt86MaxFineFen 9_999_900 = 60_000_000 ∧
    securitiesFirmArt86MaxFineFen 10_000_000 = 50_000_000 ∧
    securitiesFirmArt86MaxFineFen 10_000_000 + 10_000_000 = securitiesFirmArt86MaxFineFen 9_999_900 := by
  decide

theorem securitiesFirm_art86_art87_inversion_band (gainFen : Nat)
    (hLo : 10_000_000 ≤ gainFen) (hHi : gainFen < 12_000_000) :
    securitiesFirmArt86MaxFineFen gainFen < securitiesFirmArt86MaxFineFen 0 := by
  unfold securitiesFirmArt86MaxFineFen thresholdCapFineFen
  have hnot : ¬ gainFen < 10_000_000 := by omega
  simp [hnot]
  omega

/-! ## 三、Class A 纯下限倒挂：《道路运输条例》（2026-03-20）第 74 条第 1 款 -/

/-- 《道路运输条例》（2026-03-20 施行）第 74 条第 1 款法定罚款区间（单位：分）：
- 没有违法所得或者违法所得不足 1 万元（`< 1_000_000` 分）：`[3 万元, 6 万元]`；
- 违法所得 1 万元以上（`≥ 1_000_000` 分）：`[2 倍, 10 倍]`。
虽然上限在 1 万元处由 6 万元升至 10 万元，但**法定最低罚款反由 3 万元骤降至 2 万元**。 -/
def roadTransportArt74FineRangeFen (gainFen : Nat) : Nat × Nat :=
  if gainFen < 1_000_000 then (3_000_000, 6_000_000) else (2 * gainFen, 10 * gainFen)

theorem roadTransport_art74_floor_inversion :
    (roadTransportArt74FineRangeFen 999_900).1 = 3_000_000 ∧
    (roadTransportArt74FineRangeFen 1_000_000).1 = 2_000_000 ∧
    (roadTransportArt74FineRangeFen 1_000_000).1 < (roadTransportArt74FineRangeFen 999_900).1 ∧
    (roadTransportArt74FineRangeFen 999_900).2 < (roadTransportArt74FineRangeFen 1_000_000).2 := by
  decide

theorem roadTransport_art74_floor_inversion_band (gainFen : Nat)
    (hLo : 1_000_000 ≤ gainFen) (hHi : gainFen < 1_500_000) :
    (roadTransportArt74FineRangeFen gainFen).1 < (roadTransportArt74FineRangeFen 0).1 := by
  unfold roadTransportArt74FineRangeFen
  have hnot : ¬ gainFen < 1_000_000 := by omega
  simp [hnot]
  omega

/-- 修法补丁：将分界线由 1 万元上调至 1.5 万元（`1_500_000` 分）后，下限与上限在全区间同步单调不降。 -/
def roadTransportArt74PatchedRangeFen (gainFen : Nat) : Nat × Nat :=
  if gainFen < 1_500_000 then (3_000_000, 6_000_000) else (2 * gainFen, 10 * gainFen)

theorem roadTransport_art74_patch_monotone (g1 g2 : Nat) (h : g1 ≤ g2) :
    (roadTransportArt74PatchedRangeFen g1).1 ≤ (roadTransportArt74PatchedRangeFen g2).1 ∧
    (roadTransportArt74PatchedRangeFen g1).2 ≤ (roadTransportArt74PatchedRangeFen g2).2 := by
  unfold roadTransportArt74PatchedRangeFen
  split <;> split <;> omega

/-! ## 四、Class A 较重情节与零基数全区间倒挂（麻醉药品、消保、殡葬、价格、金融、血液、人民币、博物馆、野生动物） -/

/-- 《麻醉药品和精神药品管理条例》（2025-01-20）第 82 条第 1 款：
一般情形（尚不构成犯罪）定额罚款 `[5 万元, 10 万元]`；情节严重按违法所得 `[2 倍, 5 倍]` 且无保底。 -/
def narcoticsArt82GeneralRangeFen : Nat × Nat := (5_000_000, 10_000_000)
def narcoticsArt82SevereRangeFen (gainFen : Nat) : Nat × Nat := (2 * gainFen, 5 * gainFen)

theorem narcotics_art82_severity_complete_inversion :
    (narcoticsArt82SevereRangeFen 0).2 = 0 ∧
    (narcoticsArt82SevereRangeFen 500_000).2 < narcoticsArt82GeneralRangeFen.1 ∧
    (narcoticsArt82SevereRangeFen 1_500_000).2 < narcoticsArt82GeneralRangeFen.2 := by
  decide

theorem narcotics_art82_inversion_bands (gainFen : Nat) :
    (gainFen < 1_000_000 → (narcoticsArt82SevereRangeFen gainFen).2 < narcoticsArt82GeneralRangeFen.1) ∧
    (gainFen < 2_000_000 → (narcoticsArt82SevereRangeFen gainFen).2 < narcoticsArt82GeneralRangeFen.2) ∧
    (gainFen < 2_500_000 → (narcoticsArt82SevereRangeFen gainFen).1 < narcoticsArt82GeneralRangeFen.1) := by
  unfold narcoticsArt82SevereRangeFen narcoticsArt82GeneralRangeFen
  omega

def narcoticsArt82SeverePatchedFen (gainFen : Nat) : Nat × Nat :=
  patchedZeroFallbackRangeFen 5_000_000 10_000_000 2 5 gainFen

theorem narcotics_art82_patch_order_preserving (gainFen : Nat) :
    narcoticsArt82GeneralRangeFen.1 ≤ (narcoticsArt82SeverePatchedFen gainFen).1 ∧
    narcoticsArt82GeneralRangeFen.2 ≤ (narcoticsArt82SeverePatchedFen gainFen).2 ∧
    (narcoticsArt82SeverePatchedFen gainFen).1 ≤ (narcoticsArt82SeverePatchedFen gainFen).2 := by
  unfold narcoticsArt82SeverePatchedFen patchedZeroFallbackRangeFen narcoticsArt82GeneralRangeFen
  omega

/-- 《麻醉药品和精神药品管理条例》（2025-01-20）第 81 条：
零违法所得 `[2 万元, 5 万元]` vs 有违法所得 `[2 倍, 5 倍]`，在 `(0, 4,000 元)` 全区间倒挂、`(0, 1 万元)` 上下限同步倒挂。 -/
def narcoticsArt81RangeFen (gainFen : Nat) : Nat × Nat :=
  zeroFallbackRangeFen 2_000_000 5_000_000 2 5 gainFen

theorem narcotics_art81_zero_fallback_complete_inversion :
    (narcoticsArt81RangeFen 100).2 < (narcoticsArt81RangeFen 0).1 ∧
    (narcoticsArt81RangeFen 100).2 = 500 ∧
    (narcoticsArt81RangeFen 0).1 = 2_000_000 := by
  decide

theorem narcotics_art81_inversion_bands (gainFen : Nat) (hPos : 0 < gainFen) :
    (gainFen < 400_000 → (narcoticsArt81RangeFen gainFen).2 < (narcoticsArt81RangeFen 0).1) ∧
    (gainFen < 1_000_000 →
      (narcoticsArt81RangeFen gainFen).1 < (narcoticsArt81RangeFen 0).1 ∧
      (narcoticsArt81RangeFen gainFen).2 < (narcoticsArt81RangeFen 0).2) := by
  unfold narcoticsArt81RangeFen zeroFallbackRangeFen
  have hne : gainFen ≠ 0 := by omega
  simp [hne]
  omega

/-- 《消费者权益保护法实施条例》（2024-07-01）第 50 条第 1、2 款：
第 1 款零所得上限 30 万元、1 元所得按 5 倍上限仅 5 元（`(0, 6 万)` 倒挂）；
第 2 款零所得上限 50 万元、1 元所得按 10 倍上限仅 10 元（`(0, 5 万)` 倒挂）。 -/
def consumerRegArt50Para1CapFen (gainFen : Nat) : Nat :=
  if gainFen = 0 then 30_000_000 else 5 * gainFen

def consumerRegArt50Para2CapFen (gainFen : Nat) : Nat :=
  if gainFen = 0 then 50_000_000 else 10 * gainFen

theorem consumerReg_art50_zero_fallback_inversion :
    consumerRegArt50Para1CapFen 100 = 500 ∧
    consumerRegArt50Para1CapFen 100 < consumerRegArt50Para1CapFen 0 ∧
    consumerRegArt50Para2CapFen 100 = 1_000 ∧
    consumerRegArt50Para2CapFen 100 < consumerRegArt50Para2CapFen 0 := by
  decide

theorem consumerReg_art50_inversion_bands (gainFen : Nat) (hPos : 0 < gainFen) :
    (gainFen < 6_000_000 → consumerRegArt50Para1CapFen gainFen < consumerRegArt50Para1CapFen 0) ∧
    (gainFen < 5_000_000 → consumerRegArt50Para2CapFen gainFen < consumerRegArt50Para2CapFen 0) := by
  unfold consumerRegArt50Para1CapFen consumerRegArt50Para2CapFen
  have hne : gainFen ≠ 0 := by omega
  simp [hne]
  omega

/-- 《殡葬管理条例》（2026-03-30）第 68 条：
零所得一般 `[5 万, 50 万]`（情节较重 `[50 万, 100 万]`），有 1 元违法所得按 5 倍以下上限骤降至 5 元。 -/
def funeralRegArt68GeneralRangeFen (gainFen : Nat) : Nat × Nat :=
  zeroFallbackRangeFen 5_000_000 50_000_000 0 5 gainFen

def funeralRegArt68AggravatedRangeFen (gainFen : Nat) : Nat × Nat :=
  zeroFallbackRangeFen 50_000_000 100_000_000 0 5 gainFen

theorem funeralReg_art68_zero_fallback_complete_inversion :
    (funeralRegArt68GeneralRangeFen 100).2 < (funeralRegArt68GeneralRangeFen 0).1 ∧
    (funeralRegArt68AggravatedRangeFen 100).2 < (funeralRegArt68AggravatedRangeFen 0).1 := by
  decide

theorem funeralReg_art68_inversion_bands (gainFen : Nat) (hPos : 0 < gainFen) :
    (gainFen < 1_000_000 → (funeralRegArt68GeneralRangeFen gainFen).2 < (funeralRegArt68GeneralRangeFen 0).1) ∧
    (gainFen < 10_000_000 → (funeralRegArt68GeneralRangeFen gainFen).2 < (funeralRegArt68GeneralRangeFen 0).2) ∧
    (gainFen < 10_000_000 → (funeralRegArt68AggravatedRangeFen gainFen).2 < (funeralRegArt68AggravatedRangeFen 0).1) := by
  unfold funeralRegArt68GeneralRangeFen funeralRegArt68AggravatedRangeFen zeroFallbackRangeFen
  have hne : gainFen ≠ 0 := by omega
  simp [hne]
  omega

/-- 《价格违法行为行政处罚规定》（2010-12-04）第 4–10 条统一全区间倒挂证明：
- 第 4、5、10 条：零所得 `[10 万, 100 万]`（第 5、10 条情节较重 `[100 万, 500 万]`）vs 正所得 5 倍以下；
- 第 6、7、9 条：零所得 `[5 万, 50 万]`（第 6 条情节较重 `[50 万, 300 万]`，第 9 条 `[50 万, 200 万]`）vs 正所得 5 倍以下；
- 第 8 条：零所得 `[2 万, 20 万]` vs 正所得 5 倍以下。 -/
theorem pricePenalty_arts4_to_10_complete_inversion (fixLoFen fixHiFen gainFen : Nat)
    (hPos : 0 < gainFen) (hRange : fixLoFen ≤ fixHiFen) (hBelow : 5 * gainFen < fixLoFen) :
    (zeroFallbackRangeFen fixLoFen fixHiFen 0 5 gainFen).2 <
      (zeroFallbackRangeFen fixLoFen fixHiFen 0 5 0).1 ∧
    (zeroFallbackRangeFen fixLoFen fixHiFen 0 5 gainFen).2 <
      (zeroFallbackRangeFen fixLoFen fixHiFen 0 5 0).2 := by
  unfold zeroFallbackRangeFen
  have hne : gainFen ≠ 0 := by omega
  simp [hne]
  omega

theorem pricePenalty_concrete_witnesses :
    (zeroFallbackRangeFen 10_000_000 100_000_000 0 5 100).2 <
      (zeroFallbackRangeFen 10_000_000 100_000_000 0 5 0).1 ∧
    (zeroFallbackRangeFen 100_000_000 500_000_000 0 5 100).2 <
      (zeroFallbackRangeFen 100_000_000 500_000_000 0 5 0).1 ∧
    (zeroFallbackRangeFen 5_000_000 50_000_000 0 5 100).2 <
      (zeroFallbackRangeFen 5_000_000 50_000_000 0 5 0).1 ∧
    (zeroFallbackRangeFen 2_000_000 20_000_000 0 5 100).2 <
      (zeroFallbackRangeFen 2_000_000 20_000_000 0 5 0).1 := by
  decide

/-- 《血液制品管理条例》（2016-02-06）第 34、39 条（零所得 `[5 万, 10 万]` vs `[5x, 10x]`）及第 37 条（1 万元 vs `3–5x`）。 -/
theorem bloodProducts_art34_art39_complete_inversion (gainFen : Nat)
    (hPos : 0 < gainFen) (hLt : gainFen < 500_000) :
    (zeroFallbackRangeFen 5_000_000 10_000_000 5 10 gainFen).2 <
      (zeroFallbackRangeFen 5_000_000 10_000_000 5 10 0).1 := by
  unfold zeroFallbackRangeFen
  have hne : gainFen ≠ 0 := by omega
  simp [hne]
  omega

theorem bloodProducts_art37_zero_fallback_inversion (gainFen : Nat)
    (hPos : 0 < gainFen) (hLt : gainFen < 200_000) :
    (zeroFallbackRangeFen 0 1_000_000 3 5 gainFen).2 <
      (zeroFallbackRangeFen 0 1_000_000 3 5 0).2 := by
  unfold zeroFallbackRangeFen
  have hne : gainFen ≠ 0 := by omega
  simp [hne]
  omega

/-- 《人民币管理条例》（2018-03-19）第 39、40、43 条：
零违法所得 `[1 万, 10 万]` / `[2 万, 20 万]` / `[1,000 元, 5 万]` vs 正所得 `[1 倍, 3 倍]` 全区间倒挂。 -/
theorem rmbReg_arts39_40_43_complete_inversion :
    (zeroFallbackRangeFen 1_000_000 10_000_000 1 3 100).2 <
      (zeroFallbackRangeFen 1_000_000 10_000_000 1 3 0).1 ∧
    (zeroFallbackRangeFen 2_000_000 20_000_000 1 3 100).2 <
      (zeroFallbackRangeFen 2_000_000 20_000_000 1 3 0).1 ∧
    (zeroFallbackRangeFen 100_000 5_000_000 1 3 100).2 <
      (zeroFallbackRangeFen 100_000 5_000_000 1 3 0).1 := by
  decide

theorem rmbReg_art40_inversion_band (gainFen : Nat)
    (hPos : 0 < gainFen) (hLt : 3 * gainFen < 2_000_000) :
    (zeroFallbackRangeFen 2_000_000 20_000_000 1 3 gainFen).2 <
      (zeroFallbackRangeFen 2_000_000 20_000_000 1 3 0).1 := by
  unfold zeroFallbackRangeFen
  have hne : gainFen ≠ 0 := by omega
  simp [hne]
  omega

/-- 《博物馆条例》（2015-03-20）第 39、40 条：零所得 `[5,000 元, 2 万元]` vs 正所得 `[2 倍, 5 倍]`。 -/
theorem museumReg_art39_art40_complete_inversion (gainFen : Nat)
    (hPos : 0 < gainFen) (hLt : gainFen < 100_000) :
    (zeroFallbackRangeFen 500_000 2_000_000 2 5 gainFen).2 <
      (zeroFallbackRangeFen 500_000 2_000_000 2 5 0).1 := by
  unfold zeroFallbackRangeFen
  have hne : gainFen ≠ 0 := by omega
  simp [hne]
  omega

/-- 《水生野生动物保护实施条例》（2013-12-07）第 26 条 & 《陆生野生动物保护实施条例》（2016-02-06）第 32 条：
没有捕获物/猎获物处 1 万元以下罚款，捕获物/猎获物价值 1 元时按 10 倍以下上限仅 10 元（`(0, 1,000 元)` 倒挂）。 -/
theorem wildlifeReg_zero_catch_inversion (catchValFen : Nat)
    (hPos : 0 < catchValFen) (hLt : catchValFen < 100_000) :
    (zeroFallbackRangeFen 0 1_000_000 0 10 catchValFen).2 <
      (zeroFallbackRangeFen 0 1_000_000 0 10 0).2 := by
  unfold zeroFallbackRangeFen
  have hne : catchValFen ≠ 0 := by omega
  simp [hne]
  omega

/-- 《世界博览会标志保护条例》第 11 条（5 万 vs 5 倍）& 《特殊标志管理条例》第 16 条（1 万 vs 5 倍）。 -/
theorem specialMarks_zero_fallback_inversion (gainFen : Nat)
    (hPos : 0 < gainFen) (hLt : gainFen < 200_000) :
    (zeroFallbackRangeFen 0 5_000_000 0 5 gainFen).2 <
      (zeroFallbackRangeFen 0 5_000_000 0 5 0).2 ∧
    (zeroFallbackRangeFen 0 1_000_000 0 5 gainFen).2 <
      (zeroFallbackRangeFen 0 1_000_000 0 5 0).2 := by
  unfold zeroFallbackRangeFen
  have hne : gainFen ≠ 0 := by omega
  simp [hne]
  omega

/-- 《金融违法行为处罚办法》（1999-02-22）第 7、9、10、11、13–18、21、22、26–28 条（共 15 处）：
两套标准档（`[5 万, 30 万]` vs `1–3 倍`，以及 `[10 万, 50 万]` vs `1–5 倍`）在零所得下均出现全区间倒挂。 -/
theorem financialPenalty_zero_fallback_complete_inversion (gainFen : Nat) (hPos : 0 < gainFen) :
    (3 * gainFen < 5_000_000 →
      (zeroFallbackRangeFen 5_000_000 30_000_000 1 3 gainFen).2 <
        (zeroFallbackRangeFen 5_000_000 30_000_000 1 3 0).1) ∧
    (gainFen < 2_000_000 →
      (zeroFallbackRangeFen 10_000_000 50_000_000 1 5 gainFen).2 <
        (zeroFallbackRangeFen 10_000_000 50_000_000 1 5 0).1) := by
  unfold zeroFallbackRangeFen
  have hne : gainFen ≠ 0 := by omega
  simp [hne]
  omega

/-! ## 五、Class C 严格不等号边界真空（危废、道路运输、民航飞行基本规则） -/

/-- 《危险废物经营许可证管理办法》（2016-02-06）第 23 条：
“违法所得超过 10 万元的”（`> 10_000_000` 分）与“不足 10 万元的”（`< 10_000_000` 分）均不含本数，
违法所得恰好 10 万元时两分支同时为假。 -/
def hazWasteArt23High (gainFen : Nat) : Bool := decide (gainFen > 10_000_000)
def hazWasteArt23LowLiteral (gainFen : Nat) : Bool := decide (gainFen < 10_000_000)

theorem hazWaste_art23_exact_100k_gap :
    hazWasteArt23High 10_000_000 = false ∧
    hazWasteArt23LowLiteral 10_000_000 = false := by
  decide

def hazWasteArt23HighPatched (gainFen : Nat) : Bool := decide (gainFen ≥ 10_000_000)

theorem hazWaste_art23_patch_partition (gainFen : Nat) :
    (hazWasteArt23HighPatched gainFen = true ∨ hazWasteArt23LowLiteral gainFen = true) ∧
    ¬ (hazWasteArt23HighPatched gainFen = true ∧ hazWasteArt23LowLiteral gainFen = true) := by
  unfold hazWasteArt23HighPatched hazWasteArt23LowLiteral
  simp only [decide_eq_true_eq]
  omega

/-- 《道路运输条例》（2026-03-20）第 63 条第（一）（二）（三）项：
- 第（一）项普通货运用“超过 1 万元”与“不足 1 万元”，`10,000 元` 落入字面真空；
- 第（二）项客运与第（三）项危货均用“超过 2 万元”与“不足 2 万元”，`20,000 元` 落入字面真空。 -/
def roadTransportArt63Item1High (gainFen : Nat) : Bool := decide (gainFen > 1_000_000)
def roadTransportArt63Item1Low (gainFen : Nat) : Bool := decide (gainFen < 1_000_000)
def roadTransportArt63Item23High (gainFen : Nat) : Bool := decide (gainFen > 2_000_000)
def roadTransportArt63Item23Low (gainFen : Nat) : Bool := decide (gainFen < 2_000_000)

theorem roadTransport_art63_exact_threshold_gaps :
    roadTransportArt63Item1High 1_000_000 = false ∧
    roadTransportArt63Item1Low 1_000_000 = false ∧
    roadTransportArt63Item23High 2_000_000 = false ∧
    roadTransportArt63Item23Low 2_000_000 = false := by
  decide

theorem roadTransport_art63_patch_partition (thrFen gainFen : Nat) :
    (decide (gainFen ≥ thrFen) = true ∨ decide (gainFen < thrFen) = true) ∧
    ¬ (decide (gainFen ≥ thrFen) = true ∧ decide (gainFen < thrFen) = true) := by
  simp only [decide_eq_true_eq]
  omega

/-- 《飞行基本规则》（2007-11-22）第 72 条（单位：米，`8 公里 = 8,000 米`）：
临时航线与航路交叉且不在云中时，“水平能见度大于 8 公里”按规定高度通过，“小于 8 公里”按管制员指示通过，
恰好等于 `8,000 米` 时落入字面规则真空。 -/
def flightRulesArt72AssignedAlt (inCloud : Bool) (visMeters : Nat) : Bool :=
  (!inCloud) && decide (visMeters > 8_000)

def flightRulesArt72ControllerInstructLiteral (inCloud : Bool) (visMeters : Nat) : Bool :=
  inCloud || decide (visMeters < 8_000)

theorem flightRules_art72_exact_8km_visibility_gap :
    flightRulesArt72AssignedAlt false 8_000 = false ∧
    flightRulesArt72ControllerInstructLiteral false 8_000 = false := by
  decide

/-- 安全优先修法补丁：将管制员指示分支由“小于 8 公里”修订为“不超过 8 公里”（`≤ 8_000`），
全称证明对任意云况与任意水平能见度严格互斥且无真空。 -/
def flightRulesArt72ControllerInstructPatched (inCloud : Bool) (visMeters : Nat) : Bool :=
  inCloud || decide (visMeters ≤ 8_000)

theorem flightRules_art72_patch_partition (inCloud : Bool) (visMeters : Nat) :
    (flightRulesArt72AssignedAlt inCloud visMeters = true ∨
      flightRulesArt72ControllerInstructPatched inCloud visMeters = true) ∧
    ¬ (flightRulesArt72AssignedAlt inCloud visMeters = true ∧
      flightRulesArt72ControllerInstructPatched inCloud visMeters = true) := by
  unfold flightRulesArt72AssignedAlt flightRulesArt72ControllerInstructPatched
  cases inCloud <;> simp only [Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and,
    Bool.false_or, Bool.true_or, Bool.false_eq_true, decide_eq_true_eq, false_or,
    not_false_eq_true, and_true] <;> omega

/-! ## 六、Class C 含本数临界重叠冲突（地质灾害分级、公共文化体育设施、著作权与信息网络传播权） -/

/-- 《地质灾害防治条例》（2004-03-01）第 4 条字面四级分类（全条例 49 条无“以下不包括本数”规定，按立法规范均含本数）：
参数为 `(deaths, lossWan)`（因灾死亡人数、直接经济损失万元数）。 -/
def geoTierExtraLargeLiteral (deaths lossWan : Nat) : Bool :=
  decide (deaths ≥ 30 ∨ lossWan ≥ 1000)

def geoTierLargeLiteral (deaths lossWan : Nat) : Bool :=
  decide ((10 ≤ deaths ∧ deaths ≤ 30) ∨ (500 ≤ lossWan ∧ lossWan ≤ 1000))

def geoTierMediumLiteral (deaths lossWan : Nat) : Bool :=
  decide ((3 ≤ deaths ∧ deaths ≤ 10) ∨ (100 ≤ lossWan ∧ lossWan ≤ 500))

def geoTierSmallLiteral (deaths lossWan : Nat) : Bool :=
  decide (deaths ≤ 3 ∨ lossWan ≤ 100)

/-- 全部 6 个法定临界点（死亡 3/10/30 人与直接经济损失 100/500/1000 万元）均同时命中相邻两级地质灾害！ -/
theorem geologicalDisaster_art4_all_six_boundaries_overlap :
    (geoTierSmallLiteral 3 0 = true ∧ geoTierMediumLiteral 3 0 = true) ∧
    (geoTierMediumLiteral 10 0 = true ∧ geoTierLargeLiteral 10 0 = true) ∧
    (geoTierLargeLiteral 30 0 = true ∧ geoTierExtraLargeLiteral 30 0 = true) ∧
    (geoTierSmallLiteral 0 100 = true ∧ geoTierMediumLiteral 0 100 = true) ∧
    (geoTierMediumLiteral 0 500 = true ∧ geoTierLargeLiteral 0 500 = true) ∧
    (geoTierLargeLiteral 0 1000 = true ∧ geoTierExtraLargeLiteral 0 1000 = true) := by
  decide

/-- 参照《生产安全事故报告和调查处理条例》第 3 条增补“以上包括本数，以下不包括本数”后的单指标半开分区（按就高定级）。 -/
inductive GeoDisasterGrade where
  | small
  | medium
  | large
  | extraLarge
  deriving DecidableEq, Repr

def geoGradeFromDeathsPatched (deaths : Nat) : GeoDisasterGrade :=
  if deaths ≥ 30 then .extraLarge
  else if deaths ≥ 10 then .large
  else if deaths ≥ 3 then .medium
  else .small

def geoGradeFromLossPatched (lossWan : Nat) : GeoDisasterGrade :=
  if lossWan ≥ 1000 then .extraLarge
  else if lossWan ≥ 500 then .large
  else if lossWan ≥ 100 then .medium
  else .small

theorem geologicalDisaster_art4_patched_half_open_boundaries (deaths lossWan : Nat) :
    (geoGradeFromDeathsPatched deaths = .extraLarge ↔ deaths ≥ 30) ∧
    (geoGradeFromDeathsPatched deaths = .large ↔ 10 ≤ deaths ∧ deaths < 30) ∧
    (geoGradeFromDeathsPatched deaths = .medium ↔ 3 ≤ deaths ∧ deaths < 10) ∧
    (geoGradeFromDeathsPatched deaths = .small ↔ deaths < 3) ∧
    (geoGradeFromLossPatched lossWan = .extraLarge ↔ lossWan ≥ 1000) ∧
    (geoGradeFromLossPatched lossWan = .large ↔ 500 ≤ lossWan ∧ lossWan < 1000) ∧
    (geoGradeFromLossPatched lossWan = .medium ↔ 100 ≤ lossWan ∧ lossWan < 500) ∧
    (geoGradeFromLossPatched lossWan = .small ↔ lossWan < 100) := by
  unfold geoGradeFromDeathsPatched geoGradeFromLossPatched
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (repeat' split) <;>
    simp only [reduceCtorEq, true_iff, false_iff] <;>
    omega

/-- 《公共文化体育设施条例》（2003-08-01）第 31 条：
5,000 元（`500_000` 分）处同时命中“5000 元以上”（必处 2–5 倍 = 1 万–2.5 万元）与“5000 元以下”（可以处 1 万元以下）。 -/
def publicCultureSportsArt31High (gainFen : Nat) : Bool := decide (gainFen ≥ 500_000)
def publicCultureSportsArt31LowLiteral (gainFen : Nat) : Bool := decide (gainFen ≤ 500_000)

theorem publicCultureSports_art31_overlap_at_5000 :
    publicCultureSportsArt31High 500_000 = true ∧
    publicCultureSportsArt31LowLiteral 500_000 = true ∧
    (2 * 500_000 : Nat) = 1_000_000 ∧
    (5 * 500_000 : Nat) > 1_000_000 := by
  decide

def publicCultureSportsArt31LowPatched (gainFen : Nat) : Bool := decide (gainFen < 500_000)
def publicCultureSportsArt31PatchedCapFen (gainFen : Nat) : Nat :=
  if gainFen < 500_000 then 1_000_000 else 5 * gainFen

theorem publicCultureSports_art31_patch_disjoint_and_monotone (g1 g2 : Nat) (h : g1 ≤ g2) :
    (publicCultureSportsArt31High g1 = true ∨ publicCultureSportsArt31LowPatched g1 = true) ∧
    ¬ (publicCultureSportsArt31High g1 = true ∧ publicCultureSportsArt31LowPatched g1 = true) ∧
    publicCultureSportsArt31PatchedCapFen g1 ≤ publicCultureSportsArt31PatchedCapFen g2 := by
  unfold publicCultureSportsArt31High publicCultureSportsArt31LowPatched publicCultureSportsArt31PatchedCapFen
  simp only [decide_eq_true_eq]
  split <;> split <;> omega

/-- 《著作权法实施条例》（2013-03-01）第 36 条 & 《信息网络传播权保护条例》（2013-03-01）第 18、19 条：
非法经营额恰好 5 万元（`5_000_000` 分）时两档同时触发；上限均连续等于 25 万元，
但高档法定罚款下限为 5 万元，低档则无 5 万元下限（0 元）。 -/
def copyrightRegHighBranch (turnoverFen : Nat) : Bool := decide (turnoverFen ≥ 5_000_000)
def copyrightRegLowLiteral (turnoverFen : Nat) : Bool := decide (turnoverFen ≤ 5_000_000)
def copyrightRegHighFineRangeFen (turnoverFen : Nat) : Nat × Nat := (turnoverFen, 5 * turnoverFen)
def copyrightRegLowFineRangeFen : Nat × Nat := (0, 25_000_000)

theorem copyrightReg_art36_networkReg_art18_art19_floor_overlap_at_50k :
    copyrightRegHighBranch 5_000_000 = true ∧
    copyrightRegLowLiteral 5_000_000 = true ∧
    (copyrightRegHighFineRangeFen 5_000_000).2 = copyrightRegLowFineRangeFen.2 ∧
    copyrightRegLowFineRangeFen.1 < (copyrightRegHighFineRangeFen 5_000_000).1 := by
  decide

def copyrightRegPatchedRangeFen (turnoverFen : Nat) : Nat × Nat :=
  if turnoverFen < 5_000_000 then copyrightRegLowFineRangeFen else copyrightRegHighFineRangeFen turnoverFen

theorem copyrightReg_art36_patch_disjoint_and_monotone (t1 t2 : Nat) (h : t1 ≤ t2) :
    (copyrightRegHighBranch t1 = true ∨ decide (t1 < 5_000_000) = true) ∧
    ¬ (copyrightRegHighBranch t1 = true ∧ decide (t1 < 5_000_000) = true) ∧
    (copyrightRegPatchedRangeFen t1).1 ≤ (copyrightRegPatchedRangeFen t2).1 ∧
    (copyrightRegPatchedRangeFen t1).2 ≤ (copyrightRegPatchedRangeFen t2).2 := by
  unfold copyrightRegHighBranch copyrightRegPatchedRangeFen copyrightRegLowFineRangeFen copyrightRegHighFineRangeFen
  simp only [decide_eq_true_eq]
  split <;> split <;> omega

/-! ## 七、Class D 跨层级救济期限冲突（《行政复议法》第 20 条 & 《行政诉讼法》第 46 条） -/

/-- 中国成文法规范位阶（区分全国人大及其常委会制定的“法律”与国务院制定的“行政法规”）。 -/
inductive StatutoryNormLevel where
  | nationalLaw
  | adminRegulation
  deriving DecidableEq, Repr

/-- 《行政复议法》（2023 修订，2024-01-01 施行）第 20 条第 1 款但书双重准入门槛：
必须同时满足（1）规范位阶为“法律”（`nationalLaw`）；（2）规定的申请期限严格超过 60 日（`days > 60`）。 -/
def reconsiderArt20PermitsOverride (level : StatutoryNormLevel) (days : Nat) : Bool :=
  decide (level = .nationalLaw ∧ days > 60)

def reconsiderArt20Timely (filingDay : Nat) : Bool := decide (filingDay ≤ 60)
def legacyAdminReg15DayTimely (filingDay : Nat) : Bool := decide (filingDay ≤ 15)

/-- 20 部现行行政法规 21 处 15 日行政复议期限与《行政复议法》第 20 条之双重跨层级冲突证明：
1. 行政法规位阶既不满足“法律规定”要求，15 日亦不满足“超过六十日”底线；
2. 当事人在第 16 至第 60 日（完整 45 日窗口）内申请行政复议时，旧行政法规判为超期失权而上位法判为合法有效。 -/
theorem adminReg_reconsideration_15day_clashes_with_art20 (filingDay : Nat)
    (hLo : 16 ≤ filingDay) (hHi : filingDay ≤ 60) :
    reconsiderArt20PermitsOverride .adminRegulation 15 = false ∧
    legacyAdminReg15DayTimely filingDay = false ∧
    reconsiderArt20Timely filingDay = true := by
  unfold reconsiderArt20PermitsOverride legacyAdminReg15DayTimely reconsiderArt20Timely
  simp only [decide_eq_false_iff_not, decide_eq_true_eq]
  omega

/-- 即使行政法规自设超过 60 日的期限，因位阶不属“法律”仍不满足第 20 条但书。 -/
theorem adminReg_reconsideration_hierarchy_bar (days : Nat) :
    reconsiderArt20PermitsOverride .adminRegulation days = false := by
  unfold reconsiderArt20PermitsOverride
  simp

/-- 修法补丁：当行政法规按《行政复议法》第 20 条对齐期限（取 `max regDays 60`）后，
对任意法定 60 日窗口内的申请日均与上位法一致，不再出现失权冲突。 -/
def patchedAdminRegReconsiderTimely (regDays filingDay : Nat) : Bool :=
  decide (filingDay ≤ max regDays 60)

theorem adminReg_reconsideration_patch_no_under60_clash (regDays filingDay : Nat)
    (hShort : regDays ≤ 60) :
    patchedAdminRegReconsiderTimely regDays filingDay = reconsiderArt20Timely filingDay := by
  unfold patchedAdminRegReconsiderTimely reconsiderArt20Timely
  have hmax : max regDays 60 = 60 := by omega
  simp [hmax]

/-- 《行政诉讼法》（2017 修正）第 46 条第 1 款直接起诉期（6 个月，保守下界 180 日）与位阶保留（仅“法律另有规定的除外”）。 -/
def litigationArt46PermitsOverride (level : StatutoryNormLevel) : Bool :=
  decide (level = .nationalLaw)

def litigationArt46DirectTimelyConservative (filingDay : Nat) : Bool :=
  decide (filingDay ≤ 180)

/-- 14 部现行行政法规 14 处 15 日直接起诉期与《行政诉讼法》第 46 条之跨层级冲突证明：
行政法规无权克减 6 个月直接起诉期，当事人在第 16 至第 180 日（至少 165 日窗口）内直接起诉时两法结论直接相反。 -/
theorem adminReg_direct_litigation_15day_clashes_with_art46 (filingDay : Nat)
    (hLo : 16 ≤ filingDay) (hHi : filingDay ≤ 180) :
    litigationArt46PermitsOverride .adminRegulation = false ∧
    legacyAdminReg15DayTimely filingDay = false ∧
    litigationArt46DirectTimelyConservative filingDay = true := by
  unfold litigationArt46PermitsOverride legacyAdminReg15DayTimely litigationArt46DirectTimelyConservative
  simp only [decide_eq_false_iff_not, decide_eq_true_eq, reduceCtorEq, not_false_eq_true, true_and]
  omega

/-- 修法补丁与防误报对照：
1. 若行政法规按《行政诉讼法》第 46 条补齐直接起诉期限底线（`max regDays 180`），则任意 15 日旧条文均对齐至上位法；
2. 对“复议决定作出后 15 日内起诉”的条文，其期限严格落入《行政诉讼法》第 45 条 15 日复议后起诉期且不冲突。 -/
def litigationArt45PostReconsiderTimely (filingDay : Nat) : Bool :=
  decide (filingDay ≤ 15)

def patchedAdminRegDirectLitigationTimely (regDays filingDay : Nat) : Bool :=
  decide (filingDay ≤ max regDays 180)

theorem adminReg_litigation_patch_and_art45_control (regDays filingDay : Nat) (hShort : regDays ≤ 180) :
    patchedAdminRegDirectLitigationTimely regDays filingDay = litigationArt46DirectTimelyConservative filingDay ∧
    (litigationArt45PostReconsiderTimely filingDay = true → litigationArt46DirectTimelyConservative filingDay = true) := by
  unfold patchedAdminRegDirectLitigationTimely litigationArt46DirectTimelyConservative litigationArt45PostReconsiderTimely
  have hmax : max regDays 180 = 180 := by omega
  simp only [hmax, decide_eq_true_eq, true_and]
  omega

/-! ## 八、Class B 诚实阴性对照与反假阳性守门证明 -/

/-- 《上海航运交易所管理规定》（1996-10-03）第 6 条：理事长 1 人、副理事长 1–2 人、理事 5–7 人且总人数为单数，存在自然数解（如 1+1+5=7）。 -/
def shanghaiShippingCouncilValid (viceChairs directors : Nat) : Prop :=
  1 ≤ viceChairs ∧ viceChairs ≤ 2 ∧ 5 ≤ directors ∧ directors ≤ 7 ∧ (1 + viceChairs + directors) % 2 = 1

theorem shanghaiShipping_art6_council_sat :
    ∃ viceChairs directors : Nat, shanghaiShippingCouncilValid viceChairs directors := by
  exact ⟨1, 5, by unfold shanghaiShippingCouncilValid; omega⟩

/-- 《医疗事故处理条例》（2002-09-01）第 25 条：专家鉴定组人数为单数且主要学科专家不少于 1/2，对任意奇数人数 `2k+1` 恒有自然数解。 -/
def medicalAccidentPanelValid (total coreExperts : Nat) : Prop :=
  total ≥ 1 ∧ total % 2 = 1 ∧ coreExperts ≤ total ∧ 2 * coreExperts ≥ total

theorem medicalAccident_art25_panel_sat (k : Nat) :
    ∃ coreExperts : Nat, medicalAccidentPanelValid (2 * k + 1) coreExperts := by
  refine ⟨k + 1, ?_⟩
  unfold medicalAccidentPanelValid
  omega

/-- 《人体器官捐献和移植条例》（2024-05-01）第 18 条：移植医学专家不超过委员人数 1/4 且经 2/3 以上委员同意，存在合法自然数组合（如 4 人中 1 名专家、3 人同意）。 -/
def organTransplantEthicsValid (members specialists approvals : Nat) : Prop :=
  members ≥ 4 ∧ specialists ≥ 1 ∧ 4 * specialists ≤ members ∧ approvals ≤ members ∧ 3 * approvals ≥ 2 * members

theorem organTransplant_art18_ethics_sat :
    ∃ members specialists approvals : Nat, organTransplantEthicsValid members specialists approvals := by
  exact ⟨4, 1, 3, by unfold organTransplantEthicsValid; omega⟩

/-- 反假阳性对照 1：《人类遗传资源管理条例》（2024-05-01）第 36、41、42 条（低于 100 万定额 50–500 万或 100–1000 万，
100 万以上按 5–10 倍）在全区间单调不降，零倒挂。 -/
def humanGeneticArt36RangeFen (gainFen : Nat) : Nat × Nat :=
  if gainFen < 100_000_000 then (50_000_000, 500_000_000) else (5 * gainFen, 10 * gainFen)

def humanGeneticArt41RangeFen (gainFen : Nat) : Nat × Nat :=
  if gainFen < 100_000_000 then (100_000_000, 1_000_000_000) else (5 * gainFen, 10 * gainFen)

theorem humanGeneticResources_art36_art41_art42_monotone (g1 g2 : Nat) (h : g1 ≤ g2) :
    (humanGeneticArt36RangeFen g1).1 ≤ (humanGeneticArt36RangeFen g2).1 ∧
    (humanGeneticArt36RangeFen g1).2 ≤ (humanGeneticArt36RangeFen g2).2 ∧
    (humanGeneticArt41RangeFen g1).1 ≤ (humanGeneticArt41RangeFen g2).1 ∧
    (humanGeneticArt41RangeFen g1).2 ≤ (humanGeneticArt41RangeFen g2).2 := by
  unfold humanGeneticArt36RangeFen humanGeneticArt41RangeFen
  split <;> split <;> omega

/-- 反假阳性对照 2：1955 年《国务院关于处理国家机关工作人员退职、退休时计算工作年限的暂行规定》第九条：
“超过六个月的，按一年计算；六个月和不满六个月的，按半年计算”显性覆盖 6 个月等号点，全称无真空且严格互斥。 -/
def workYears1955FullYear (remMonths : Nat) : Bool := decide (remMonths > 6)
def workYears1955HalfYear (remMonths : Nat) : Bool := decide (remMonths = 6 ∨ remMonths < 6)

theorem workYears1955_item9_exhaustive_no_gap (remMonths : Nat) :
    (workYears1955FullYear remMonths = true ∨ workYears1955HalfYear remMonths = true) ∧
    ¬ (workYears1955FullYear remMonths = true ∧ workYears1955HalfYear remMonths = true) := by
  unfold workYears1955FullYear workYears1955HalfYear
  simp only [decide_eq_true_eq]
  omega

end CnLaw.Findings.AdminRegsZ3Discoveries
