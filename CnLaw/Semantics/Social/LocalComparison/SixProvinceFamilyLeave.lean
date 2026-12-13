import CnLaw.Kernel.Fault
import CnLaw.Semantics.Social.LaborContract.MaternityLeave
import CnLaw.Semantics.Administrative.FilingReview.LocalUltraViresContract

/-!
# 六省市婚育假期横向比较与国家 98 天底线不减损契约（Six-Province Family Leave Comparison）

围绕同一组上位国家规范——**《中华人民共和国人口与计划生育法》**（2021 年 8 月 20 日修正施行，第 25 条）与
**《女职工劳动保护特别规定》**（国务院令第 619 号，2012 年 4 月 28 日施行，第 7 条，见
`CnLaw.Semantics.MaternityLeave`）——将**北京、上海、广东、深圳、浙江、江苏**六地现行有效的婚假、产假
（含难产与多胞胎）、陪产假/护理假及育儿假规则接入同一组纯 Lean 4.36.0 契约进行同事实横向比对，并直接对接
`CnLaw.Semantics.Administrative.FilingReview.LocalUltraViresContract` 校验“高于国家 98 天底线的合法地方政策差异
（`constructiveLeave`）”与“法条枚举/规范层级留白（`interpretiveGap`）”的边界。

## 核验生效法源清单（逐条核对官方现行文本）

1. **国家基础底线**：
   - 《女职工劳动保护特别规定》（国务院令第 619 号，2012-04-28）第 7 条第 1 款：生育 98 天，难产 +15 天，多胞胎每多 1 婴 +15 天（直接复用 `MaternityLeave.totalDays`）；
   - 《中华人民共和国人口与计划生育法》（2021-08-20 修正）第 25 条：符合法律法规生育可获延长生育假奖励或其他福利待遇；国家支持有条件的地方设立父母育儿假；
   - 原国家劳动总局、财政部《关于国营企业职工请婚丧假和路程假问题的通知》（〔80〕劳总薪字 29 号，1980-02-20）第 1 条：1–3 天婚假（各省加假均以 3 天为基准叠加）。
2. **北京**：《北京市人口与计划生育条例》（2021-11-26 修正施行）第 16 条（婚假 3 + 7 = 10 日；北京市人社局官方答复明确为工作日）、第 19 条（延长生育假 60 日，陪产假 15 日［条文写“日”未明载自然日/工作日换算］，子女满 3 周岁前父母每人每年 5 个**工作日**育儿假；经单位同意另增 1–3 个月及配偶间调配属协商裁量，单列不混入法定底线）。
3. **上海**：《上海市人口与计划生育条例》（2021-11-25 第三次修正施行）第 31 条及上海市人民政府《上海市计划生育奖励与补助若干规定》（沪府规〔2022〕18 号，2022-11-01 施行）第 2–3 条（婚假 3 + 7 = 10 天、生育假 60 天、配偶陪产假 10 天，其中增加的婚假、生育假、配偶陪产假**遇法定节假日顺延**；子女年满 3 周岁前双方每年各 5 天育儿假，正文写“各 5 天”未标明自然日，实务多按工作日计）。
4. **广东**：《广东省人口与计划生育条例》（2021-12-01 第九次修正施行）第 30 条（奖励假 80 日，陪产假 15 日，子女 3 周岁以内父母每年各 10 日育儿假）；《广东省实施〈女职工劳动保护特别规定〉办法》（粤府令第 227 号，2017-02-01 施行）第 11 条（难产增加 **30 天**，即在国家 15 天基础上再加 15 天）；《广东省职工假期待遇和死亡抚恤待遇规定》（粤人社规〔2023〕17 号，2023-07-01 施行）第 3 条（婚假 3 天）与第 9 条（明文规定婚假、产假、奖励假、陪产假、育儿假遇法定休假日、休息日**均不另加假期天数**，即全部为自然日）。
5. **深圳**：原《深圳经济特区人口与计划生育条例》已于 2017-03-21 废止，原《深圳市计划生育若干规定》已由深圳市人民政府令第 348 号于 2023-04-06 废止；现行直接统一适用广东省上述人口与计划生育条例、女职工劳动保护实施办法及职工假期待遇规定（婚假 3 天、奖励假 80 日、难产共加 30 天、陪产假 15 日、育儿假每年各 10 日，均按自然日计）。
6. **浙江**：《浙江省人口与计划生育条例》（2021-11-25 修正施行）第 22 条（一孩延长产假 60 天、二孩/三孩延长产假 90 天，“自生育之日起按照自然日计算”；男方护理假 15 天、子女 3 周岁内双方每年各 10 天育儿假，浙江省卫健委官方实施口径明确均**不包含国家法定节假日、休息日和职业假**；四孩及以上条文未明文列举天数，依反隐藏铁律返回 `none`）；《浙江省婚假规定》（浙江省十四届人大常委会公告第 24 号，2024-09-27 施行）第 3 条（婚假 13 天，国家法定休假日、休息日不计入）与第 9 条（施行前登记结婚未满一年者，未休按新规执行、已休可按新规补足）；《浙江省女职工劳动保护办法》（省政府令第 402 号，2023-12-29 修正）第 14 条（难产 +15 天）。
7. **江苏**：《江苏省人口与计划生育条例》（2021-09-29 第四次修正施行）第 24 条（婚假 3 + 10 = 13 天；延长产假**不少于 30 天**，男方护理假不少于 15 天；育儿假具体办法授权省政府制定；国家法定休假日不计入前两款假期）；《江苏省关于优化生育政策促进人口长期均衡发展实施方案》（苏发〔2022〕8 号，2022-02-10 印发）第 13 项及省官方配套口径（延长产假 60 天达 158 天，子女 3 周岁前双方每年各 10 天育儿假，**国家法定休假日不计入育儿假**）；《江苏省女职工劳动保护特别规定》（省政府令第 122 号，2018-07-01 施行）第 12 条（难产 +15 天）。

## 法律术语相对性与反隐藏冲突说明

- 各省假期天数口径并不等同：广东/深圳经粤人社规〔2023〕17 号第 9 条明文为**自然日**（`calendarDays`）；浙江产假明文按自然日计算，而浙江婚假（2024 规定第 3 条）、护理假与育儿假（省卫健委口径）均**不含法定节假日与休息日**（`daysExcludingStatutoryHolidaysAndRestDays`）；上海经沪府规〔2022〕18 号第 2 条明文规定增加的婚假、生育假、配偶陪产假**遇法定节假日顺延**（组合假期记为 `baseCalendarPlusLocalHolidayExcluded`，单列陪产假记为 `calendarDaysExcludingStatutoryHolidays`），而育儿假仅写“各 5 天”（`statutoryDaysUnspecified`）；江苏第 24 条第 3 款及育儿假口径剔除**国家法定休假日**（`calendarDaysExcludingStatutoryHolidays` / 产假组合 `baseCalendarPlusLocalHolidayExcluded`）；北京育儿假第 19 条第 3 款明文为**工作日**（`workingDays`），婚假经市人社局口径亦为工作日，延长生育假与陪产假条文仅写“日”未载自然日/工作日换算（`statutoryDaysUnspecified`）。本模型显性携带 `LeaveUnit`，拒绝将异质日口径混为一谈。
- 浙江第 22 条第 1 款字面仅列“一孩”“二孩、三孩”，对依法生育四孩及以上情形未明示延长天数；江苏条例第 24 条与《实施方案》（苏发〔2022〕8 号）存在“法规底线（+30 天、育儿假未定天数）vs 政策实施方案（+60 天、育儿假 10 天）”两层规范落差。本模型按反隐藏冲突铁律如实保留这两处 `interpretiveGap`，不作私自补写。
-/

namespace CnLaw.Semantics.Social.LocalComparison.SixProvinceFamilyLeave

open CnLaw
open CnLaw.Semantics.MaternityLeave
open CnLaw.Semantics.Administrative.FilingReview.LocalUltraViresContract

/-! ## 一、法域、日口径与家庭事实原语 -/

/-- 六个横向对照省市法域。 -/
inductive Jurisdiction where
  | beijing
  | shanghai
  | guangdong
  | shenzhen
  | zhejiang
  | jiangsu
  deriving DecidableEq, Repr, Inhabited

/-- 假期天数法定计算口径（法律术语相对性：严禁将工作日、自然日、遇法定节假日顺延、
不含法定节假日与休息日以及正文未明示换算口径混为一谈）。
- `calendarDays`：明文按自然日计（不因法定休假日或休息日顺延，如粤深粤人社规〔2023〕17 号第 9 条、浙江产假第 22 条第 1 款）；
- `workingDays`：明文或官方口径按工作日计（如北京育儿假第 19 条第 3 款、北京婚假市人社局官方答复）；
- `calendarDaysExcludingStatutoryHolidays`：遇法定节假日顺延或不计国家法定休假日（如上海配偶陪产假沪府规〔2022〕18 号第 2 条、江苏婚假/护理假/育儿假）；
- `baseCalendarPlusLocalHolidayExcluded`：国家基础部分按自然日、地方延长/增加部分遇法定节假日顺延或不计国家法定休假日（如上海婚假与产假沪府规〔2022〕18 号第 2 条、江苏产假第 24 条第 2–3 款）；
- `daysExcludingStatutoryHolidaysAndRestDays`：不含国家法定休假日与休息日（如浙江 2024 婚假第 3 条、浙江护理假与育儿假省卫健委实施口径）；
- `statutoryDaysUnspecified`：条文仅写“日/天”未在规范性文本中明载自然日或工作日换算口径（如北京延长生育假/陪产假、上海育儿假正文“各 5 天”）。 -/
inductive LeaveUnit where
  | calendarDays
  | workingDays
  | calendarDaysExcludingStatutoryHolidays
  | baseCalendarPlusLocalHolidayExcluded
  | daysExcludingStatutoryHolidaysAndRestDays
  | statutoryDaysUnspecified
  deriving DecidableEq, Repr, Inhabited

/-- 规范层级标识（区分地方性法规、地方政府规章/人社规范性文件、特区旧规废止后适用省条例、省级实施方案）。 -/
inductive NormSourceLayer where
  | provincialLocalRegulation
  | provincialRuleAndRegulation
  | provincialRegulationAfterSezRepeal
  | provincialImplementingPlan
  deriving DecidableEq, Repr, Inhabited

/-- 江苏两层规范口径开关：仅看《江苏省人口与计划生育条例》第 24 条法定底线，或叠加苏发〔2022〕8 号实施方案。 -/
inductive JiangsuLayer where
  | statuteOnly
  | activeImplementingPlan
  deriving DecidableEq, Repr, Inhabited

/-- 带显性日口径与规范层级的单项假期结果。 -/
structure LeaveEntitlement where
  days : Nat
  unit : LeaveUnit
  source : NormSourceLayer
  deriving DecidableEq, Repr, Inhabited

/-- 同一组跨省对照家庭与生育事实输入。 -/
structure FamilyLeaveFacts where
  /-- 查询/适用日期（YYYYMMDD 整数键，如 20261201）。 -/
  asOfDay : Nat
  /-- 是否依法办理结婚登记。 -/
  lawfullyMarried : Bool
  /-- 本次生育婴儿数（0 表示无分娩事实，Fail-Closed 返回 `none`）。 -/
  infants : Nat
  /-- 是否难产（由医疗机构认定后作为外部输入）。 -/
  difficultBirth : Bool
  /-- 是否符合法律、法规规定生育子女（影响地方延长假/奖励假、陪产假与育儿假，不影响国家 98 天基础产假）。 -/
  compliantBirth : Bool
  /-- 孩次（1 = 一孩，2 = 二孩，3 = 三孩，≥ 4 = 四孩及以上；0 表示无效输入）。 -/
  birthOrder : Nat
  /-- 育儿假查询时子女实足周岁（`< 3` 表示未满三周岁/三周岁以内）。 -/
  childAgeYears : Nat
  deriving DecidableEq, Repr, Inhabited

/-! ## 二、生效日期边界与四类假期可执行规则 -/

/-- 各省现行人口与计划生育条例及配套规范对产假/陪产假/育儿假的统一生效基准日
（上海取《上海市计划生育奖励与补助若干规定》沪府规〔2022〕18 号 2022-11-01 施行日，
深圳取市政府令第 348 号 2023-04-06 废止旧规日）。 -/
def fertilityRuleEffectiveDay (j : Jurisdiction) (jsLayer : JiangsuLayer) : Nat :=
  match j with
  | .beijing => 20211126
  | .shanghai => 20221101
  | .guangdong => 20211201
  | .shenzhen => 20230406
  | .zhejiang => 20211125
  | .jiangsu =>
      match jsLayer with
      | .statuteOnly => 20210929
      | .activeImplementingPlan => 20220210

/-- 各省现行婚假规则生效日（上海为 2022-11-01 沪府规〔2022〕18 号，广东/深圳为 2023-07-01 粤人社规〔2023〕17 号，
浙江为 2024-09-27《浙江省婚假规定》）。 -/
def marriageRuleEffectiveDay : Jurisdiction → Nat
  | .beijing => 20211126
  | .shanghai => 20221101
  | .guangdong => 20230701
  | .shenzhen => 20230701
  | .zhejiang => 20240927
  | .jiangsu => 20210929

/-- 国家《女职工劳动保护特别规定》第 7 条第 1 款基础产假底线（直接复用 `MaternityLeave.totalDays`）。 -/
def nationalMaternityFloor (f : FamilyLeaveFacts) : Option Nat :=
  MaternityLeave.totalDays f.infants f.difficultBirth

/-- 地方女职工劳动保护规章对难产在国家 +15 天之外额外增加的天数：
仅广东（含深圳适用的粤府令第 227 号第 11 条）难产共加 30 天（多出 15 天）；其余四省市与国家 15 天一致。 -/
def localDifficultExtraDays (j : Jurisdiction) (difficult : Bool) : Nat :=
  if difficult then
    match j with
    | .guangdong | .shenzhen => 15
    | .beijing | .shanghai | .zhejiang | .jiangsu => 0
  else 0

/-- 符合法律法规生育时的地方延长生育假/奖励假天数。
遵循反隐藏冲突铁律：浙江第 22 条第 1 款仅明文列举一孩（60 天）与二孩/三孩（90 天），
对 `birthOrder = 0` 或 `birthOrder ≥ 4` 返回 `none` 交由法学复核，不私自填数。 -/
def localExtendedMaternityDays (j : Jurisdiction) (jsLayer : JiangsuLayer)
    (compliantBirth : Bool) (birthOrder : Nat) : Option Nat :=
  if !compliantBirth then some 0
  else
    match j with
    | .beijing => some 60
    | .shanghai => some 60
    | .guangdong | .shenzhen => some 80
    | .zhejiang =>
        match birthOrder with
        | 1 => some 60
        | 2 | 3 => some 90
        | _ => none
    | .jiangsu =>
        match jsLayer with
        | .statuteOnly => some 30
        | .activeImplementingPlan => some 60

/-- 地方总产假计算口径：
- 广东/深圳（粤人社规〔2023〕17 号第 9 条）与浙江（第 22 条第 1 款）明文按自然日计；
- 上海（沪府规〔2022〕18 号第 2 条）与江苏（第 24 条第 2–3 款）国家基础产假按自然日、地方延长部分遇法定节假日顺延/不计入法定休假日；
- 北京第 19 条第 1 款仅写“六十日”，未在条文中明载自然日或工作日换算口径，诚实记为 `statutoryDaysUnspecified`。 -/
def maternityLeaveUnit : Jurisdiction → LeaveUnit
  | .guangdong | .shenzhen | .zhejiang => .calendarDays
  | .shanghai | .jiangsu => .baseCalendarPlusLocalHolidayExcluded
  | .beijing => .statutoryDaysUnspecified

/-- 男方陪产假/护理假计算口径。 -/
def paternityLeaveUnit : Jurisdiction → LeaveUnit
  | .guangdong | .shenzhen => .calendarDays
  | .shanghai | .jiangsu => .calendarDaysExcludingStatutoryHolidays
  | .zhejiang => .daysExcludingStatutoryHolidaysAndRestDays
  | .beijing => .statutoryDaysUnspecified

/-- 父母育儿假计算口径。 -/
def parentalLeaveUnit : Jurisdiction → LeaveUnit
  | .beijing => .workingDays
  | .shanghai => .statutoryDaysUnspecified
  | .guangdong | .shenzhen => .calendarDays
  | .zhejiang => .daysExcludingStatutoryHolidaysAndRestDays
  | .jiangsu => .calendarDaysExcludingStatutoryHolidays

/-- 地方规范层级标注。 -/
def fertilitySourceLayer (j : Jurisdiction) (jsLayer : JiangsuLayer) : NormSourceLayer :=
  match j with
  | .beijing | .zhejiang => .provincialLocalRegulation
  | .shanghai | .guangdong => .provincialRuleAndRegulation
  | .shenzhen => .provincialRegulationAfterSezRepeal
  | .jiangsu =>
      match jsLayer with
      | .statuteOnly => .provincialLocalRegulation
      | .activeImplementingPlan => .provincialImplementingPlan

/-- 计算某省市在 `f.asOfDay` 下的法定总产假（国家第 7 条基础产假 + 地方难产增量 + 地方延长/奖励假）。
未达生效日期、婴儿数为 0 或命中浙江四孩及以上枚举空白时，Fail-Closed 返回 `none`。 -/
def totalMaternityEntitlement (j : Jurisdiction) (jsLayer : JiangsuLayer)
    (f : FamilyLeaveFacts) : Option LeaveEntitlement :=
  if f.asOfDay < fertilityRuleEffectiveDay j jsLayer then none
  else
    match nationalMaternityFloor f, localExtendedMaternityDays j jsLayer f.compliantBirth f.birthOrder with
    | some natBase, some extDays =>
        some ⟨natBase + localDifficultExtraDays j f.difficultBirth + extDays,
          maternityLeaveUnit j, fertilitySourceLayer j jsLayer⟩
    | _, _ => none

/-- 婚假总天数与日口径（依法办理结婚登记时适用；未结婚返回 0 天；未到现行婚假生效日返回 `none`）。 -/
def marriageEntitlement (j : Jurisdiction) (f : FamilyLeaveFacts) : Option LeaveEntitlement :=
  if f.asOfDay < marriageRuleEffectiveDay j then none
  else if !f.lawfullyMarried then
    some ⟨0, .calendarDays, .provincialLocalRegulation⟩
  else
    match j with
    | .beijing => some ⟨10, .workingDays, .provincialLocalRegulation⟩
    | .shanghai => some ⟨10, .baseCalendarPlusLocalHolidayExcluded, .provincialRuleAndRegulation⟩
    | .guangdong => some ⟨3, .calendarDays, .provincialRuleAndRegulation⟩
    | .shenzhen => some ⟨3, .calendarDays, .provincialRegulationAfterSezRepeal⟩
    | .zhejiang => some ⟨13, .daysExcludingStatutoryHolidaysAndRestDays, .provincialLocalRegulation⟩
    | .jiangsu => some ⟨13, .calendarDaysExcludingStatutoryHolidays, .provincialLocalRegulation⟩

/-- 男方陪产假 / 护理假（符合法律法规生育子女且在生效日之后适用）。 -/
def paternityEntitlement (j : Jurisdiction) (jsLayer : JiangsuLayer)
    (f : FamilyLeaveFacts) : Option LeaveEntitlement :=
  if f.asOfDay < fertilityRuleEffectiveDay j jsLayer then none
  else if f.infants = 0 || !f.compliantBirth then
    some ⟨0, paternityLeaveUnit j, fertilitySourceLayer j jsLayer⟩
  else
    match j with
    | .beijing => some ⟨15, .statutoryDaysUnspecified, .provincialLocalRegulation⟩
    | .shanghai => some ⟨10, .calendarDaysExcludingStatutoryHolidays, .provincialRuleAndRegulation⟩
    | .guangdong => some ⟨15, .calendarDays, .provincialRuleAndRegulation⟩
    | .shenzhen => some ⟨15, .calendarDays, .provincialRegulationAfterSezRepeal⟩
    | .zhejiang => some ⟨15, .daysExcludingStatutoryHolidaysAndRestDays, .provincialLocalRegulation⟩
    | .jiangsu => some ⟨15, .calendarDaysExcludingStatutoryHolidays, fertilitySourceLayer .jiangsu jsLayer⟩

/-- 父母育儿假（单方每年额度，子女未满 3 周岁即 `childAgeYears < 3` 时适用）。
江苏仅看条例第 24 条（`statuteOnly`）时因法条将具体天数授权省政府另定，诚实返回 `none`。 -/
def parentalEntitlementPerParentPerYear (j : Jurisdiction) (jsLayer : JiangsuLayer)
    (f : FamilyLeaveFacts) : Option LeaveEntitlement :=
  if f.asOfDay < fertilityRuleEffectiveDay j jsLayer then none
  else if j == .jiangsu && jsLayer == .statuteOnly then none
  else if !f.compliantBirth || 3 ≤ f.childAgeYears then
    some ⟨0, parentalLeaveUnit j, fertilitySourceLayer j jsLayer⟩
  else
    match j with
    | .beijing => some ⟨5, .workingDays, .provincialLocalRegulation⟩
    | .shanghai => some ⟨5, .statutoryDaysUnspecified, .provincialRuleAndRegulation⟩
    | .guangdong => some ⟨10, .calendarDays, .provincialRuleAndRegulation⟩
    | .shenzhen => some ⟨10, .calendarDays, .provincialRegulationAfterSezRepeal⟩
    | .zhejiang => some ⟨10, .daysExcludingStatutoryHolidaysAndRestDays, .provincialLocalRegulation⟩
    | .jiangsu => some ⟨10, .calendarDaysExcludingStatutoryHolidays, .provincialImplementingPlan⟩

/-- 《浙江省婚假规定》（2024-09-27 施行）第 9 条第 2 款过渡补足规则：
“职工在本规定施行之日前登记结婚未满一年，未休婚假的，按照本规定执行；已休婚假的，可以按照本规定补足婚假假期。”
仅在 `20240927 ≤ asOfDay` 且结婚登记未满一年时适用；返回尚可享受/补足天数（不超过 13 天）。 -/
def zhejiangArt9TransitionalTopUpDays (asOfDay : Nat) (registeredWithinOneYearBeforeEffective : Bool)
    (daysAlreadyTaken : Nat) : Option Nat :=
  if asOfDay < 20240927 then none
  else if !registeredWithinOneYearBeforeEffective then none
  else some (13 - daysAlreadyTaken)

/-- 将六省市产假总天数直接接入 `LocalUltraViresContract` 国家底线备案审查契约。 -/
def maternityFloorReviewAssessment (j : Jurisdiction) (jsLayer : JiangsuLayer)
    (f : FamilyLeaveFacts) : Option FilingReviewAssessment :=
  match nationalMaternityFloor f, totalMaternityEntitlement j jsLayer f with
  | some natBase, some ent =>
      some (evaluateFilingReview
        { instrument := .provincialLocalRegulation
          factsVerified := true
          floorCheck := some ⟨natBase, ent.days⟩ })
  | _, _ => none

/-! ## 三、国家 98 天底线不减损与 Fail-Closed 全称定理 -/

/-- 婴儿数为 0 时国家底线与全部六省市产假均 Fail-Closed 返回 `none`。 -/
theorem zero_infants_returns_none (j : Jurisdiction) (jsLayer : JiangsuLayer)
    (f : FamilyLeaveFacts) (h0 : f.infants = 0) :
    nationalMaternityFloor f = none ∧ totalMaternityEntitlement j jsLayer f = none := by
  constructor
  · simp [nationalMaternityFloor, MaternityLeave.totalDays, h0]
  · unfold totalMaternityEntitlement
    split
    · rfl
    · simp [nationalMaternityFloor, MaternityLeave.totalDays, h0]

/-- 全称不减损定理：在全部六省市、江苏两层口径、任意婴儿数/难产/合规生育/孩次情形下，
凡模型产出有效地方产假天数，必不低于《女职工劳动保护特别规定》第 7 条国家基础底线，
且在 `LocalUltraViresContract` 备案审查契约下严格归类为合法地方政策差异（`constructiveLeave`）。 -/
theorem all_six_provinces_never_regress_below_national_floor
    (j : Jurisdiction) (jsLayer : JiangsuLayer) (f : FamilyLeaveFacts)
    (natDays : Nat) (ent : LeaveEntitlement)
    (hNat : nationalMaternityFloor f = some natDays)
    (hLocal : totalMaternityEntitlement j jsLayer f = some ent) :
    natDays ≤ ent.days ∧
    maternityFloorReviewAssessment j jsLayer f =
      some ⟨.lawfulLocalDiversity, .constructiveLeave, none⟩ := by
  unfold totalMaternityEntitlement at hLocal
  split at hLocal
  · contradiction
  · rw [hNat] at hLocal
    cases hExt : localExtendedMaternityDays j jsLayer f.compliantBirth f.birthOrder with
    | none => simp [hExt] at hLocal
    | some ext =>
        simp [hExt] at hLocal
        subst hLocal
        have hLe : natDays ≤ natDays + localDifficultExtraDays j f.difficultBirth + ext := by omega
        refine ⟨hLe, ?_⟩
        unfold maternityFloorReviewAssessment
        rw [hNat]
        have hLocal2 : totalMaternityEntitlement j jsLayer f =
            some ⟨natDays + localDifficultExtraDays j f.difficultBirth + ext,
              maternityLeaveUnit j, fertilitySourceLayer j jsLayer⟩ := by
          unfold totalMaternityEntitlement
          split
          · contradiction
          · simp [hNat, hExt]
        rw [hLocal2]
        have hNotLt : ¬ (natDays + localDifficultExtraDays j f.difficultBirth + ext < natDays) := by
          omega
        simp [evaluateFilingReview, collectDefects, checkFloorClause, hNotLt]

/-- 全称严格增益定理：对任意符合法律法规生育（1–3 孩、婴儿数 ≥ 1）且在六地现行规则生效日之后的生育，
六个省市产假总天数严格大于国家第 7 条基础底线（至少多出 30 天）。 -/
theorem compliant_birth_strictly_exceeds_national_floor
    (j : Jurisdiction) (jsLayer : JiangsuLayer) (f : FamilyLeaveFacts)
    (hDate : fertilityRuleEffectiveDay j jsLayer ≤ f.asOfDay)
    (hInf : 1 ≤ f.infants)
    (hComp : f.compliantBirth = true)
    (hOrder : f.birthOrder = 1 ∨ f.birthOrder = 2 ∨ f.birthOrder = 3) :
    ∃ natDays ent,
      nationalMaternityFloor f = some natDays ∧
      totalMaternityEntitlement j jsLayer f = some ent ∧
      natDays + 30 ≤ ent.days := by
  obtain ⟨extra, hInfEq⟩ : ∃ extra, f.infants = extra + 1 := ⟨f.infants - 1, by omega⟩
  let natBase := 98 + (if f.difficultBirth then 15 else 0) + 15 * extra
  have hNat : nationalMaternityFloor f = some natBase := by
    simp [natBase, nationalMaternityFloor, MaternityLeave.totalDays, hInfEq]
  have hNotBefore : ¬ f.asOfDay < fertilityRuleEffectiveDay j jsLayer := by omega
  cases j with
  | beijing =>
      refine ⟨natBase, ⟨natBase + localDifficultExtraDays .beijing f.difficultBirth + 60,
        maternityLeaveUnit .beijing, fertilitySourceLayer .beijing jsLayer⟩, hNat, ?_, by dsimp; omega⟩
      simp [totalMaternityEntitlement, hNotBefore, hNat, localExtendedMaternityDays, hComp]
  | shanghai =>
      refine ⟨natBase, ⟨natBase + localDifficultExtraDays .shanghai f.difficultBirth + 60,
        maternityLeaveUnit .shanghai, fertilitySourceLayer .shanghai jsLayer⟩, hNat, ?_, by dsimp; omega⟩
      simp [totalMaternityEntitlement, hNotBefore, hNat, localExtendedMaternityDays, hComp]
  | guangdong =>
      refine ⟨natBase, ⟨natBase + localDifficultExtraDays .guangdong f.difficultBirth + 80,
        maternityLeaveUnit .guangdong, fertilitySourceLayer .guangdong jsLayer⟩, hNat, ?_, by dsimp; omega⟩
      simp [totalMaternityEntitlement, hNotBefore, hNat, localExtendedMaternityDays, hComp]
  | shenzhen =>
      refine ⟨natBase, ⟨natBase + localDifficultExtraDays .shenzhen f.difficultBirth + 80,
        maternityLeaveUnit .shenzhen, fertilitySourceLayer .shenzhen jsLayer⟩, hNat, ?_, by dsimp; omega⟩
      simp [totalMaternityEntitlement, hNotBefore, hNat, localExtendedMaternityDays, hComp]
  | zhejiang =>
      rcases hOrder with h1 | h2 | h3
      · refine ⟨natBase, ⟨natBase + localDifficultExtraDays .zhejiang f.difficultBirth + 60,
          maternityLeaveUnit .zhejiang, fertilitySourceLayer .zhejiang jsLayer⟩, hNat, ?_, by dsimp; omega⟩
        simp [totalMaternityEntitlement, hNotBefore, hNat, localExtendedMaternityDays, hComp, h1]
      · refine ⟨natBase, ⟨natBase + localDifficultExtraDays .zhejiang f.difficultBirth + 90,
          maternityLeaveUnit .zhejiang, fertilitySourceLayer .zhejiang jsLayer⟩, hNat, ?_, by dsimp; omega⟩
        simp [totalMaternityEntitlement, hNotBefore, hNat, localExtendedMaternityDays, hComp, h2]
      · refine ⟨natBase, ⟨natBase + localDifficultExtraDays .zhejiang f.difficultBirth + 90,
          maternityLeaveUnit .zhejiang, fertilitySourceLayer .zhejiang jsLayer⟩, hNat, ?_, by dsimp; omega⟩
        simp [totalMaternityEntitlement, hNotBefore, hNat, localExtendedMaternityDays, hComp, h3]
  | jiangsu =>
      cases jsLayer with
      | statuteOnly =>
          refine ⟨natBase, ⟨natBase + localDifficultExtraDays .jiangsu f.difficultBirth + 30,
            maternityLeaveUnit .jiangsu, fertilitySourceLayer .jiangsu .statuteOnly⟩, hNat, ?_, by dsimp; omega⟩
          simp [totalMaternityEntitlement, hNotBefore, hNat, localExtendedMaternityDays, hComp]
      | activeImplementingPlan =>
          refine ⟨natBase, ⟨natBase + localDifficultExtraDays .jiangsu f.difficultBirth + 60,
            maternityLeaveUnit .jiangsu, fertilitySourceLayer .jiangsu .activeImplementingPlan⟩, hNat, ?_, by dsimp; omega⟩
          simp [totalMaternityEntitlement, hNotBefore, hNat, localExtendedMaternityDays, hComp]

/-- 非合规生育保底定理：即使 `compliantBirth = false`（不享地方计生延长假/奖励假），
女职工依然完整保留国家第 7 条 98 天基础产假（广东、深圳难产仍享粤府令第 227 号额外 +15 天）。 -/
theorem noncompliant_birth_keeps_national_floor
    (j : Jurisdiction) (jsLayer : JiangsuLayer) (f : FamilyLeaveFacts)
    (hDate : fertilityRuleEffectiveDay j jsLayer ≤ f.asOfDay)
    (hInf : 1 ≤ f.infants)
    (hNonComp : f.compliantBirth = false) :
    ∃ natDays ent,
      nationalMaternityFloor f = some natDays ∧
      totalMaternityEntitlement j jsLayer f = some ent ∧
      ent.days = natDays + localDifficultExtraDays j f.difficultBirth := by
  obtain ⟨extra, hInfEq⟩ : ∃ extra, f.infants = extra + 1 := ⟨f.infants - 1, by omega⟩
  let natBase := 98 + (if f.difficultBirth then 15 else 0) + 15 * extra
  have hNat : nationalMaternityFloor f = some natBase := by
    simp [natBase, nationalMaternityFloor, MaternityLeave.totalDays, hInfEq]
  have hNotBefore : ¬ f.asOfDay < fertilityRuleEffectiveDay j jsLayer := by omega
  refine ⟨natBase, ⟨natBase + localDifficultExtraDays j f.difficultBirth + 0,
    maternityLeaveUnit j, fertilitySourceLayer j jsLayer⟩, hNat, ?_, rfl⟩
  simp [totalMaternityEntitlement, hNotBefore, hNat, localExtendedMaternityDays, hNonComp]

/-! ## 四、同事实六省市横向分化见证定理 -/

/-- 标准一孩顺产单胎基准事实（2026-12-01，已婚，一孩单胎顺产，符合法规生育，子女 1 周岁）。 -/
def standardFirstChildFacts : FamilyLeaveFacts :=
  { asOfDay := 20261201
    lawfullyMarried := true
    infants := 1
    difficultBirth := false
    compliantBirth := true
    birthOrder := 1
    childAgeYears := 1 }

/-- 同事实一孩顺产产假六地横向分化见证：
国家底线 98 天；江苏纯条例底线 128 天；京/沪/浙（一孩）/苏（实施方案）同为 158 天；
粤/深凭 80 日奖励假达 178 天，比京/沪/浙（一孩）/苏（方案）多 20 天、比苏（纯条例）多 50 天。 -/
theorem same_fact_first_child_maternity_divergence :
    nationalMaternityFloor standardFirstChildFacts = some 98 ∧
    (totalMaternityEntitlement .beijing .activeImplementingPlan standardFirstChildFacts).map (·.days) = some 158 ∧
    (totalMaternityEntitlement .shanghai .activeImplementingPlan standardFirstChildFacts).map (·.days) = some 158 ∧
    (totalMaternityEntitlement .guangdong .activeImplementingPlan standardFirstChildFacts).map (·.days) = some 178 ∧
    (totalMaternityEntitlement .shenzhen .activeImplementingPlan standardFirstChildFacts).map (·.days) = some 178 ∧
    (totalMaternityEntitlement .zhejiang .activeImplementingPlan standardFirstChildFacts).map (·.days) = some 158 ∧
    (totalMaternityEntitlement .jiangsu .activeImplementingPlan standardFirstChildFacts).map (·.days) = some 158 ∧
    (totalMaternityEntitlement .jiangsu .statuteOnly standardFirstChildFacts).map (·.days) = some 128 := by
  decide

/-- 同事实二孩/三孩顺产产假见证：浙江跃升至 188 天（98 + 90），
反超广东/深圳（178 天）10 天，并比北京/上海/江苏（实施方案，158 天）多出 30 天。 -/
theorem same_fact_second_child_zhejiang_leads :
    let f2 : FamilyLeaveFacts := { standardFirstChildFacts with birthOrder := 2 }
    let f3 : FamilyLeaveFacts := { standardFirstChildFacts with birthOrder := 3 }
    (totalMaternityEntitlement .zhejiang .activeImplementingPlan f2).map (·.days) = some 188 ∧
    (totalMaternityEntitlement .zhejiang .activeImplementingPlan f3).map (·.days) = some 188 ∧
    (totalMaternityEntitlement .guangdong .activeImplementingPlan f2).map (·.days) = some 178 ∧
    (totalMaternityEntitlement .beijing .activeImplementingPlan f2).map (·.days) = some 158 := by
  decide

/-- 同事实难产见证（粤府令第 227 号第 11 条难产 +30 天 vs 国家 +15 天）：
一孩单胎难产时，广东/深圳总产假达 208 天（98 + 30 + 80），
比北京/上海/浙江（一孩）/江苏（实施方案）的 173 天多出 35 天。 -/
theorem same_fact_difficult_birth_guangdong_shenzhen_advantage :
    let fd : FamilyLeaveFacts := { standardFirstChildFacts with difficultBirth := true }
    nationalMaternityFloor fd = some 113 ∧
    (totalMaternityEntitlement .guangdong .activeImplementingPlan fd).map (·.days) = some 208 ∧
    (totalMaternityEntitlement .shenzhen .activeImplementingPlan fd).map (·.days) = some 208 ∧
    (totalMaternityEntitlement .beijing .activeImplementingPlan fd).map (·.days) = some 173 ∧
    (totalMaternityEntitlement .shanghai .activeImplementingPlan fd).map (·.days) = some 173 ∧
    (totalMaternityEntitlement .zhejiang .activeImplementingPlan fd).map (·.days) = some 173 ∧
    (totalMaternityEntitlement .jiangsu .activeImplementingPlan fd).map (·.days) = some 173 := by
  decide

/-- 同事实婚假六地分化与口径差异见证：
广东/深圳 3 天（自然日）、北京 10 日（工作日）、上海 10 天（国家基础 + 7 天增加婚假遇法定节假日顺延）、
江苏 13 天（不计国家法定休假日）、浙江 2024 年新规 13 天（同时不计国家法定休假日与休息日）。 -/
theorem same_fact_marriage_leave_divergence :
    marriageEntitlement .guangdong standardFirstChildFacts =
      some ⟨3, .calendarDays, .provincialRuleAndRegulation⟩ ∧
    marriageEntitlement .shenzhen standardFirstChildFacts =
      some ⟨3, .calendarDays, .provincialRegulationAfterSezRepeal⟩ ∧
    marriageEntitlement .beijing standardFirstChildFacts =
      some ⟨10, .workingDays, .provincialLocalRegulation⟩ ∧
    marriageEntitlement .shanghai standardFirstChildFacts =
      some ⟨10, .baseCalendarPlusLocalHolidayExcluded, .provincialRuleAndRegulation⟩ ∧
    marriageEntitlement .jiangsu standardFirstChildFacts =
      some ⟨13, .calendarDaysExcludingStatutoryHolidays, .provincialLocalRegulation⟩ ∧
    marriageEntitlement .zhejiang standardFirstChildFacts =
      some ⟨13, .daysExcludingStatutoryHolidaysAndRestDays, .provincialLocalRegulation⟩ := by
  decide

/-- 同事实陪产假与育儿假六地分化见证（显性携带各省核验后的法定计算口径）。 -/
theorem same_fact_paternity_and_parental_divergence :
    paternityEntitlement .shanghai .activeImplementingPlan standardFirstChildFacts =
      some ⟨10, .calendarDaysExcludingStatutoryHolidays, .provincialRuleAndRegulation⟩ ∧
    paternityEntitlement .beijing .activeImplementingPlan standardFirstChildFacts =
      some ⟨15, .statutoryDaysUnspecified, .provincialLocalRegulation⟩ ∧
    paternityEntitlement .guangdong .activeImplementingPlan standardFirstChildFacts =
      some ⟨15, .calendarDays, .provincialRuleAndRegulation⟩ ∧
    paternityEntitlement .shenzhen .activeImplementingPlan standardFirstChildFacts =
      some ⟨15, .calendarDays, .provincialRegulationAfterSezRepeal⟩ ∧
    paternityEntitlement .zhejiang .activeImplementingPlan standardFirstChildFacts =
      some ⟨15, .daysExcludingStatutoryHolidaysAndRestDays, .provincialLocalRegulation⟩ ∧
    paternityEntitlement .jiangsu .activeImplementingPlan standardFirstChildFacts =
      some ⟨15, .calendarDaysExcludingStatutoryHolidays, .provincialImplementingPlan⟩ ∧
    parentalEntitlementPerParentPerYear .beijing .activeImplementingPlan standardFirstChildFacts =
      some ⟨5, .workingDays, .provincialLocalRegulation⟩ ∧
    parentalEntitlementPerParentPerYear .shanghai .activeImplementingPlan standardFirstChildFacts =
      some ⟨5, .statutoryDaysUnspecified, .provincialRuleAndRegulation⟩ ∧
    parentalEntitlementPerParentPerYear .guangdong .activeImplementingPlan standardFirstChildFacts =
      some ⟨10, .calendarDays, .provincialRuleAndRegulation⟩ ∧
    parentalEntitlementPerParentPerYear .shenzhen .activeImplementingPlan standardFirstChildFacts =
      some ⟨10, .calendarDays, .provincialRegulationAfterSezRepeal⟩ ∧
    parentalEntitlementPerParentPerYear .zhejiang .activeImplementingPlan standardFirstChildFacts =
      some ⟨10, .daysExcludingStatutoryHolidaysAndRestDays, .provincialLocalRegulation⟩ ∧
    parentalEntitlementPerParentPerYear .jiangsu .activeImplementingPlan standardFirstChildFacts =
      some ⟨10, .calendarDaysExcludingStatutoryHolidays, .provincialImplementingPlan⟩ := by
  decide

/-- 育儿假三周岁精确边界定理：子女 2 周岁时六地现行口径均享法定育儿假，满 3 周岁当日归零。 -/
theorem parental_leave_three_year_age_boundary (j : Jurisdiction) :
    let age2 : FamilyLeaveFacts := { standardFirstChildFacts with childAgeYears := 2 }
    let age3 : FamilyLeaveFacts := { standardFirstChildFacts with childAgeYears := 3 }
    (∃ ent2, parentalEntitlementPerParentPerYear j .activeImplementingPlan age2 = some ent2 ∧ 0 < ent2.days) ∧
    (parentalEntitlementPerParentPerYear j .activeImplementingPlan age3).map (·.days) = some 0 := by
  cases j <;> decide

/-! ## 五、特区废止对齐与反隐藏规范留白定理 -/

/-- 深圳特区废止旧规后的省级对齐定理：
自 2023-07-01（深圳市政府令第 348 号于 2023-04-06 废止《深圳市计划生育若干规定》且粤人社规〔2023〕17 号施行）起，
在任意相同家庭与生育事实下，深圳四类假期的天数与日口径均与广东完全一致（仅规范适用路径标签不同）。 -/
theorem shenzhen_aligns_with_guangdong_after_repeal (f : FamilyLeaveFacts)
    (hDate : 20230701 ≤ f.asOfDay) :
    (marriageEntitlement .shenzhen f).map (fun e => (e.days, e.unit)) =
      (marriageEntitlement .guangdong f).map (fun e => (e.days, e.unit)) ∧
    (totalMaternityEntitlement .shenzhen .activeImplementingPlan f).map (fun e => (e.days, e.unit)) =
      (totalMaternityEntitlement .guangdong .activeImplementingPlan f).map (fun e => (e.days, e.unit)) ∧
    (paternityEntitlement .shenzhen .activeImplementingPlan f).map (fun e => (e.days, e.unit)) =
      (paternityEntitlement .guangdong .activeImplementingPlan f).map (fun e => (e.days, e.unit)) ∧
    (parentalEntitlementPerParentPerYear .shenzhen .activeImplementingPlan f).map (fun e => (e.days, e.unit)) =
      (parentalEntitlementPerParentPerYear .guangdong .activeImplementingPlan f).map (fun e => (e.days, e.unit)) := by
  have hM : ¬ f.asOfDay < 20230701 := by omega
  have hGd : ¬ f.asOfDay < 20211201 := by omega
  have hSz : ¬ f.asOfDay < 20230406 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases hm : f.lawfullyMarried <;>
      simp [marriageEntitlement, marriageRuleEffectiveDay, hM, hm]
  · simp [totalMaternityEntitlement, fertilityRuleEffectiveDay, hGd, hSz,
      localExtendedMaternityDays, localDifficultExtraDays, maternityLeaveUnit]
    cases nationalMaternityFloor f <;> cases f.compliantBirth <;> rfl
  · by_cases hInf : f.infants = 0 <;> cases hc : f.compliantBirth <;>
      simp [paternityEntitlement, fertilityRuleEffectiveDay, hGd, hSz, paternityLeaveUnit, hInf, hc]
  · cases hc : f.compliantBirth <;> by_cases hAge : 3 ≤ f.childAgeYears <;>
      simp [parentalEntitlementPerParentPerYear, fertilityRuleEffectiveDay, parentalLeaveUnit, hGd, hSz, hc, hAge]

/-- 反隐藏留白定理 A（浙江第 22 条第 1 款四孩及以上枚举空白；属省级地方条例待明示口径，不作为新增全国漏洞入库）：
浙江条例仅字面列举一孩（60 天）与二孩/三孩（90 天），对 `birthOrder ≥ 4` 的合法生育，
地方延长假与地方总产假诚实返回 `none`，同时国家第 7 条 98 天基础产假底线仍无条件成立。 -/
theorem zhejiang_fourth_child_extension_gap (f : FamilyLeaveFacts)
    (hInf : 1 ≤ f.infants) (hComp : f.compliantBirth = true) (hOrder : 4 ≤ f.birthOrder) :
    localExtendedMaternityDays .zhejiang .activeImplementingPlan f.compliantBirth f.birthOrder = none ∧
    totalMaternityEntitlement .zhejiang .activeImplementingPlan f = none ∧
    (nationalMaternityFloor f).isSome = true := by
  obtain ⟨k, hk⟩ : ∃ k, f.birthOrder = k + 4 := ⟨f.birthOrder - 4, by omega⟩
  obtain ⟨e, he⟩ : ∃ e, f.infants = e + 1 := ⟨f.infants - 1, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [localExtendedMaternityDays, hComp, hk]
  · unfold totalMaternityEntitlement
    split
    · rfl
    · simp [localExtendedMaternityDays, hComp, hk]
  · simp [nationalMaternityFloor, MaternityLeave.totalDays, he]

/-- 反隐藏留白定理 B（江苏条例第 24 条与苏发〔2022〕8 号实施方案的两层规范落差）：
仅依省级地方性法规第 24 条，江苏延长产假底线为 30 天（总计 128 天）且育儿假天数留白（`none`）；
接入党委政府《实施方案》（苏发〔2022〕8 号）后延长产假提升至 60 天（总计 158 天）且育儿假为 10 天。 -/
theorem jiangsu_statute_vs_implementing_plan_gap :
    localExtendedMaternityDays .jiangsu .statuteOnly true 1 = some 30 ∧
    localExtendedMaternityDays .jiangsu .activeImplementingPlan true 1 = some 60 ∧
    (totalMaternityEntitlement .jiangsu .statuteOnly standardFirstChildFacts).map (·.days) = some 128 ∧
    (totalMaternityEntitlement .jiangsu .activeImplementingPlan standardFirstChildFacts).map (·.days) = some 158 ∧
    parentalEntitlementPerParentPerYear .jiangsu .statuteOnly standardFirstChildFacts = none ∧
    (parentalEntitlementPerParentPerYear .jiangsu .activeImplementingPlan standardFirstChildFacts).map (·.days) = some 10 := by
  decide

/-- 浙江 2024 年婚假新规生效前适用闸门：《浙江省婚假规定》自 2024-09-27 公布施行，
施行前一日（2024-09-26）该规定尚未生效（Fail-Closed 返回 `none`），生效当日（2024-09-27）即时适用；
施行前登记结婚未满一年者在 2024-09-27 及之后的过渡补足规则另见第 9 条 `zhejiang_marriage_art9_transitional_catchup`。 -/
theorem zhejiang_marriage_leave_2024_effective_boundary :
    let beforeDay : FamilyLeaveFacts := { standardFirstChildFacts with asOfDay := 20240926 }
    let onDay : FamilyLeaveFacts := { standardFirstChildFacts with asOfDay := 20240927 }
    marriageEntitlement .zhejiang beforeDay = none ∧
    marriageEntitlement .zhejiang onDay =
      some ⟨13, .daysExcludingStatutoryHolidaysAndRestDays, .provincialLocalRegulation⟩ := by
  decide

/-- 《浙江省婚假规定》第 9 条第 2 款过渡补足定理：
在 2024-09-27 及之后，对施行前登记结婚未满一年的职工，未休婚假享全额 13 天，
已按旧 3 天标准休假的可补足 10 天，已休满 13 天则补足 0 天。 -/
theorem zhejiang_marriage_art9_transitional_catchup :
    zhejiangArt9TransitionalTopUpDays 20240926 true 0 = none ∧
    zhejiangArt9TransitionalTopUpDays 20240927 true 0 = some 13 ∧
    zhejiangArt9TransitionalTopUpDays 20240927 true 3 = some 10 ∧
    zhejiangArt9TransitionalTopUpDays 20240927 true 13 = some 0 ∧
    zhejiangArt9TransitionalTopUpDays 20240927 false 0 = none := by
  decide

/-- 六省市全部接入备案审查契约总检：对标准一孩事实，六地（含江苏纯条例底线与实施方案双口径）
均通过国家 98 天底线审查，归类为合法地方政策差异（`constructiveLeave`），零越权冲突。 -/
theorem six_provinces_pass_national_floor_filing_review (j : Jurisdiction) (jsLayer : JiangsuLayer) :
    maternityFloorReviewAssessment j jsLayer standardFirstChildFacts =
      some ⟨.lawfulLocalDiversity, .constructiveLeave, none⟩ := by
  cases j <;> cases jsLayer <;> decide

end CnLaw.Semantics.Social.LocalComparison.SixProvinceFamilyLeave
