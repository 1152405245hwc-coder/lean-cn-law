import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 应当解散、原投资人偿债与清算结束后的登记

《中华人民共和国个人独资企业法》1999-08-30 通过，2000-01-01 施行。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_519614134f3c4afa9d7cd373b5491fdb.html

区分解散义务、实际解散、清算期间、法定清偿、清算结束和完成注销。
下列期间算例均以另经确认的起算事件、日历与截止时刻为前提。
-/

namespace CnLaw.Semantics.SoleProprietorship.Dissolution
open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_source] def groundsText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_014", "2000-01-01", 26, "1"⟩
  quotation := "个人独资企业有下列情形之一时，应当解散："

@[legal_source] def choiceText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_014", "2000-01-01", 26, "1.1"⟩
  quotation := "（一）投资人决定解散；"

@[legal_source] def deathText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_014", "2000-01-01", 26, "1.2"⟩
  quotation := "（二）投资人死亡或者被宣告死亡，无继承人或者继承人决定放弃继承；"

@[legal_source] def revokedText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_014", "2000-01-01", 26, "1.3"⟩
  quotation := "（三）被依法吊销营业执照；"

@[legal_source] def residualText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_014", "2000-01-01", 26, "1.4"⟩
  quotation := "（四）法律、行政法规规定的其他情形。"

@[legal_source] def debtText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_014", "2000-01-01", 28, "1"⟩
  quotation := "个人独资企业解散后，原投资人对个人独资企业存续期间的债务仍应承担偿还责任，但债权人在五年内未向债务人提出偿债请求的，该责任消灭。"

@[legal_source] def conductText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_014", "2000-01-01", 30, "1"⟩
  quotation := "清算期间，个人独资企业不得开展与清算目的无关的经营活动。在按前条规定清偿债务前，投资人不得转移、隐匿财产。"

@[legal_source] def closeText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_014", "2000-01-01", 32, "1"⟩
  quotation := "个人独资企业清算结束后，投资人或者人民法院指定的清算人应当编制清算报告，并于十五日内到登记机关办理注销登记。"

@[legal_source] def evasionText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_014", "2000-01-01", 42, "1"⟩
  quotation := "个人独资企业及其投资人在清算前或清算期间隐匿或转移财产，逃避债务的，依法追回其财产，并按照有关规定予以处罚；构成犯罪的，依法追究刑事责任。"

/-- 死亡包括宣告死亡。无继承人和继承人决定放弃继承分别判断。 -/
@[legal_model] def dissolutionDue : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := groundsText
     methods := [.literal]
     supporting := [⟨choiceText, .relatedProvision, "第1项投资人决定。"⟩,
                    ⟨deathText, .relatedProvision, "第2项死亡与继承须并查。"⟩,
                    ⟨revokedText, .relatedProvision, "第3项须依法吊销。"⟩,
                    ⟨residualText, .relatedProvision, "第4项另有法律、行政法规规定。"⟩]
     conclusion := "任一事由成立即应解散，实际解散时间另核。"
     scopeNote := "个别继承人表示放弃，不能直接替代对整体继承情况的认定。"
     externalFacts := ["投资人决定", "死亡或宣告死亡", "继承人及其放弃情况", "依法吊销", "其他法定事由"] },
   fun choice death noHeir waiver revoked other =>
     choice.or ((death.and (noHeir.or waiver)).or (revoked.or other))⟩

theorem dissolution_iff (c d h w r o : FactStatus) :
    dissolutionDue.expected c d h w r o = .established ↔
      c = .established ∨ (d = .established ∧ (h = .established ∨ w = .established)) ∨
      r = .established ∨ o = .established := by
  have alt (a b : FactStatus) :
      a.or b = .established ↔ a = .established ∨ b = .established := by
    cases a <;> cases b <;> decide
  simp only [dissolutionDue, alt, FactStatus.and_eq_established_iff]

theorem death_alone (h w : FactStatus) :
    dissolutionDue.expected .negated .established h w .negated .negated = h.or w := by
  cases h <;> cases w <;> rfl

theorem independent_cause (c d h w r o : FactStatus)
    (cause : c = .established ∨ r = .established ∨ o = .established) :
    dissolutionDue.expected c d h w r o = .established := by
  rw [dissolution_iff]
  exact cause.imp_right Or.inr

/-- 输出依次为第28条下原投资人的责任存续、该责任因五年内无请求而消灭。
请求指期限内曾向债务人提出有效偿债请求。期限届满指已经过最后可请求的时点。 -/
@[legal_model] def debtState : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := debtText
     methods := [.literal]
     conclusion := "解散后原投资人仍对存续期间旧债负责。五年期间经过且期间内无请求时该责任消灭。"
     scopeNote := "只核同一笔尚未清偿的债务。两项均否定时也可能是本条不适用。第27条申报另核。"
     externalFacts := ["实际解散", "企业存续期间尚欠债务", "五年期间是否已经过", "期间内全部有效请求情况"] },
   fun dissolved oldDebt elapsed demanded =>
     let covered := dissolved.and oldDebt
     (covered.and (elapsed.not.or demanded), covered.and (elapsed.and demanded.not))⟩

theorem extinction_iff (d o e q : FactStatus) :
    (debtState.expected d o e q).2 = .established ↔
      (d = .established ∧ o = .established) ∧ e = .established ∧ q = .negated := by
  have neg : q.not = .established ↔ q = .negated := by cases q <;> decide
  simp only [debtState, FactStatus.and_eq_established_iff, neg]

theorem demand_preserves (e : FactStatus) :
    debtState.expected .established .established e .established = (.established, .negated) := by
  cases e <;> rfl

theorem still_open (q : FactStatus) :
    debtState.expected .established .established .negated q = (.established, .negated) := by
  cases q <;> rfl

theorem due_is_not_dissolved (d h w r o e q : FactStatus) :
    dissolutionDue.expected .established d h w r o = .established ∧
    debtState.expected .negated .established e q = (.negated, .negated) := by
  exact ⟨rfl, rfl⟩

theorem evidence_gap :
    debtState.expected .established .established .established .undetermined =
      (.undetermined, .undetermined) ∧
    debtState.expected .established .established .undetermined .negated =
      (.undetermined, .undetermined) := by decide

/-- 只定位一次已核实的请求，不能用一次逾期替代全期无请求。
起算日当天的行为以确在起算事件之后为前提。 -/
@[legal_model] def requestClock : LegalModel
    (Ymd → Ymd → Option (Nat × Nat) → HolidayPolicy → DaySchedule → TimeOutcome DeadlineStatus) :=
  ⟨{ source := debtText
     methods := [.literal, .systematic]
     conclusion := "按公历五年核对一次请求是否在截止时点内。"
     scopeNote := "条件计算，预设不计起始日、无对应日按月末，顺延政策外给。不裁断起算争议与其他期间制度。"
     externalFacts := ["起算日", "请求日与时刻", "顺延政策和日历", "末日截止时刻"] },
   fun start event clock policy sched =>
     (computePeriodEnd start (.years 5) .excludeStartDay policy sched).bind
       fun last => checkDeadline start last event clock⟩

theorem request_needs_clock (s l : Ymd) (p : HolidayPolicy) (f : DaySchedule)
    (endDay : computePeriodEnd s (.years 5) .excludeStartDay p f = .determined l)
    (hs : s.valid = true) (hl : l.valid = true) (hord : s.le l = true) :
    requestClock.expected s l none p f = .unknown .missingLastDayClock := by
  simp only [requestClock, endDay, TimeOutcome.bind]
  exact checkDeadline_last_day_requires_clock hs hl hord

theorem leap_demand (f : DaySchedule) :
    requestClock.expected ⟨2024, 2, 29⟩ ⟨2029, 2, 28⟩ (some (1020, 1020)) .noRollover f =
      .determined .timely ∧
    requestClock.expected ⟨2024, 2, 29⟩ ⟨2029, 2, 28⟩ (some (1021, 1020)) .noRollover f =
      .determined .expired := by
  exact ⟨rfl, rfl⟩

/-- 两个主语、两个时间门槛。第一项为企业开展无关经营，第二项为投资人转移或隐匿财产。 -/
@[legal_model] def prohibitions : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := conductText
     methods := [.literal]
     conclusion := "企业在清算期间不得开展无关经营。投资人在按第29条清偿前不得转移、隐匿财产。"
     scopeNote := "经营与清算目的的关系、清偿及行为性质均单独认定。"
     externalFacts := ["清算期间", "无关经营", "第29条清偿完毕", "投资人转移、隐匿财产"] },
   fun during unrelated paid transfer conceal =>
     (during.and unrelated, paid.not.and (transfer.or conceal))⟩

theorem independent_bans (b t h : FactStatus) :
    prohibitions.expected .established b .negated t h = (b, t.or h) := by
  cases b <;> cases t <;> cases h <;> rfl

theorem payment_ends_second_only (t h : FactStatus) :
    prohibitions.expected .established .established .established t h =
      (.established, .negated) := by rfl

theorem uncertain_payment (b h : FactStatus) :
    prohibitions.expected .negated b .undetermined .established h =
      (.negated, .undetermined) := by rfl

/-- 仅核第42条追回财产的条件，不核处罚种类与刑责。 -/
@[legal_model] def recovery : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := evasionText
     methods := [.literal]
     conclusion := "清算前或清算期间隐匿或转移财产逃债时依法追回。"
     scopeNote := "企业或投资人在所述期间的行为按同一事实单元审查，逃避债务须另证。"
     externalFacts := ["行为主体及是否在清算前或清算期间", "转移或隐匿财产", "逃避债务"] },
   fun inScope transfer conceal evasion => inScope.and ((transfer.or conceal).and evasion)⟩

theorem ban_without_recovery (b t h : FactStatus) (act : t.or h = .established) :
    (prohibitions.expected .established b .negated t h).2 = .established ∧
    recovery.expected .established t h .negated = .negated ∧
    recovery.expected .established t h .undetermined = .undetermined ∧
    recovery.expected .established t h .established = .established := by
  rw [independent_bans]
  simp only [recovery, act]
  exact ⟨True.intro, rfl, rfl, rfl⟩

theorem outside_recovery_period (t h e : FactStatus) :
    recovery.expected .negated t h e = .negated := by rfl

/-- 按本案负有义务的特定主体核对，依次输出义务已触发、已编制报告、已按期办理注销。
不把暂未完成一项义务解释成已经逾期。 -/
@[legal_model] def completion : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := closeText
     methods := [.literal]
     conclusion := "清算结束后，投资人或人民法院指定的清算人应编制清算报告、十五日内到登记机关办理注销。"
     scopeNote := "仅对注销办理核对十五日期限。登记机关作出登记与企业终止另核。"
     externalFacts := ["清算已结束", "义务人资格", "编制报告", "是否按期到登记机关办理注销"] },
   fun finished actor report timely =>
     let due := finished.and actor
     (due, due.and report, due.and timely)⟩

theorem before_completion (a r t : FactStatus) :
    completion.expected .negated a r t = (.negated, .negated, .negated) := by rfl

theorem actor_unverified (t : FactStatus) :
    (completion.expected .established .undetermined .established t).1 = .undetermined ∧
    (completion.expected .established .undetermined .established t).2.1 = .undetermined := by
  exact ⟨rfl, rfl⟩

theorem acts_independent (r t : FactStatus) :
    completion.expected .established .established r t = (.established, r, t) := by
  cases r <;> cases t <;> rfl

@[legal_model] def cancellationClock : LegalModel
    (Ymd → Ymd → Option (Nat × Nat) → HolidayPolicy → DaySchedule → TimeOutcome DeadlineStatus) :=
  ⟨{ source := closeText
     methods := [.literal]
     conclusion := "从清算结束次日起算十五日，核对一次注销办理是否及时。"
     scopeNote := "条件计算，起始日不计，顺延规则另核。清算结束当天办理须晚于清算结束。"
     externalFacts := ["清算结束日", "实际办理日期和时刻", "顺延政策和日历", "截止时刻"] },
   fun start event clock policy sched =>
     (computePeriodEnd start (.days 15) .excludeStartDay policy sched).bind
       fun last => checkDeadline start last event clock⟩

theorem fifteen_days (f : DaySchedule) :
    cancellationClock.expected ⟨2025, 6, 1⟩ ⟨2025, 6, 16⟩ (some (1020, 1020)) .noRollover f =
      .determined .timely ∧
    cancellationClock.expected ⟨2025, 6, 1⟩ ⟨2025, 6, 17⟩ none .noRollover f =
      .determined .expired := by
  exact ⟨rfl, rfl⟩

theorem unknown_calendar (s e : Ymd) (c : Option (Nat × Nat)) (p : HolidayPolicy)
    (f : DaySchedule) (r : TimeUnknownReason)
    (h : computePeriodEnd s (.days 15) .excludeStartDay p f = .unknown r) :
    cancellationClock.expected s e c p f = .unknown r := by
  simp only [cancellationClock, h, TimeOutcome.bind]

end CnLaw.Semantics.SoleProprietorship.Dissolution
