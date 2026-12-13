import Std

/-!
# Civil Code Articles 677–678: early repayment and loan extension

Civil Code of the People's Republic of China:
adopted 2020-05-28, effective 2021-01-01.
Official source, checked 2026-12-13:
https://www.court.gov.cn/zixun/xiangqing/233181.html

SPC Provisions on Private Lending, second revision:
promulgated 2020-12-29, effective 2021-01-01.
Arts. 1, 24, 25, 30 and 31.
https://cicc.court.gov.cn/html/1/380/385/12844.html

Scope:
* An independently established effective loan relationship.
* Art. 675 term resolution remains in LoanRepaymentTerm.
* Due dates are externally verified last included performance days.
* Same-day timing requires assessment of the actual cutoff.
* Payment restrictions and interest-calculation agreements are distinct.
* An application alone neither extends nor suspends the original term.
* Consent is not subject to an invented pre-expiry consent deadline.
* Agreements outside Art. 678's timely-application route require
  separate review, including under Art. 543.
* No inference of invalidity follows solely from late application.
* Interest projection uses integer fen and an externally established
  constant whole-day amount. It is not a universal day-count,
  rounding, interest-rate or judicial-protection rule.
* Arts. 680 and the applicable private-lending protection limits
  remain independent constraints.
-/

namespace CnLaw.Semantics.LoanExtension

/-- Missing evidence is distinct from established absence. -/
inductive Agreement where
  | missing
  | noneEstablished
  | other
  deriving DecidableEq, Repr

inductive ExpiryTiming where
  | beforeExpiry
  | atOrAfterExpiry
  | missing
  deriving DecidableEq, Repr

/-- Ordinal days, using the last included performance day.
On that day, the Boolean is an externally established finding
about the actual expiry or early-repayment cutoff.
It is not a statutory presumption about an intraday deadline. -/
def expiryTiming (day due : Nat)
    (sameDayBefore : Option Bool) : ExpiryTiming :=
  if day < due then
    .beforeExpiry
  else if day = due then
    match sameDayBefore with
    | some true => .beforeExpiry
    | some false => .atOrAfterExpiry
    | none => .missing
  else
    .atOrAfterExpiry

structure RepaymentDates where
  startDay : Nat
  dueDay : Nat
  paidDay : Nat
  sameDayBefore : Option Bool
  deriving DecidableEq, Repr

inductive InterestBasis where
  | actualPeriod (startDay paidDay : Nat)
  | otherAgreement
  | notEarly
  | missing
  | conflict
  deriving DecidableEq, Repr

/-- Art. 677 determines the calculation basis, not the existence
of interest, the lawful rate or the final recoverable amount. -/
def interestBasis (dates : Option RepaymentDates)
    (agreement : Agreement) : InterestBasis :=
  match dates with
  | none => .missing
  | some d =>
    if d.paidDay < d.startDay ∨ d.dueDay < d.startDay then
      .conflict
    else
      match expiryTiming d.paidDay d.dueDay d.sameDayBefore with
      | .missing => .missing
      | .atOrAfterExpiry => .notEarly
      | .beforeExpiry =>
        match agreement with
        | .missing => .missing
        | .noneEstablished => .actualPeriod d.startDay d.paidDay
        | .other => .otherAgreement

inductive FenResult where
  | amount (fen : Int)
  | missing
  | invalid
  | review
  deriving DecidableEq, Repr

/-- Optional arithmetic projection for a verified whole-day,
constant-interest-amount scenario only.

The supplied daily amount must already use the correct monetary,
interest-rate and day-count assumptions. No rounding is imposed.
An alternative agreement is not automatically enforced. -/
def projectFen (basis : InterestBasis)
    (dailyFen : Option Int) : FenResult :=
  match basis with
  | .actualPeriod start finish =>
    if finish < start then
      .invalid
    else
      match dailyFen with
      | none => .missing
      | some rate =>
        if rate < 0 then
          .invalid
        else
          .amount (Int.ofNat (finish - start) * rate)
  | _ => .review

inductive PrivatePermission where
  | defaultPermission
  | review
  | outsideScope
  | missing
  deriving DecidableEq, Repr

/-- Private-lending interpretation Art. 30 paragraph 1.
The restriction concerns permission to prepay, not necessarily
the agreement governing the amount of interest. -/
def privatePermission (applies : Option Bool)
    (restriction : Agreement) : PrivatePermission :=
  match applies with
  | none => .missing
  | some false => .outsideScope
  | some true =>
    match restriction with
    | .missing => .missing
    | .noneEstablished => .defaultPermission
    | .other => .review

inductive PrivateClaim where
  | supportActualBasis
  | notInvoked
  | outsideScope
  | missing
  | review
  deriving DecidableEq, Repr

/-- Art. 30 paragraph 2, read together with Civil Code Art. 677.
Support for the calculation basis does not establish a positive
interest debt or authorize an excessive interest rate. -/
def privateClaim (applies claimed : Option Bool)
    (dates : Option RepaymentDates)
    (interestAgreement : Agreement) : PrivateClaim :=
  match applies with
  | none => .missing
  | some false => .outsideScope
  | some true =>
    match claimed with
    | none => .missing
    | some false => .notInvoked
    | some true =>
      match interestBasis dates interestAgreement with
      | .actualPeriod _ _ => .supportActualBasis
      | _ => .review

inductive Application where
  | missing
  | noneEstablished
  | filed (day : Nat) (sameDayBefore : Option Bool)
  deriving DecidableEq, Repr

inductive ApplicationTiming where
  | timely
  | outside
  | missing
  | noApplication
  deriving DecidableEq, Repr

/-- The due day is supplied by Art. 675 term resolution
or another independently established effective term.
No fixed term is invented for an indefinite loan. -/
def applicationTiming (due : Option Nat)
    (application : Application) : ApplicationTiming :=
  match application with
  | .missing => .missing
  | .noneEstablished => .noApplication
  | .filed day sameDayBefore =>
    match due with
    | none => .missing
    | some last =>
      match expiryTiming day last sameDayBefore with
      | .beforeExpiry => .timely
      | .atOrAfterExpiry => .outside
      | .missing => .missing

inductive ExtensionResult where
  | canExtend
  | noConsent
  | outsideReview
  | noApplication
  | missing
  deriving DecidableEq, Repr

/-- Art. 678's statutory route.

Consent means independently established lender assent.
No consent date, mandatory extension length or new deadline
is invented. The result canExtend is not itself a replacement
repayment deadline.

Outside the timely-application route, separate agreements
remain subject to review rather than automatic invalidity. -/
def extension (timing : ApplicationTiming)
    (consent : Option Bool) : ExtensionResult :=
  match timing with
  | .missing => .missing
  | .noApplication => .noApplication
  | .outside => .outsideReview
  | .timely =>
    match consent with
    | none => .missing
    | some false => .noConsent
    | some true => .canExtend

/-! ## Article 677 -/

theorem art677_actual_period
    (start due paid : Nat) (cutoff : Option Bool)
    (hStart : start ≤ paid)
    (hTerm : start ≤ due)
    (hEarly : expiryTiming paid due cutoff = .beforeExpiry) :
    interestBasis
      (some ⟨start, due, paid, cutoff⟩)
      .noneEstablished =
        .actualPeriod start paid := by
  have hp : ¬ paid < start := by omega
  have hd : ¬ due < start := by omega
  simp [interestBasis, hp, hd, hEarly]

theorem art677_other_agreement
    (start due paid : Nat) (cutoff : Option Bool)
    (hStart : start ≤ paid)
    (hTerm : start ≤ due)
    (hEarly : expiryTiming paid due cutoff = .beforeExpiry) :
    interestBasis
      (some ⟨start, due, paid, cutoff⟩) .other =
        .otherAgreement ∧
    interestBasis
      (some ⟨start, due, paid, cutoff⟩)
      .noneEstablished =
        .actualPeriod start paid := by
  have hp : ¬ paid < start := by omega
  have hd : ¬ due < start := by omega
  simp [interestBasis, hp, hd, hEarly]

theorem art677_after_due
    (start due paid : Nat)
    (cutoff : Option Bool) (a : Agreement)
    (hStart : start ≤ due) (hLate : due < paid) :
    interestBasis
      (some ⟨start, due, paid, cutoff⟩) a =
        .notEarly := by
  have hp : ¬ paid < start := by omega
  have hd : ¬ due < start := by omega
  have hb : ¬ paid < due := by omega
  have he : paid ≠ due := by omega
  simp [interestBasis, expiryTiming, hp, hd, hb, he]

theorem art677_due_day
    (start due : Nat) (a : Agreement)
    (hStart : start ≤ due) :
    interestBasis
      (some ⟨start, due, due, some false⟩) a =
        .notEarly ∧
    interestBasis
      (some ⟨start, due, due, none⟩) a =
        .missing := by
  have hd : ¬ due < start := by omega
  simp [interestBasis, expiryTiming, hd]

theorem art677_missing_agreement
    (start due paid : Nat) (cutoff : Option Bool)
    (hStart : start ≤ paid)
    (hTerm : start ≤ due)
    (hEarly : expiryTiming paid due cutoff = .beforeExpiry) :
    interestBasis
      (some ⟨start, due, paid, cutoff⟩) .missing =
        .missing := by
  have hp : ¬ paid < start := by omega
  have hd : ¬ due < start := by omega
  simp [interestBasis, hp, hd, hEarly]

theorem art677_missing_dates (a : Agreement) :
    interestBasis none a = .missing := rfl

theorem art677_conflicting_dates
    (start due paid : Nat) (cutoff : Option Bool)
    (a : Agreement)
    (h : paid < start ∨ due < start) :
    interestBasis
      (some ⟨start, due, paid, cutoff⟩) a =
        .conflict := by
  simp [interestBasis, h]

/-! ## Exact monetary projection -/

theorem actual_period_fen
    (start finish : Nat) (rate : Int)
    (hDays : start ≤ finish) (hRate : 0 ≤ rate) :
    projectFen (.actualPeriod start finish) (some rate) =
      .amount (Int.ofNat (finish - start) * rate) := by
  have hd : ¬ finish < start := by omega
  have hr : ¬ rate < 0 := by omega
  simp [projectFen, hd, hr]

theorem zero_period_fen
    (day : Nat) (rate : Int) (hRate : 0 ≤ rate) :
    projectFen (.actualPeriod day day) (some rate) =
      .amount 0 := by
  rw [actual_period_fen day day rate (Nat.le_refl day) hRate]
  simp

theorem invalid_period_fen
    (start finish : Nat) (rate : Option Int)
    (h : finish < start) :
    projectFen (.actualPeriod start finish) rate =
      .invalid := by
  simp [projectFen, h]

theorem invalid_negative_fen
    (start finish : Nat) (rate : Int)
    (hDays : start ≤ finish) (hRate : rate < 0) :
    projectFen (.actualPeriod start finish) (some rate) =
      .invalid := by
  have hd : ¬ finish < start := by omega
  simp [projectFen, hd, hRate]

theorem missing_daily_fen
    (start finish : Nat) (hDays : start ≤ finish) :
    projectFen (.actualPeriod start finish) none =
      .missing := by
  have hd : ¬ finish < start := by omega
  simp [projectFen, hd]

theorem other_agreement_not_automatically_priced
    (rate : Option Int) :
    projectFen .otherAgreement rate = .review := rfl

/-! ## Private-lending interpretation, Article 30 -/

theorem private_default_permission :
    privatePermission (some true) .noneEstablished =
      .defaultPermission ∧
    privatePermission (some true) .other = .review ∧
    privatePermission (some true) .missing = .missing :=
  ⟨rfl, rfl, rfl⟩

theorem private_permission_scope (a : Agreement) :
    privatePermission (some false) a = .outsideScope ∧
    privatePermission none a = .missing :=
  ⟨rfl, rfl⟩

theorem private_actual_claim
    (dates : Option RepaymentDates)
    (a : Agreement) (start finish : Nat)
    (h : interestBasis dates a = .actualPeriod start finish) :
    privateClaim (some true) (some true) dates a =
      .supportActualBasis := by
  simp [privateClaim, h]

theorem private_claim_scope_and_request
    (dates : Option RepaymentDates) (a : Agreement)
    (claimed : Option Bool) :
    privateClaim (some false) claimed dates a =
      .outsideScope ∧
    privateClaim none claimed dates a = .missing ∧
    privateClaim (some true) (some false) dates a =
      .notInvoked ∧
    privateClaim (some true) none dates a = .missing :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem private_other_agreement_review
    (dates : Option RepaymentDates) (a : Agreement)
    (h : interestBasis dates a = .otherAgreement) :
    privateClaim (some true) (some true) dates a =
      .review := by
  simp [privateClaim, h]

/-! ## Article 678 -/

theorem application_before_due
    (day due : Nat) (cutoff : Option Bool)
    (h : day < due) :
    applicationTiming (some due) (.filed day cutoff) =
      .timely := by
  simp [applicationTiming, expiryTiming, h]

theorem application_previous_day
    (day : Nat) (cutoff : Option Bool) :
    applicationTiming (some (day + 1)) (.filed day cutoff) =
      .timely := by
  apply application_before_due
  omega

theorem application_last_day (due : Nat) :
    applicationTiming
      (some due) (.filed due (some true)) = .timely ∧
    applicationTiming
      (some due) (.filed due (some false)) = .outside ∧
    applicationTiming
      (some due) (.filed due none) = .missing := by
  simp [applicationTiming, expiryTiming]

theorem application_after_due
    (day due : Nat) (cutoff : Option Bool)
    (h : due < day) :
    applicationTiming (some due) (.filed day cutoff) =
      .outside := by
  have hb : ¬ day < due := by omega
  have he : day ≠ due := by omega
  simp [applicationTiming, expiryTiming, hb, he]

theorem application_next_day
    (due : Nat) (cutoff : Option Bool) :
    applicationTiming
      (some due) (.filed (due + 1) cutoff) = .outside := by
  apply application_after_due
  omega

theorem art678_timely_consent
    (due : Option Nat) (app : Application)
    (h : applicationTiming due app = .timely) :
    extension (applicationTiming due app) (some true) =
      .canExtend := by
  simp [extension, h]

theorem art678_application_alone
    (due : Option Nat) (app : Application)
    (h : applicationTiming due app = .timely) :
    extension (applicationTiming due app) none =
      .missing ∧
    extension (applicationTiming due app) (some false) =
      .noConsent := by
  simp [extension, h]

theorem art678_outside_review
    (day due : Nat) (cutoff : Option Bool)
    (consent : Option Bool)
    (h : due < day) :
    extension
      (applicationTiming (some due) (.filed day cutoff))
      consent = .outsideReview := by
  rw [application_after_due day due cutoff h]
  rfl

theorem art678_no_application
    (due : Option Nat) (consent : Option Bool) :
    extension
      (applicationTiming due .noneEstablished) consent =
        .noApplication := rfl

theorem art678_missing_application
    (due : Option Nat) (consent : Option Bool) :
    extension
      (applicationTiming due .missing) consent =
        .missing := rfl

theorem art678_missing_due
    (day : Nat) (cutoff consent : Option Bool) :
    extension
      (applicationTiming none (.filed day cutoff)) consent =
        .missing := rfl

/-! ## Non-vacuous boundary witnesses -/

theorem art677_boundary_witness :
    interestBasis
      (some ⟨0, 10, 9, none⟩) .noneEstablished =
        .actualPeriod 0 9 ∧
    interestBasis
      (some ⟨0, 10, 9, none⟩) .other =
        .otherAgreement ∧
    interestBasis
      (some ⟨0, 10, 10, some false⟩) .noneEstablished =
        .notEarly ∧
    interestBasis
      (some ⟨0, 10, 11, none⟩) .noneEstablished =
        .notEarly ∧
    projectFen (.actualPeriod 0 9) (some 7) =
      .amount 63 := by
  decide

theorem art678_boundary_witness :
    extension
      (applicationTiming (some 10) (.filed 9 none))
      (some true) = .canExtend ∧
    extension
      (applicationTiming (some 10) (.filed 9 none))
      none = .missing ∧
    extension
      (applicationTiming (some 10) (.filed 9 none))
      (some false) = .noConsent ∧
    extension
      (applicationTiming (some 10) (.filed 10 (some true)))
      (some true) = .canExtend ∧
    extension
      (applicationTiming (some 10) (.filed 10 none))
      (some true) = .missing ∧
    extension
      (applicationTiming (some 10) (.filed 11 none))
      (some true) = .outsideReview := by
  decide

end CnLaw.Semantics.LoanExtension
