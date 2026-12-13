import CnLaw.Kernel.VotingThreshold
import CnLaw.Semantics.CivilCommercial.Property.OwnersVoting
import CnLaw.Semantics.CivilCommercial.Company.BoardRecusal
import CnLaw.Semantics.CivilCommercial.Bankruptcy.Basic
import CnLaw.Semantics.CivilCommercial.Bankruptcy.Meeting
import CnLaw.Semantics.Social.LaborContract.CollectiveContractVote
import CnLaw.Findings.NationalZ3Discoveries

/-!
# CnLaw.Semantics.StatutoryVoting

Cross-department semantic adoption bridge proving exact mathematical alignment between the
law-agnostic `CnLaw.Kernel.VotingThreshold` kernel and six existing verified statutory models
across three PRC legal departments (without altering any existing module's public signatures):

1. **Civil & Commercial — PRC Civil Code (enacted 2020-05-28, eff. 2021-01-01) Art. 278
   (`OwnersVoting`)**: verbatim universal equivalence between `OwnersVoting.numericalResult`
   and `evaluateDualVote` across all nine statutory matters (`.ordinary` `> 1/2` and `.enhanced`
   `≥ 3/4` of participating area and headcount, both requiring `≥ 2/3` participation quorum);
2. **Civil & Commercial — PRC Company Law (2023 Rev., eff. 2024-07-01) Arts. 68, 73, 120, 124,
   139 (`CompanyLaw.BoardRecusal`)**: verbatim 4-state bijection between `ordinaryBoardVote`
   and `evaluateVote` (strict majority of total directors, `minTotal := 3`), plus verbatim
   5-outcome equivalence (`art139BoardVote_eq_kernel`) between `BoardRecusal.art139BoardVote`
   and a kernel-backed Art. 139 evaluator that handles all-related boards (`unrelatedTotal = 0`)
   and separates `< 3` unrelated directors attending (`.referToShareholders`) from `≥ 3`
   attending but `≤ 1/2` of unrelated directors (`.quorumNotMet`);
3. **Civil & Commercial — PRC Enterprise Bankruptcy Law (2006, eff. 2007-06-01) Arts. 62, 64(1),
   84(2) (`Bankruptcy.Meeting` & `Bankruptcy.Basic`)**: verbatim universal equivalence for
   Art. 62 `quarter` (`atLeastQuarter`), Art. 64(1) patched same-denominator passing rule
   (`strictHalf` headcount + `atLeastHalf` claim amount), and Art. 84(2) reorganization group
   rule (`strictHalf` headcount + `atLeastTwoThirds` claim amount);
4. **Social Law — *Provisions on Collective Contracts* (劳动和社会保障部令第 22 号, eff.
   2004-05-01) Art. 36(2) (`CollectiveContractVote`)**: verbatim universal equivalence between
   `CollectiveContractVote.assess` and `evaluateVote` (`≥ 2/3` quorum + `≥ 1/2` of total);
5. **Constitutional & Election Law — *PRC Constitution* (2018-03-11 Amend.) Art. 64 + *NPC Rules
   of Procedure* (《全国人民代表大会议事规则》, 2021-03-11 Amend., eff. 2021-03-12) Art. 4,
   *Local Organic Law* (2022-03-11 Amend., eff. 2022-03-12) Art. 27(1) × Art. 29(3), and
   *PLA Election Measures* (2021-04-29 Amend., eff. 2021-04-30) Art. 19(2)
   (`NationalZ3Discoveries`)**:
   - Constitution Art. 64(1) (`≥ 2/3` all deputies) vs. Art. 64(2) (`> 1/2` all deputies),
     both enforcing the statutory `≥ 2/3` attendance quorum under *NPC Rules of Procedure*
     Art. 4 via dedicated 3-count entrypoints (`total`, `present`, `yes`; `excluded := 0`) that
     fix the denominator strictly to all NPC deputies (全体代表), proving constitutional-amendment
     passage strictly implies ordinary-statute passage;
   - Verbatim equivalence between differential-election predicates and `ExcessRatioBand.satisfiedBy`,
     deriving both small-seat unsat theorems (`1..4` seats for `[1/10, 1/5]` and `1` seat for
     `[1/5, 1/2]`) and the `2`-seat unique solution directly from universal kernel theorems.
-/

namespace CnLaw.Semantics.StatutoryVoting

open CnLaw.VotingThreshold
open CnLaw.Semantics.OwnersVoting
open CnLaw.Semantics.CompanyLaw.BoardRecusal
open CnLaw.Semantics.Bankruptcy
open CnLaw.Semantics.CollectiveContractVote
open CnLaw.Semantics.NationalZ3Discoveries

/-! ## 1. PRC Civil Code Art. 278 (`OwnersVoting`) Bridge -/

/-- Map an `OwnersVoting.Measure` onto a kernel `Tally` (`excluded = 0`). -/
def measureToTally (m : Measure) : Tally :=
  { total := m.total, excluded := 0, present := m.participating, yes := m.approving }

/-- Kernel `VoteRule` for Civil Code Art. 278(2):
- Quorum: `≥ 2/3` of total (`atLeastTwoThirds`);
- Approval: `> 1/2` of participating (`.ordinary`) or `≥ 3/4` of participating (`.enhanced`). -/
def ownersArt278Rule (kind : ConsentKind) : VoteRule :=
  { quorum := some atLeastTwoThirds
    approval := match kind with
      | .ordinary => strictHalf
      | .enhanced => atLeastThreeQuarters
    approvalBase := .presentEligible
    minTotal := 1
    minPresent := 0 }

private theorem ownersArt278Rule_valid (kind : ConsentKind) :
    (ownersArt278Rule kind).valid = true := by
  cases kind <;> decide

private theorem measure_valid_iff_tally_valid (m : Measure) :
    m.Valid ↔ (measureToTally m).valid 1 = true := by
  unfold Measure.Valid Tally.valid measureToTally Tally.eligibleTotal
  simp only [decide_eq_true_eq, Nat.sub_zero]
  omega

private theorem measure_hasQuorum_iff (kind : ConsentKind) (m : Measure) :
    m.HasQuorum ↔ (ownersArt278Rule kind).hasQuorum (measureToTally m) = true := by
  unfold Measure.HasQuorum VoteRule.hasQuorum ownersArt278Rule atLeastTwoThirds
    RatioThreshold.meets measureToTally Tally.eligibleTotal
  simp only [Nat.zero_le, decide_true, Bool.true_and, Nat.sub_zero, decide_eq_true_eq]

private theorem measure_approval_iff (kind : ConsentKind) (m : Measure)
    (hpos : 0 < m.participating) :
    (if kind = .ordinary then m.OrdinaryConsent else m.EnhancedConsent) ↔
      (ownersArt278Rule kind).hasApproval (measureToTally m) = true := by
  cases kind <;>
  · unfold Measure.OrdinaryConsent Measure.EnhancedConsent VoteRule.hasApproval ownersArt278Rule
      strictHalf atLeastThreeQuarters RatioThreshold.meets measureToTally
    simp only [hpos, decide_true, Bool.true_and, decide_eq_true_eq, reduceCtorEq, ↓reduceIte]
    try omega

/-- Universal exact equivalence between `OwnersVoting.numericalResult` (Civil Code Art. 278)
and `VotingThreshold.evaluateDualVote` across all nine statutory matters and all ballots. -/
theorem ownersVoting_agrees_with_evaluateDualVote (matter : Matter) (b : Ballot) :
    let r := ownersArt278Rule matter.consentKind
    let res := evaluateDualVote r r (measureToTally b.area) (measureToTally b.owners)
    (OwnersVoting.numericalResult matter b = none ↔ res = none) ∧
    (OwnersVoting.numericalResult matter b = some true ↔ res = some .approved) ∧
    (OwnersVoting.numericalResult matter b = some false ↔
      res = some .quorumNotMet ∨ res = some .rejected) := by
  dsimp only
  let r := ownersArt278Rule matter.consentKind
  have hr : r.valid = true := ownersArt278Rule_valid matter.consentKind
  have hrmin : r.minTotal = 1 := rfl
  have hv_area : b.area.Valid ↔ (measureToTally b.area).valid 1 = true :=
    measure_valid_iff_tally_valid b.area
  have hv_owners : b.owners.Valid ↔ (measureToTally b.owners).valid 1 = true :=
    measure_valid_iff_tally_valid b.owners
  have hnone : OwnersVoting.numericalResult matter b = none ↔
      evaluateDualVote r r (measureToTally b.area) (measureToTally b.owners) = none := by
    rw [OwnersVoting.numerical_result_none_iff]
    unfold Ballot.Valid
    unfold evaluateDualVote
    cases ha : evaluateVote r (measureToTally b.area) with
    | none =>
      have hna := (evaluateVote_none_iff r (measureToTally b.area)).mp ha
      simp only [hr, hrmin, Bool.true_eq_false, false_or] at hna
      have hna' : ¬ b.area.Valid := fun h => by rw [hv_area.mp h] at hna; cases hna
      simp [hna']
    | some oa =>
      have hva : (measureToTally b.area).valid 1 = true := by
        cases h : (measureToTally b.area).valid 1
        · have := (evaluateVote_none_iff r (measureToTally b.area)).mpr (Or.inr (by rw [hrmin]; exact h))
          rw [this] at ha; cases ha
        · rfl
      cases ho : evaluateVote r (measureToTally b.owners) with
      | none =>
        have hno := (evaluateVote_none_iff r (measureToTally b.owners)).mp ho
        simp only [hr, hrmin, Bool.true_eq_false, false_or] at hno
        have hno' : ¬ b.owners.Valid := fun h => by rw [hv_owners.mp h] at hno; cases hno
        cases oa <;> simp [hno']
      | some oo =>
        have hvo : (measureToTally b.owners).valid 1 = true := by
          cases h : (measureToTally b.owners).valid 1
          · have := (evaluateVote_none_iff r (measureToTally b.owners)).mpr (Or.inr (by rw [hrmin]; exact h))
            rw [this] at ho; cases ho
          · rfl
        have hb : b.area.Valid ∧ b.owners.Valid := ⟨hv_area.mpr hva, hv_owners.mpr hvo⟩
        cases oa <;> cases oo <;> simp [hb]
  have htrue : OwnersVoting.numericalResult matter b = some true ↔
      evaluateDualVote r r (measureToTally b.area) (measureToTally b.owners) = some .approved := by
    rw [OwnersVoting.numerical_result_true_iff, evaluateDualVote_approved_iff,
      evaluateVote_approved_iff, evaluateVote_approved_iff]
    unfold MeetsThresholds Ballot.Valid Ballot.HasQuorum Ballot.HasConsent
    constructor
    · rintro ⟨⟨hva, hvo⟩, ⟨hqa, hqo⟩, hca⟩
      have hpa := OwnersVoting.quorum_requires_positive_participation b.area hva hqa
      have hpo := OwnersVoting.quorum_requires_positive_participation b.owners hvo hqo
      have hca' : (if matter.consentKind = .ordinary then b.area.OrdinaryConsent else b.area.EnhancedConsent) ∧
          (if matter.consentKind = .ordinary then b.owners.OrdinaryConsent else b.owners.EnhancedConsent) := by
        cases hk : matter.consentKind <;> simp [hk] at hca ⊢ <;> exact hca
      exact ⟨⟨hr, by rw [hrmin]; exact hv_area.mp hva, (measure_hasQuorum_iff _ _).mp hqa,
               (measure_approval_iff _ _ hpa).mp hca'.1⟩,
             ⟨hr, by rw [hrmin]; exact hv_owners.mp hvo, (measure_hasQuorum_iff _ _).mp hqo,
               (measure_approval_iff _ _ hpo).mp hca'.2⟩⟩
    · rintro ⟨⟨_, hva, hqa, haa⟩, ⟨_, hvo, hqo, hao⟩⟩
      rw [hrmin] at hva hvo
      have hva' := hv_area.mpr hva
      have hvo' := hv_owners.mpr hvo
      have hqa' := (measure_hasQuorum_iff _ _).mpr hqa
      have hqo' := (measure_hasQuorum_iff _ _).mpr hqo
      have hpa := OwnersVoting.quorum_requires_positive_participation b.area hva' hqa'
      have hpo := OwnersVoting.quorum_requires_positive_participation b.owners hvo' hqo'
      have haa' := (measure_approval_iff _ _ hpa).mpr haa
      have hao' := (measure_approval_iff _ _ hpo).mpr hao
      refine ⟨⟨hva', hvo'⟩, ⟨hqa', hqo'⟩, ?_⟩
      cases hk : matter.consentKind <;> simp [hk] at haa' hao' ⊢ <;> exact ⟨haa', hao'⟩
  refine ⟨hnone, htrue, ?_⟩
  cases hnum : OwnersVoting.numericalResult matter b with
  | none =>
    have hres := hnone.mp hnum
    dsimp only [r] at hres
    simp [hres]
  | some val =>
    cases val with
    | true =>
      have hres := htrue.mp hnum
      dsimp only [r] at hres
      simp [hres]
    | false =>
      have h1 : evaluateDualVote r r (measureToTally b.area) (measureToTally b.owners) ≠ none := by
        intro hn; rw [hnone.mpr hn] at hnum; cases hnum
      have h2 : evaluateDualVote r r (measureToTally b.area) (measureToTally b.owners) ≠ some .approved := by
        intro ha; rw [htrue.mpr ha] at hnum; cases hnum
      cases hres : evaluateDualVote r r (measureToTally b.area) (measureToTally b.owners) with
      | none => exact absurd hres h1
      | some o =>
        cases o with
        | approved => exact absurd hres h2
        | quorumNotMet => simp
        | rejected => simp

/-! ## 2. PRC Company Law Arts. 68, 73, 120, 124, 139 (`BoardRecusal`) Bridge -/

/-- Kernel `VoteRule` for ordinary Company Law board resolutions (Arts. 68, 73, 120, 124):
`minTotal := 3`, quorum `> 1/2` of all directors, approval `> 1/2` of all directors. -/
def companyOrdinaryBoardRule : VoteRule :=
  { quorum := some strictHalf
    approval := strictHalf
    approvalBase := .totalEligible
    minTotal := 3
    minPresent := 0 }

/-- Kernel-backed evaluator for listed-company related-director recusal under Company Law
Art. 139 (2023 Rev., eff. 2024-07-01):
- If fewer than 3 unrelated directors attend (including when all directors are related,
  `unrelatedTotal = 0`), transfers the matter directly to the shareholders' meeting
  (`.referToShareholders`);
- When `3 ≤ unrelatedPresent` (which implies `0 < unrelatedTotal`), delegates quorum and
  approval directly to `VotingThreshold.evaluateVote companyOrdinaryBoardRule` on the
  recusal-adjusted tally `⟨t.total, t.related, t.unrelatedPresent, t.unrelatedYes⟩`,
  preserving the statutory distinction between `.referToShareholders` and board `.quorumNotMet`. -/
def evaluateArt139ListedRecusal (t : ListedRecusalTally) : Option Art139Outcome :=
  if !t.valid then none
  else if t.unrelatedPresent < 3 then some .referToShareholders
  else
    match evaluateVote companyOrdinaryBoardRule
        ⟨t.total, t.related, t.unrelatedPresent, t.unrelatedYes⟩ with
    | none => none
    | some .quorumNotMet => some .quorumNotMet
    | some .approved => some .boardApproved
    | some .rejected => some .boardRejected

/-- Map `OrdinaryBoardResult` onto `VoteOutcome`. -/
def ofOrdinaryBoardResult : OrdinaryBoardResult → VoteOutcome
  | .quorumNotMet => .quorumNotMet
  | .approved => .approved
  | .rejected => .rejected

/-- Verbatim universal 4-state equivalence between `CompanyLaw.BoardRecusal.ordinaryBoardVote`
and `VotingThreshold.evaluateVote companyOrdinaryBoardRule`. -/
theorem ordinaryBoardVote_agrees_with_evaluateVote (t : OrdinaryBoardTally) :
    (ordinaryBoardVote t).map ofOrdinaryBoardResult =
      evaluateVote companyOrdinaryBoardRule ⟨t.total, 0, t.present, t.yes⟩ := by
  unfold ordinaryBoardVote OrdinaryBoardTally.valid evaluateVote companyOrdinaryBoardRule
    VoteRule.valid VoteRule.hasQuorum VoteRule.hasApproval Tally.valid Tally.eligibleTotal
    strictHalf RatioThreshold.valid RatioThreshold.meets
  dsimp only
  simp only [Nat.sub_zero, Nat.zero_le, decide_true, Bool.true_and, Nat.one_mul]
  by_cases hv : 3 ≤ t.total ∧ t.yes ≤ t.present ∧ t.present ≤ t.total
  · have hpos : 0 < t.total := by omega
    by_cases hq : 2 * t.present ≤ t.total
    · have hlt : ¬ t.total < 2 * t.present := by omega
      simp [hv, hpos, hq, hlt, ofOrdinaryBoardResult]
    · have hlt : t.total < 2 * t.present := by omega
      by_cases hy : t.total < 2 * t.yes
      · simp [hv, hpos, hq, hlt, hy, ofOrdinaryBoardResult]
      · simp [hv, hpos, hq, hlt, hy, ofOrdinaryBoardResult]
  · simp [hv]
    intro h3 _ hp hy
    exact absurd ⟨h3, hy, hp⟩ hv

/-- Verbatim universal 5-outcome equivalence between `CompanyLaw.BoardRecusal.art139BoardVote`
and `evaluateArt139ListedRecusal` across ALL tallies (including `unrelatedTotal = 0` all-related
boards and `3 ≤ unrelatedPresent ≤ unrelatedTotal / 2` board quorum failures, with zero extra
side conditions). -/
theorem art139BoardVote_eq_kernel (t : ListedRecusalTally) :
    art139BoardVote t = evaluateArt139ListedRecusal t := by
  unfold art139BoardVote evaluateArt139ListedRecusal ListedRecusalTally.valid
    ListedRecusalTally.unrelatedTotal
  by_cases hv : 3 ≤ t.total ∧ t.related ≤ t.total ∧
      t.unrelatedYes ≤ t.unrelatedPresent ∧ t.unrelatedPresent ≤ t.total - t.related
  · simp [hv]
    by_cases hlt3 : t.unrelatedPresent < 3
    · simp [hlt3]
    · simp only [hlt3, ↓reduceIte]
      have hpos : 0 < t.total - t.related := by omega
      unfold evaluateVote companyOrdinaryBoardRule VoteRule.valid VoteRule.hasQuorum
        VoteRule.hasApproval Tally.valid Tally.eligibleTotal strictHalf
        RatioThreshold.valid RatioThreshold.meets
      dsimp only
      have hvt : 3 ≤ t.total ∧ t.related ≤ t.total ∧ 0 < t.total - t.related ∧
          t.unrelatedPresent ≤ t.total - t.related ∧ t.unrelatedYes ≤ t.unrelatedPresent :=
        ⟨hv.1, hv.2.1, hpos, hv.2.2.2, hv.2.2.1⟩
      simp only [hvt, Nat.zero_le, decide_true, Bool.true_and, Nat.one_mul]
      by_cases hq : 2 * t.unrelatedPresent ≤ t.total - t.related
      · have hnotq : ¬ (t.total - t.related < 2 * t.unrelatedPresent) := by omega
        simp [hq, hnotq]
      · have hq' : t.total - t.related < 2 * t.unrelatedPresent := by omega
        by_cases hy : t.total - t.related < 2 * t.unrelatedYes <;> simp [hq, hq', hy]
  · simp [hv]

/-! ## 3. PRC Enterprise Bankruptcy Law Arts. 62, 64(1), 84(2) Bridge -/

/-- Universal exact equivalence between `Bankruptcy.Meeting.quarter` (Art. 62 creditor
meeting petition threshold ≥ 1/4 of total claims) and `atLeastQuarter.meets`. -/
theorem bankruptcy_quarter_agrees_with_atLeastQuarter (total : Nat) (parts : List Nat) :
    Bankruptcy.Meeting.quarter total parts =
      if total = 0 ∨ total < sumFen parts then none
      else some (atLeastQuarter.meets (sumFen parts) total) := by
  unfold Bankruptcy.Meeting.quarter atLeastQuarter RatioThreshold.meets
  simp only [Nat.one_mul]

/-- Universal exact equivalence for the README flagship Enterprise Bankruptcy Law Art. 64(1)
same-denominator patched rule (`art64PatchedPasses`): strict majority of attending voters
AND inclusive half of total voting claim amount. -/
theorem bankruptcy_art64Patched_agrees_with_kernel (vs : List Voter) :
    art64PatchedPasses vs =
      (strictHalf.meets (countWhere presentYes vs) (countWhere (fun v => v.attends) vs) &&
       atLeastHalf.meets (amountWhere presentYes vs) (amountWhere (fun _ => true) vs)) := by
  unfold art64PatchedPasses strictHalf atLeastHalf RatioThreshold.meets
  simp only [Nat.one_mul]

/-- Universal exact equivalence for Enterprise Bankruptcy Law Art. 84(2) reorganization voting
group passage (`art84GroupPasses`): strict majority of attending creditors in the group AND
inclusive two-thirds of the group's total claim amount. -/
theorem bankruptcy_art84Group_agrees_with_kernel (vs : List Voter) :
    art84GroupPasses vs =
      (strictHalf.meets (countWhere presentYes vs) (countWhere (fun v => v.attends) vs) &&
       atLeastTwoThirds.meets (amountWhere presentYes vs) (amountWhere (fun _ => true) vs)) := by
  unfold art84GroupPasses strictHalf atLeastTwoThirds RatioThreshold.meets
  simp only [Nat.one_mul]

/-! ## 4. Social Law: *Provisions on Collective Contracts* Art. 36(2) Bridge -/

/-- Kernel `VoteRule` for *Provisions on Collective Contracts* (劳动和社会保障部令第 22 号,
eff. 2004-05-01) Art. 36(2): `≥ 2/3` quorum of all representatives/employees AND `≥ 1/2`
approval of all representatives/employees. -/
def collectiveContractArt36Rule : VoteRule :=
  { quorum := some atLeastTwoThirds
    approval := atLeastHalf
    approvalBase := .totalEligible
    minTotal := 1
    minPresent := 0 }

/-- Universal exact equivalence between `CollectiveContractVote.assess` and
`VotingThreshold.evaluateVote collectiveContractArt36Rule`. -/
theorem collectiveContractVote_agrees_with_evaluateVote (v : CollectiveContractVote.Vote) :
    let res := evaluateVote collectiveContractArt36Rule ⟨v.total, 0, v.present, v.yes⟩
    (CollectiveContractVote.assess (some v) = none ↔ res = none) ∧
    (CollectiveContractVote.assess (some v) = some true ↔ res = some .approved) ∧
    (CollectiveContractVote.assess (some v) = some false ↔
      res = some .quorumNotMet ∨ res = some .rejected) := by
  dsimp only
  unfold CollectiveContractVote.assess evaluateVote collectiveContractArt36Rule
    VoteRule.valid VoteRule.hasQuorum VoteRule.hasApproval Tally.valid Tally.eligibleTotal
    atLeastTwoThirds atLeastHalf RatioThreshold.valid RatioThreshold.meets
  dsimp only
  simp only [Nat.sub_zero, Nat.zero_le, decide_true, Bool.true_and, Nat.one_mul]
  by_cases hv : 0 < v.total ∧ v.present ≤ v.total ∧ v.yes ≤ v.present
  · have h1 : 1 ≤ v.total := by omega
    by_cases hq : 2 * v.total ≤ 3 * v.present <;>
    by_cases hy : v.total ≤ 2 * v.yes <;>
    simp [hv, h1, hq, hy]
  · simp [hv]

/-! ## 5. Constitutional & Election Law Bridge -/

/-- Internal kernel `VoteRule` for PRC Constitution (2018-03-11 Amend.) Art. 64(1) +
*Rules of Procedure for the National People's Congress* (2021-03-11 Amend., eff. 2021-03-12)
Art. 4. Kept `private` so public callers must go through `evaluateConstitutionAmendmentArt64`
with `excluded := 0` (全体代表, no statutory deduction). -/
private def constitutionAmendmentArt64Rule : VoteRule :=
  { quorum := some atLeastTwoThirds
    approval := atLeastTwoThirds
    approvalBase := .totalEligible
    minTotal := 1
    minPresent := 0 }

/-- Internal kernel `VoteRule` for PRC Constitution (2018-03-11 Amend.) Art. 64(2) +
*Rules of Procedure for the National People's Congress* (2021-03-11 Amend., eff. 2021-03-12)
Art. 4. Kept `private` so public callers must go through `evaluateNpcOrdinaryStatuteArt64`
with `excluded := 0` (全体代表, no statutory deduction). -/
private def npcOrdinaryStatuteArt64Rule : VoteRule :=
  { quorum := some atLeastTwoThirds
    approval := strictHalf
    approvalBase := .totalEligible
    minTotal := 1
    minPresent := 0 }

/-- Evaluate a constitutional amendment vote under PRC Constitution (2018-03-11 Amend.) Art. 64(1)
combined with *Rules of Procedure for the National People's Congress* (《全国人民代表大会议事规则》,
2021-03-11 Amend., eff. 2021-03-12) Art. 4: accepts strictly three counts (`total`, `present`, `yes`)
with `excluded := 0`, fixing both the `≥ 2/3` attendance quorum and the `≥ 2/3` passage threshold
to all NPC deputies (全体代表). Assumes the Art. 64(1) proposal prerequisite (NPCSC or `≥ 1/5` of
deputies) is externally verified. -/
def evaluateConstitutionAmendmentArt64 (total present yes : Nat) : Option VoteOutcome :=
  evaluateVote constitutionAmendmentArt64Rule
    { total := total, excluded := 0, present := present, yes := yes }

/-- Evaluate an ordinary statute / bill vote under PRC Constitution (2018-03-11 Amend.) Art. 64(2)
combined with *Rules of Procedure for the National People's Congress* (2021-03-11 Amend.,
eff. 2021-03-12) Art. 4: accepts strictly three counts (`total`, `present`, `yes`) with
`excluded := 0`, fixing both the `≥ 2/3` attendance quorum and the `> 1/2` passage threshold
to all NPC deputies (全体代表). -/
def evaluateNpcOrdinaryStatuteArt64 (total present yes : Nat) : Option VoteOutcome :=
  evaluateVote npcOrdinaryStatuteArt64Rule
    { total := total, excluded := 0, present := present, yes := yes }

/-- Exact specification of `evaluateConstitutionAmendmentArt64`: both attendance (`≥ 2/3`) and
approval (`≥ 2/3`) are measured strictly against all `total` NPC deputies without deduction. -/
theorem evaluateConstitutionAmendmentArt64_approved_iff (total present yes : Nat) :
    evaluateConstitutionAmendmentArt64 total present yes = some .approved ↔
      1 ≤ total ∧ present ≤ total ∧ yes ≤ present ∧
        2 * total ≤ 3 * present ∧ 2 * total ≤ 3 * yes := by
  unfold evaluateConstitutionAmendmentArt64
  rw [evaluateVote_approved_iff]
  have hrv : constitutionAmendmentArt64Rule.valid = true := by decide
  simp only [hrv, true_and]
  unfold constitutionAmendmentArt64Rule VoteRule.hasQuorum VoteRule.hasApproval
    Tally.valid Tally.eligibleTotal atLeastTwoThirds RatioThreshold.meets
  dsimp only
  simp only [Nat.sub_zero, Nat.zero_le, decide_true, Bool.true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, _, _, hp, hy⟩, hq, ha⟩
    exact ⟨h1, hp, hy, hq, ha⟩
  · rintro ⟨h1, hp, hy, hq, ha⟩
    exact ⟨⟨h1, trivial, by omega, hp, hy⟩, hq, ha⟩

/-- Exact specification of `evaluateNpcOrdinaryStatuteArt64`: both attendance (`≥ 2/3`) and
approval (`> 1/2`) are measured strictly against all `total` NPC deputies without deduction. -/
theorem evaluateNpcOrdinaryStatuteArt64_approved_iff (total present yes : Nat) :
    evaluateNpcOrdinaryStatuteArt64 total present yes = some .approved ↔
      1 ≤ total ∧ present ≤ total ∧ yes ≤ present ∧
        2 * total ≤ 3 * present ∧ total < 2 * yes := by
  unfold evaluateNpcOrdinaryStatuteArt64
  rw [evaluateVote_approved_iff]
  have hrv : npcOrdinaryStatuteArt64Rule.valid = true := by decide
  simp only [hrv, true_and]
  unfold npcOrdinaryStatuteArt64Rule VoteRule.hasQuorum VoteRule.hasApproval
    Tally.valid Tally.eligibleTotal atLeastTwoThirds strictHalf RatioThreshold.meets
  dsimp only
  simp only [Nat.sub_zero, Nat.zero_le, decide_true, Bool.true_and, decide_eq_true_eq, Nat.one_mul]
  constructor
  · rintro ⟨⟨h1, _, _, hp, hy⟩, hq, ha⟩
    exact ⟨h1, hp, hy, hq, ha⟩
  · rintro ⟨h1, hp, hy, hq, ha⟩
    exact ⟨⟨h1, trivial, by omega, hp, hy⟩, hq, ha⟩

/-- Universal constitutional dominance theorem (Constitution Art. 64 + NPC Rules of Procedure
Art. 4): for any three counts (`total`, `present`, `yes`) with denominator fixed to all NPC
deputies, approving a constitutional amendment (`≥ 2/3` attendance and `≥ 2/3` of all deputies)
strictly approves an ordinary statute (`≥ 2/3` attendance and `> 1/2` of all deputies). -/
theorem constitution_amendment_implies_ordinary_statute (total present yes : Nat)
    (h : evaluateConstitutionAmendmentArt64 total present yes = some .approved) :
    evaluateNpcOrdinaryStatuteArt64 total present yes = some .approved := by
  unfold evaluateConstitutionAmendmentArt64 at h
  unfold evaluateNpcOrdinaryStatuteArt64
  rw [evaluateVote_approved_iff] at h ⊢
  rcases h with ⟨_, ht, hq, ha⟩
  have hpos : 0 < ({ total := total, excluded := 0, present := present, yes := yes } : Tally).eligibleTotal := by
    unfold Tally.valid at ht
    rw [decide_eq_true_eq] at ht
    exact ht.2.2.1
  refine ⟨by decide, ht, hq, ?_⟩
  unfold VoteRule.hasApproval constitutionAmendmentArt64Rule at ha
  unfold VoteRule.hasApproval npcOrdinaryStatuteArt64Rule
  exact (canonical_threshold_hierarchy hpos).2.1 ha

/-- *Local Organic Law* (2022-03-11 Amend.) Art. 27(1) × Art. 29(3) standing-committee
differential-election candidate excess band `[1/10, 1/5]`. -/
def localOrgArt27Band : ExcessRatioBand := ⟨1, 10, 1, 5⟩

/-- *PLA Election Measures* (2021-04-29 Amend.) Art. 19(2) congress differential-election
candidate excess band `[1/5, 1/2]`. -/
def plaElectionArt19Band : ExcessRatioBand := ⟨1, 5, 1, 2⟩

/-- Verbatim universal equivalence between `NationalZ3Discoveries.localOrgStandingCommitteeValid`
and `localOrgArt27Band.satisfiedBy`. -/
theorem localOrgArt27_iff_band (seats excess : Nat) :
    localOrgStandingCommitteeValid seats excess ↔ localOrgArt27Band.satisfiedBy seats excess := by
  unfold localOrgStandingCommitteeValid ExcessRatioBand.satisfiedBy localOrgArt27Band
  simp only [Nat.one_mul]

/-- Verbatim universal equivalence between `NationalZ3Discoveries.plaCongressElectionValid`
(expressed as `candidates = seats + excess`) and `plaElectionArt19Band.satisfiedBy`. -/
theorem plaElectionArt19_iff_band (seats excess : Nat) :
    plaCongressElectionValid seats (seats + excess) ↔
      plaElectionArt19Band.satisfiedBy seats excess := by
  unfold plaCongressElectionValid ExcessRatioBand.satisfiedBy plaElectionArt19Band
  dsimp only
  omega

/-- Direct kernel derivation of `localOrg_art27_art29_small_seats_unsat` (`1 ≤ seats ≤ 4`):
immediately follows from universal `excess_unsat_when_upper_below_one`.
(Bridge re-derivation of an already-registered `NationalZ3Discoveries` finding; 不作为独立新条目入库。) -/
theorem localOrgArt27_small_seats_unsat_via_kernel (seats : Nat)
    (hLo : 1 ≤ seats) (hHi : seats ≤ 4) :
    ∀ excess : Nat, ¬ localOrgStandingCommitteeValid seats excess := by
  intro e
  rw [localOrgArt27_iff_band]
  exact excess_unsat_when_upper_below_one localOrgArt27Band seats (by decide) (by omega)
    (by unfold localOrgArt27Band; dsimp only; omega) e

/-- Direct kernel derivation of `plaElection_art19_one_seat_unsat` (`seats = 1`) and
`plaElection_art19_two_seats_unique` (`seats = 2`, unique `excess = 1`, i.e., `3` candidates).
(Bridge re-derivation of already-registered `NationalZ3Discoveries` findings; 不作为独立新条目入库。) -/
theorem plaElectionArt19_one_unsat_and_two_unique_via_kernel :
    (∀ excess : Nat, ¬ plaElectionArt19Band.satisfiedBy 1 excess) ∧
    (∀ excess : Nat, plaElectionArt19Band.satisfiedBy 2 excess ↔ excess = 1) := by
  refine ⟨?_, ?_⟩
  · exact excess_unsat_when_upper_below_one plaElectionArt19Band 1 (by decide) (by decide) (by decide)
  · exact excess_unique_when_bounds_equal plaElectionArt19Band 2 (by decide) (by decide) (by decide)

/-! ## 6. Cross-Department Concrete Regression Suite -/

/-- Anti-vacuity concrete regression spanning all bridged statutes plus multi-class consensus:
1. Civil Code Art. 278: area `100/80/55`, owners `90/60/45` passes `.ordinary` (68.75% area,
   75% owners) but fails `.enhanced` (area 55/80 < 3/4), while area `100/80/60` passes `.enhanced`;
2. Company Law Arts. 124 & 139: 4-director board with 3 present & 2 yes is `.rejected` (total base
   vs. present majority); 6-director listed board with all 6 related (`unrelatedTotal = 0`) OR
   4 related (`2` unrelated present < 3) returns `.referToShareholders`; 9-director listed board
   with 1 related (`8` unrelated total) and `4` unrelated present (`3 ≤ 4 ≤ 8/2`) returns
   `.quorumNotMet` (distinct from `.referToShareholders`); `6` total / `3` related / `3` present /
   `2` yes returns `.boardApproved`; `9` total / `2` related / `5` present / `3` yes returns
   `.boardRejected` (all 4 valid outcomes);
3. Bankruptcy Law Art. 62 (`quarter 400 [100] = some true`, `quarter 400 [99] = some false`) &
   multi-class `evaluateAllClasses` consensus (passes when all classes approve, rejects if one fails);
4. Collective Contract Art. 36(2): `90/60/44 → rejected`, `90/60/45 → approved`, `90/59/59 → quorumNotMet`;
5. Constitution Art. 64 + NPC Rules of Procedure Art. 4 (fixed all-deputy denominator, no
   deduction): for `12` deputies / `8` present (`2/3` quorum met) / `6` yes, ordinary statute is
   `.rejected` (`6/12` fails strict majority, whereas `7/12` passes `.approved`; contrasting with
   generic kernel `evaluateVote`, where setting `excluded := 2` turns `6/10` into `.approved`);
   for `2,980` NPC deputies, `1,500` present (`3*1500 = 4500 < 5960`) returns `.quorumNotMet` even
   if all `1,500` vote yes; with `2,980` present, `1,490` fails both, `1,491` passes ordinary
   statute only, `1,986` fails amendment, `1,987` passes both;
6. Election Law bands: `localOrgArt27Band` min/max excess at `seats = 4` (`1 > 0`, unsat) vs.
   `seats = 5` (`1 ≤ 1`, unique `excess = 1`). -/
theorem statutory_voting_concrete_regression :
    -- 1. Civil Code Art. 278 dual-metric ordinary vs. enhanced
    evaluateDualVote (ownersArt278Rule .ordinary) (ownersArt278Rule .ordinary)
      ⟨100, 0, 80, 55⟩ ⟨90, 0, 60, 45⟩ = some .approved ∧
    evaluateDualVote (ownersArt278Rule .enhanced) (ownersArt278Rule .enhanced)
      ⟨100, 0, 80, 55⟩ ⟨90, 0, 60, 45⟩ = some .rejected ∧
    evaluateDualVote (ownersArt278Rule .enhanced) (ownersArt278Rule .enhanced)
      ⟨100, 0, 80, 60⟩ ⟨90, 0, 60, 45⟩ = some .approved ∧
    -- 2. Company Law Arts. 124 & 139 board & related-director recusal (all 4 valid outcomes)
    evaluateVote companyOrdinaryBoardRule ⟨4, 0, 3, 2⟩ = some .rejected ∧
    evaluateVote companyOrdinaryBoardRule ⟨4, 0, 3, 3⟩ = some .approved ∧
    evaluateArt139ListedRecusal ⟨6, 6, 0, 0⟩ = some .referToShareholders ∧
    evaluateArt139ListedRecusal ⟨6, 4, 2, 2⟩ = some .referToShareholders ∧
    evaluateArt139ListedRecusal ⟨9, 1, 4, 4⟩ = some .quorumNotMet ∧
    evaluateArt139ListedRecusal ⟨6, 3, 3, 2⟩ = some .boardApproved ∧
    evaluateArt139ListedRecusal ⟨9, 2, 5, 3⟩ = some .boardRejected ∧
    -- 3. Bankruptcy Art. 62 quarter + multi-class consensus
    Bankruptcy.Meeting.quarter 400 [100] = some true ∧
    Bankruptcy.Meeting.quarter 400 [99] = some false ∧
    evaluateAllClasses
      [(ownersArt278Rule .ordinary, ⟨100, 0, 80, 55⟩),
       (companyOrdinaryBoardRule, ⟨5, 0, 4, 3⟩)] = some .approved ∧
    evaluateAllClasses
      [(ownersArt278Rule .ordinary, ⟨100, 0, 80, 55⟩),
       (companyOrdinaryBoardRule, ⟨4, 0, 3, 2⟩)] = some .rejected ∧
    -- 4. Collective Contract Art. 36(2)
    evaluateVote collectiveContractArt36Rule ⟨90, 0, 60, 44⟩ = some .rejected ∧
    evaluateVote collectiveContractArt36Rule ⟨90, 0, 60, 45⟩ = some .approved ∧
    evaluateVote collectiveContractArt36Rule ⟨90, 0, 59, 59⟩ = some .quorumNotMet ∧
    -- 5. Constitution Art. 64 + NPC Rules of Procedure Art. 4 (fixed all-deputy denominator)
    evaluateNpcOrdinaryStatuteArt64 12 8 6 = some .rejected ∧
    evaluateNpcOrdinaryStatuteArt64 12 8 7 = some .approved ∧
    evaluateConstitutionAmendmentArt64 12 8 7 = some .rejected ∧
    evaluateConstitutionAmendmentArt64 12 8 8 = some .approved ∧
    -- Generic kernel continues to support denominator exclusion (6/12 rejected vs. 6/10 approved)
    evaluateVote
      { quorum := some atLeastTwoThirds, approval := strictHalf,
        approvalBase := .totalEligible, minTotal := 1, minPresent := 0 }
      ⟨12, 0, 8, 6⟩ = some .rejected ∧
    evaluateVote
      { quorum := some atLeastTwoThirds, approval := strictHalf,
        approvalBase := .totalEligible, minTotal := 1, minPresent := 0 }
      ⟨12, 2, 8, 6⟩ = some .approved ∧
    evaluateNpcOrdinaryStatuteArt64 2980 1500 1500 = some .quorumNotMet ∧
    evaluateNpcOrdinaryStatuteArt64 2980 2980 1490 = some .rejected ∧
    evaluateNpcOrdinaryStatuteArt64 2980 2980 1491 = some .approved ∧
    evaluateConstitutionAmendmentArt64 2980 2980 1986 = some .rejected ∧
    evaluateConstitutionAmendmentArt64 2980 2980 1987 = some .approved ∧
    -- 6. Election excess-ratio bounds
    localOrgArt27Band.minExcess 4 = 1 ∧ localOrgArt27Band.maxExcess 4 = 0 ∧
    localOrgArt27Band.minExcess 5 = 1 ∧ localOrgArt27Band.maxExcess 5 = 1 ∧
    plaElectionArt19Band.minExcess 1 = 1 ∧ plaElectionArt19Band.maxExcess 1 = 0 ∧
    plaElectionArt19Band.minExcess 2 = 1 ∧ plaElectionArt19Band.maxExcess 2 = 1 := by
  decide

end CnLaw.Semantics.StatutoryVoting
