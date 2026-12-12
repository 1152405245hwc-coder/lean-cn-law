/-!
# 全国 300 部现行法律语义体检（部门 1–2：宪法与宪法相关法）纯 Lean 4 形式化证明

本模块对 `reports/national_300_semantic_audit/01_constitution.md`（1 项）与
`02_constitutional_related.md`（44 项，其中 4 项已由 `NationalSweepDiscoveries.lean` 或
`NationalZ3Discoveries.lean` 证成并在 `proof_index_part_a.json` 中交叉索引）中
全部 **11 项待证高优先级疑似立法技术瑕疵**及 **25 项可严格形式化的标准待复核条目**
（共 **36 项全新候选条目**）给出纯 Lean 4.36.0 形式化模型、反例见证、全称刻画与修法补丁证明。

全部证明严格遵循纯内核铁律：零 Mathlib、零 `sorry`、零 `admit`、零 `native_decide`、
零 `set_option maxRecDepth`、零自定义 `axiom`、零编译告警，仅依赖标准逻辑公理
`{propext, Classical.choice, Quot.sound}`。
-/

namespace CnLaw.Findings.NationalAudit.Constitutional

/-! ## 一、《宪法》第 80 条 × 第 89 条第（十六）项：国务院决定部分地区紧急状态的宣布主体衔接空白 (`352165f06786`) -/

inductive EmergencyScope where
  | nationalOrProvincial
  | partialWithinProvince
  deriving DecidableEq, Repr

inductive EmergencyOrgan where
  | npc
  | npcStandingCommittee
  | stateCouncil
  deriving DecidableEq, Repr

def emergencyDecisionOrgan : EmergencyScope → EmergencyOrgan
  | .nationalOrProvincial  => .npcStandingCommittee
  | .partialWithinProvince => .stateCouncil

/-- 《宪法》第 80 条字面仅将国家主席宣布进入紧急状态的依据限定为全国人大及其常委会决定。 -/
def presidentArt80CanProclaim : EmergencyOrgan → Bool
  | .npc                  => true
  | .npcStandingCommittee => true
  | .stateCouncil         => false

def emergencyProclaimerLiteral (scope : EmergencyScope) : Option EmergencyOrgan :=
  if presidentArt80CanProclaim (emergencyDecisionOrgan scope) then some .npc else none

theorem constitution_art80_art89_partial_emergency_unproclaimed :
    emergencyDecisionOrgan .partialWithinProvince = .stateCouncil ∧
    presidentArt80CanProclaim (emergencyDecisionOrgan .partialWithinProvince) = false ∧
    emergencyProclaimerLiteral .partialWithinProvince = none := by
  decide

def emergencyProclaimerPatched (scope : EmergencyScope) : Option EmergencyOrgan :=
  match emergencyDecisionOrgan scope with
  | .npc                  => some .npc
  | .npcStandingCommittee => some .npc
  | .stateCouncil         => some .stateCouncil

theorem constitution_art80_art89_patched_all_scopes_designated (s : EmergencyScope) :
    (emergencyProclaimerPatched s).isSome = true := by
  cases s <;> decide

/-! ## 二、《监察法》层级顶层空集与复审逾期锁死（第 33、34、35、54、56、69 条） -/

/-- 监察机关四级法定层级：县级 → 市级 → 省级 → 国家监察委员会（最高层级）。 -/
inductive SupervisionLevel where
  | county
  | municipal
  | provincial
  | national
  deriving DecidableEq, Repr

def parentSupervision : SupervisionLevel → Option SupervisionLevel
  | .county     => some .municipal
  | .municipal  => some .provincial
  | .provincial => some .national
  | .national   => none

/-- 人民检察院四级法定层级：基层 → 分院/市级 → 省级 → 最高人民检察院（最高层级）。 -/
inductive ProcuratorateLevel where
  | basic
  | intermediate
  | provincial
  | supreme
  deriving DecidableEq, Repr

def parentProcuratorate : ProcuratorateLevel → Option ProcuratorateLevel
  | .basic        => some .intermediate
  | .intermediate => some .provincial
  | .provincial   => some .supreme
  | .supreme      => none

/-- `f9f590b43edd`：《监察法》第 56 条复审逾期未决锁死复核入口。
复审法定期限 30 日（一个月），但复核申请期间起算点严格依赖 `decisionReceivedAt = some d`。 -/
structure SupervisionReviewState where
  appliedAt          : Nat
  decisionReceivedAt : Option Nat
  deriving DecidableEq, Repr

def supervisionArt56CanApplyReReview (st : SupervisionReviewState) (now : Nat) : Prop :=
  ∃ d, st.decisionReceivedAt = some d ∧ d ≤ now ∧ now ≤ d + 30

/-- 只要复审机关始终未作出复审决定，无论经过多少天（即使远超 30 日审限），复核入口永不开启。 -/
theorem supervision_art56_overdue_locks_rereview (appliedAt now : Nat) :
    ¬ supervisionArt56CanApplyReReview { appliedAt := appliedAt, decisionReceivedAt := none } now := by
  rintro ⟨d, hEq, _, _⟩
  cases hEq

/-- 修法补丁：逾期 30 日未作复审决定时，允许自届满之日起 30 日内径行申请复核。 -/
def supervisionArt56PatchedCanApplyReReview (st : SupervisionReviewState) (now : Nat) : Prop :=
  supervisionArt56CanApplyReReview st now ∨
    (st.decisionReceivedAt = none ∧ st.appliedAt + 30 < now ∧ now ≤ st.appliedAt + 60)

theorem supervision_art56_patched_unblocks_on_timeout (appliedAt : Nat) :
    supervisionArt56PatchedCanApplyReReview
      { appliedAt := appliedAt, decisionReceivedAt := none } (appliedAt + 31) := by
  right
  dsimp only
  refine ⟨rfl, ?_, ?_⟩ <;> omega

/-- `3d0aa6fc8d9e`：《监察法》第 69 条申诉复查仅指向上一级监察机关，国家监委层级无上一级。 -/
def supervisionArt69ReviewOrgan (orig : SupervisionLevel) : Option SupervisionLevel :=
  parentSupervision orig

theorem supervision_art69_national_no_superior_review :
    ∀ target : SupervisionLevel, supervisionArt69ReviewOrgan .national ≠ some target := by
  intro target h
  cases h

/-- `b91653c2590a`：《监察法》第 34、35 条从宽处罚建议须报上一级监察机关批准，国家监委层级程序死锁。 -/
def supervisionArt34LeniencyApprover (organ : SupervisionLevel) : Option SupervisionLevel :=
  parentSupervision organ

theorem supervision_art34_art35_national_leniency_deadlock :
    ∀ approver : SupervisionLevel, supervisionArt34LeniencyApprover .national ≠ some approver := by
  intro approver h
  cases h

/-- `abe203794f8d`：《监察法》第 56 条复审后向上一级监察机关申请复核，国家监委层级无复核机关。 -/
def supervisionArt56ReReviewOrgan (orig : SupervisionLevel) : Option SupervisionLevel :=
  parentSupervision orig

theorem supervision_art56_national_rereview_organ_empty :
    ∀ organ : SupervisionLevel, supervisionArt56ReReviewOrgan .national ≠ some organ := by
  intro organ h
  cases h

/-- 统一修法补丁（类比第 48 条）：国家监委层级增设本级专门审查/自行批准机制后，四级均存在非空合法审批/复查/复核机关。 -/
def supervisionApexPatchedTarget (lvl : SupervisionLevel) : Option SupervisionLevel :=
  match parentSupervision lvl with
  | some p => some p
  | none   => some .national

theorem supervision_apex_patched_total (lvl : SupervisionLevel) :
    (supervisionApexPatchedTarget lvl).isSome = true := by
  cases lvl <;> decide

/-- `e56f3c2d7c7b`：《监察法》第 54 条最高检不起诉批准与国家监委复议均须“上一级人民检察院”。 -/
def supervisionArt54NonProsApprover (p : ProcuratorateLevel) : Option ProcuratorateLevel :=
  parentProcuratorate p

def supervisionArt54ReconsiderationOrgan (p : ProcuratorateLevel) : Option ProcuratorateLevel :=
  parentProcuratorate p

theorem supervision_art54_spp_both_channels_empty :
    (∀ t : ProcuratorateLevel, supervisionArt54NonProsApprover .supreme ≠ some t) ∧
    (∀ t : ProcuratorateLevel, supervisionArt54ReconsiderationOrgan .supreme ≠ some t) := by
  constructor <;> intro t h <;> cases h

def supervisionArt54PatchedOrgan (p : ProcuratorateLevel) : Option ProcuratorateLevel :=
  match parentProcuratorate p with
  | some up => some up
  | none    => some .supreme

theorem supervision_art54_patched_total (p : ProcuratorateLevel) :
    (supervisionArt54PatchedOrgan p).isSome = true := by
  cases p <;> decide

/-- `4da2c258116a`：《监察法》第 33 条限制出境覆盖“相关人员”，第 56 条复审复核仅覆盖“监察对象”。 -/
inductive SupervisionAffectedPerson where
  | investigatedSupervisionTarget
  | nonTargetRelatedPerson
  deriving DecidableEq, Repr

def supervisionArt33ExitBanApplicable : SupervisionAffectedPerson → Bool
  | .investigatedSupervisionTarget => true
  | .nonTargetRelatedPerson        => true

def supervisionArt56ReviewEligible : SupervisionAffectedPerson → Bool
  | .investigatedSupervisionTarget => true
  | .nonTargetRelatedPerson        => false

theorem supervision_art33_art56_related_person_remedy_gap :
    supervisionArt33ExitBanApplicable .nonTargetRelatedPerson = true ∧
    supervisionArt56ReviewEligible .nonTargetRelatedPerson = false := by
  decide

/-! ## 三、《缔结条约程序法》第 2、5、6、7、8、9、11、12 条：三类文书与多边条约程序缺口 -/

inductive TreatyInstrumentKind where
  | treaty
  | agreement
  | otherTreatyNature
  deriving DecidableEq, Repr

inductive TreatyApprovalTier where
  | npcRatification
  | stateCouncilApproval
  | neitherRequired
  deriving DecidableEq, Repr

def treatyArt2InScope (_k : TreatyInstrumentKind) : Bool := true

def treatyArt8Covers (k : TreatyInstrumentKind) (tier : TreatyApprovalTier) : Bool :=
  match k, tier with
  | .agreement, .stateCouncilApproval         => true
  | .otherTreatyNature, .stateCouncilApproval => true
  | _, _                                      => false

/-- `26817f14d20f`：第 9 条登记/备案仅列“协定”，遗漏无须批准核准的“其他具有条约性质的文件”。 -/
def treatyArt9CoversLiteral (k : TreatyInstrumentKind) (tier : TreatyApprovalTier) : Bool :=
  match k, tier with
  | .agreement, .neitherRequired => true
  | _, _                         => false

theorem treaty_art9_omits_other_treaty_nature_instrument :
    treatyArt2InScope .otherTreatyNature = true ∧
    treatyArt8Covers .otherTreatyNature .neitherRequired = false ∧
    treatyArt9CoversLiteral .otherTreatyNature .neitherRequired = false := by
  decide

def treatyArt9CoversPatched (k : TreatyInstrumentKind) (tier : TreatyApprovalTier) : Bool :=
  match k, tier with
  | .agreement, .neitherRequired         => true
  | .otherTreatyNature, .neitherRequired => true
  | _, _                                 => false

theorem treaty_art9_patched_covers_other_treaty_nature :
    treatyArt9CoversPatched .otherTreatyNature .neitherRequired = true := by
  rfl

/-- `bd55854f9038`：第 5、6 条谈判签署决定与代表委派仅列“条约、协定”，遗漏第 8 条要求核准的“其他具有条约性质的文件”。 -/
def treatyArt5Art6CoversLiteral : TreatyInstrumentKind → Bool
  | .treaty            => true
  | .agreement         => true
  | .otherTreatyNature => false

theorem treaty_art5_art6_omits_other_treaty_nature_requiring_art8 :
    treatyArt8Covers .otherTreatyNature .stateCouncilApproval = true ∧
    treatyArt5Art6CoversLiteral .otherTreatyNature = false := by
  decide

/-- `46e71bf5dfa6`：第 11 条“加入”区分重要多边条约（全国人大常委会决定），第 12 条“接受”一律归国务院。 -/
inductive TreatyDecisionBody where
  | npcStandingCommittee
  | stateCouncil
  deriving DecidableEq, Repr

def treatyArt11AccessionBody (isImportantArt7 : Bool) : TreatyDecisionBody :=
  if isImportantArt7 then .npcStandingCommittee else .stateCouncil

def treatyArt12AcceptanceBodyLiteral (_isImportantArt7 : Bool) : TreatyDecisionBody :=
  .stateCouncil

theorem treaty_art12_bypasses_npcsc_for_important_multilateral :
    treatyArt11AccessionBody true = .npcStandingCommittee ∧
    treatyArt12AcceptanceBodyLiteral true = .stateCouncil ∧
    treatyArt11AccessionBody true ≠ treatyArt12AcceptanceBodyLiteral true := by
  decide

def treatyArt12AcceptanceBodyPatched (isImportantArt7 : Bool) : TreatyDecisionBody :=
  if isImportantArt7 then .npcStandingCommittee else .stateCouncil

theorem treaty_art12_patched_matches_art11 (b : Bool) :
    treatyArt12AcceptanceBodyPatched b = treatyArt11AccessionBody b := by
  rfl

/-! ## 四、《全国人大常委会议事规则》第 50 条 × 《宪法》第 62、67 条 (`5d2652dc1c46`) -/

inductive StateCouncilOffice where
  | premier
  | vicePremier
  | stateCouncilor
  | minister
  | commissionChair
  | pbcGovernor
  | auditorGeneral
  | secretaryGeneral
  deriving DecidableEq, Repr

/-- 《宪法》第 62 条第（五）项、第 67 条第（九）项：闭会期间全国人大常委会仅可决定任免部长、委员会主任、审计长、秘书长（及央行行长）。 -/
def constitutionAllowsNPCSCAppoint : StateCouncilOffice → Bool
  | .premier          => false
  | .vicePremier      => false
  | .stateCouncilor   => false
  | .minister         => true
  | .commissionChair  => true
  | .pbcGovernor      => true
  | .auditorGeneral   => true
  | .secretaryGeneral => true

/-- 《全国人大常委会议事规则》第 50 条字面将副总理、国务委员列入“常务委员会决定任免”的公布范围。 -/
def npcscRulesArt50ListsLiteral : StateCouncilOffice → Bool
  | .premier          => false
  | .vicePremier      => true
  | .stateCouncilor   => true
  | .minister         => true
  | .commissionChair  => true
  | .pbcGovernor      => true
  | .auditorGeneral   => true
  | .secretaryGeneral => true

theorem npcscRules_art50_conflicts_with_constitution_art62_art67 :
    (npcscRulesArt50ListsLiteral .vicePremier = true ∧
      constitutionAllowsNPCSCAppoint .vicePremier = false) ∧
    (npcscRulesArt50ListsLiteral .stateCouncilor = true ∧
      constitutionAllowsNPCSCAppoint .stateCouncilor = false) := by
  decide

def npcscRulesArt50Patched : StateCouncilOffice → Bool
  | .premier          => false
  | .vicePremier      => false
  | .stateCouncilor   => false
  | .minister         => true
  | .commissionChair  => true
  | .pbcGovernor      => true
  | .auditorGeneral   => true
  | .secretaryGeneral => true

theorem npcscRules_art50_patched_matches_constitution (o : StateCouncilOffice) :
    npcscRulesArt50Patched o = constitutionAllowsNPCSCAppoint o := by
  cases o <;> rfl

/-! ## 五、《城市居民委员会组织法》第 19、23、24、26、28、47 条 -/

/-- `940fa33b7e37`：全体居委会成员依第 23 条同时去职后（`incumbents = 0`），第 26、28 条将居民会议召集权
专属于居民委员会，导致第 24 条补选永远无法启动的严格可达性死锁。 -/
inductive UrbanCommStepLiteral : Nat → Nat → Prop where
  | byElection (n k : Nat) (hConv : n > 0) (hPos : k > 0) :
      UrbanCommStepLiteral n (n + k)
  | terminateMembers (n m : Nat) (hLe : m ≤ n) :
      UrbanCommStepLiteral n (n - m)

inductive UrbanCommReachableLiteral : Nat → Nat → Prop where
  | refl (n : Nat) : UrbanCommReachableLiteral n n
  | step {a b c : Nat} :
      UrbanCommReachableLiteral a b → UrbanCommStepLiteral b c → UrbanCommReachableLiteral a c

/-- 严格不变式定理：从全体去职状态（`0` 名在任成员）出发，任意有限步法定转移后在任成员数恒为 `0`。 -/
theorem urbanComm_art26_zero_incumbents_deadlock (n : Nat) :
    UrbanCommReachableLiteral 0 n → n = 0 := by
  intro h
  induction h with
  | refl => rfl
  | step _ hStep ih =>
    subst ih
    cases hStep with
    | byElection _ hConv _ => omega
    | terminateMembers m hLe => omega

/-- 修法补丁：当全体去职（`n = 0`）时，允许街道办事处/选举委员会代行召集补选，恢复正人数可达性。 -/
inductive UrbanCommStepPatched : Nat → Nat → Prop where
  | byElection (n k : Nat) (hPos : k > 0) : UrbanCommStepPatched n (n + k)
  | terminateMembers (n m : Nat) (hLe : m ≤ n) : UrbanCommStepPatched n (n - m)

theorem urbanComm_art26_patched_recovers_from_zero (k : Nat) (hk : k > 0) :
    UrbanCommStepPatched 0 k := by
  simpa using UrbanCommStepPatched.byElection 0 k hk

/-- `9d6b91b2a714`：第 19 条多席位差额选举中，过半数候选人数可严格超过应选名额（5 席、6 人、100 选民）。 -/
def urbanCommWitnessVotes : List Nat := [84, 83, 83, 83, 83, 84]

theorem urbanComm_art19_over_majority_exceeds_seats :
    urbanCommWitnessVotes.length = 6 ∧
    urbanCommWitnessVotes.foldl (· + ·) 0 ≤ 5 * 100 ∧
    urbanCommWitnessVotes.all (fun v => decide (2 * v > 100)) = true ∧
    urbanCommWitnessVotes.length > 5 := by
  decide

/-- `2bea14772f1d`：第 47 条将适用范围扩至县、乡、镇、林区等，但第 35、38、40、43 条审计/投诉/经费主体仅列市辖区与街道办事处。 -/
inductive ResidentCommLocation where
  | urbanDistrictWithStreetOffice
  | townshipOrTown
  | forestOrReclamationArea
  deriving DecidableEq, Repr

def urbanCommArt47Applies (_loc : ResidentCommLocation) : Bool := true

def urbanCommHasDistrictOrStreetOffice : ResidentCommLocation → Bool
  | .urbanDistrictWithStreetOffice => true
  | .townshipOrTown                => false
  | .forestOrReclamationArea       => false

theorem urbanComm_art47_nonurban_organ_gap :
    (urbanCommArt47Applies .townshipOrTown = true ∧
      urbanCommHasDistrictOrStreetOffice .townshipOrTown = false) ∧
    (urbanCommArt47Applies .forestOrReclamationArea = true ∧
      urbanCommHasDistrictOrStreetOffice .forestOrReclamationArea = false) := by
  decide

/-! ## 六、《立法法》第 81、91、95、108–113、118 条 -/

/-- `dc529f08f406`：第 108 条第（一）项将全国人大常委会批准的自治条例撤销权专属全国人大，
第 112 条第 3 款却统一提请全国人大常委会审议决定撤销。 -/
inductive NormativeDocKind where
  | adminRegulation
  | localRegulation
  | autonomousRegApprovedByNPCSC
  | supervisionRegulation
  deriving DecidableEq, Repr

inductive RevocationAuthority where
  | npc
  | npcStandingCommittee
  deriving DecidableEq, Repr

def legislationArt108Authority : NormativeDocKind → Option RevocationAuthority
  | .adminRegulation              => some .npcStandingCommittee
  | .localRegulation              => some .npcStandingCommittee
  | .autonomousRegApprovedByNPCSC => some .npc
  | .supervisionRegulation        => none

def legislationArt112TargetLiteral : NormativeDocKind → Option RevocationAuthority
  | .adminRegulation              => some .npcStandingCommittee
  | .localRegulation              => some .npcStandingCommittee
  | .autonomousRegApprovedByNPCSC => some .npcStandingCommittee
  | .supervisionRegulation        => none

theorem legislation_art112_autonomous_reg_authority_conflict :
    legislationArt108Authority .autonomousRegApprovedByNPCSC = some .npc ∧
    legislationArt112TargetLiteral .autonomousRegApprovedByNPCSC = some .npcStandingCommittee ∧
    legislationArt112TargetLiteral .autonomousRegApprovedByNPCSC ≠
      legislationArt108Authority .autonomousRegApprovedByNPCSC := by
  decide

def legislationArt112TargetPatched : NormativeDocKind → Option RevocationAuthority
  | .adminRegulation              => some .npcStandingCommittee
  | .localRegulation              => some .npcStandingCommittee
  | .autonomousRegApprovedByNPCSC => some .npc
  | .supervisionRegulation        => some .npcStandingCommittee

theorem legislation_art112_patched_matches_art108 :
    legislationArt112TargetPatched .autonomousRegApprovedByNPCSC =
      legislationArt108Authority .autonomousRegApprovedByNPCSC := by
  rfl

/-- `bc6d115eef34`：第 118 条要求监察法规报全国人大常委会备案，但未受第 109 条 30 日期限与第 108/110–112 条审撤通道覆盖。 -/
def legislationArt118RequiresFiling : NormativeDocKind → Bool
  | .supervisionRegulation => true
  | _                      => false

def legislationArt109Has30DayDeadline : NormativeDocKind → Bool
  | .adminRegulation              => true
  | .localRegulation              => true
  | .autonomousRegApprovedByNPCSC => true
  | .supervisionRegulation        => false

theorem legislation_art118_supervision_reg_review_and_deadline_gap :
    legislationArt118RequiresFiling .supervisionRegulation = true ∧
    legislationArt109Has30DayDeadline .supervisionRegulation = false ∧
    legislationArt108Authority .supervisionRegulation = none ∧
    legislationArt112TargetLiteral .supervisionRegulation = none := by
  decide

/-- `ff5c394ed65d`：第 81 条仅对“认为不抵触”设 4 个月批准期限，对“认为抵触”作不批准决定无任何期限。 -/
def legislationArt81OverdueLiteral (isConsistent : Bool) (elapsedMonths : Nat) : Prop :=
  isConsistent = true ∧ elapsedMonths > 4

theorem legislation_art81_inconsistent_no_deadline (elapsedMonths : Nat) :
    ¬ legislationArt81OverdueLiteral false elapsedMonths := by
  intro h
  cases h.1

def legislationArt81OverduePatched (_isConsistent : Bool) (elapsedMonths : Nat) : Prop :=
  elapsedMonths > 4

theorem legislation_art81_patched_bounds_both_branches (b : Bool) (m : Nat) (hm : m > 4) :
    legislationArt81OverduePatched b m :=
  hm

/-- `0da2e1624f3a`：第 91 条部门规章制定主体包含央行、审计署与直属机构，第 95 条仅列部务会议/委员会会议。 -/
inductive DeptRulemaker where
  | ministry
  | commission
  | peoplesBankOfChina
  | auditOffice
  | directAdminAgency
  deriving DecidableEq, Repr

def legislationArt91Empowered (_d : DeptRulemaker) : Bool := true

def legislationArt95HasListedMeeting : DeptRulemaker → Bool
  | .ministry           => true
  | .commission         => true
  | .peoplesBankOfChina => false
  | .auditOffice        => false
  | .directAdminAgency  => false

theorem legislation_art95_omits_non_ministry_meetings :
    legislationArt91Empowered .peoplesBankOfChina = true ∧
    legislationArt95HasListedMeeting .peoplesBankOfChina = false ∧
    legislationArt95HasListedMeeting .auditOffice = false ∧
    legislationArt95HasListedMeeting .directAdminAgency = false := by
  decide

/-- `8fff04a70ce3`：第 110 条区分国家机关“审查要求”（第 1 款）与“审查建议”（第 2 款），第 113 条反馈义务仅覆盖后者。 -/
inductive ReviewFilingChannel where
  | art110Para1Request
  | art110Para2Suggestion
  deriving DecidableEq, Repr

def legislationArt113FeedbackDutyLiteral : ReviewFilingChannel → Bool
  | .art110Para1Request    => false
  | .art110Para2Suggestion => true

theorem legislation_art113_omits_art110_para1_request :
    legislationArt113FeedbackDutyLiteral .art110Para1Request = false ∧
    legislationArt113FeedbackDutyLiteral .art110Para2Suggestion = true := by
  decide

/-! ## 七、《村民委员会组织法》（2025 修正）第 50 条：施行日冲突 (`474533b7890f`) -/

/-- 以 2025 年 10 月 28 日公布日为第 0 日，2026 年 1 月 1 日修订施行日为第 65 日（10 月余 3 日 + 11 月 30 日 + 12 月 31 日 + 1 日 = 65 日）。 -/
def villagerOrgPromulgationDay : Nat := 0
def villagerOrgEffectiveDay : Nat := 65

def villagerOrgArt50EffectiveLiteral (day : Nat) : Bool := decide (day ≥ villagerOrgPromulgationDay)
def villagerOrgRevisionEffective (day : Nat) : Bool := decide (day ≥ villagerOrgEffectiveDay)

theorem villagerOrg_art50_date_conflict_window (day : Nat) (hHi : day < 65) :
    villagerOrgArt50EffectiveLiteral day = true ∧
    villagerOrgRevisionEffective day = false := by
  unfold villagerOrgArt50EffectiveLiteral villagerOrgRevisionEffective
    villagerOrgPromulgationDay villagerOrgEffectiveDay
  simp only [decide_eq_true_eq, decide_eq_false_iff_not]
  omega

theorem villagerOrg_art50_conflict_witness_day30 :
    villagerOrgArt50EffectiveLiteral 30 ≠ villagerOrgRevisionEffective 30 := by
  decide

/-! ## 八、选举与代表制度精确算术与机构层级缺口（《军选办法》《选举法》《地方组织法》《代表法》） -/

/-- 间接选举 / 军人代表大会 `[1/5, 1/2]` 差额条件（精确整数不等式）。 -/
def diffRatioValid (seats cands : Nat) : Prop :=
  6 * seats ≤ 5 * cands ∧ 2 * cands ≤ 3 * seats

def diffRatioOverMax (seats cands : Nat) : Prop :=
  2 * cands > 3 * seats

/-- `9a37cbf1e3f2`（《军选办法》第 20 条）与 `cb8d64e5a08e`（《选举法》第 32 条）：
法条仅覆盖“符合差额比例”与“超过最高差额比例”，严格遗漏“低于最低差额比例”（`5 * cands < 6 * seats`）。 -/
theorem plaElection_art20_under_minimum_unhandled (seats cands : Nat) (hUnder : 5 * cands < 6 * seats) :
    ¬ diffRatioValid seats cands ∧ ¬ diffRatioOverMax seats cands := by
  unfold diffRatioValid diffRatioOverMax
  omega

theorem plaElection_art20_witness_2seats_2cands :
    ¬ diffRatioValid 2 2 ∧ ¬ diffRatioOverMax 2 2 :=
  plaElection_art20_under_minimum_unhandled 2 2 (by omega)

theorem election_art32_witness_10seats_11cands :
    ¬ diffRatioValid 10 11 ∧ ¬ diffRatioOverMax 10 11 :=
  plaElection_art20_under_minimum_unhandled 10 11 (by omega)

/-- 修法补丁：增补“低于最低差额比例时继续补提名”分支后，对任意 `(seats, cands)` 形成完备三分。 -/
def diffRatioUnderMin (seats cands : Nat) : Prop :=
  5 * cands < 6 * seats

theorem election_diffRatio_patched_exhaustive (seats cands : Nat) :
    diffRatioUnderMin seats cands ∨ diffRatioValid seats cands ∨ diffRatioOverMax seats cands := by
  unfold diffRatioUnderMin diffRatioValid diffRatioOverMax
  omega

/-- `84f1e7aeb942`：《地方组织法》第 27 条仅列“符合差额数”与“超过差额数”，遗漏“少于差额数”。 -/
theorem localOrg_art27_under_required_diff_unhandled (required nominated : Nat)
    (hUnder : nominated < required) :
    ¬ (nominated = required) ∧ ¬ (nominated > required) := by
  omega

/-- `3c0aba714772`（《选举法》第 45 条）与 `788f6ed86d42`（《军选办法》第 30 条）：
直接选举另行选举当选要件为“得票最多（严格多于对手）且不少于选票的三分之一”。 -/
def byElectionWins (myVotes otherVotes totalBallots : Nat) : Prop :=
  myVotes > otherVotes ∧ 3 * myVotes ≥ totalBallots

theorem election_art45_tie_above_one_third_no_winner :
    3 * 30 ≥ 90 ∧ ¬ byElectionWins 30 30 90 := by
  unfold byElectionWins
  omega

theorem election_art45_all_below_one_third_no_winner (vA vB total : Nat)
    (hA : 3 * vA < total) (hB : 3 * vB < total) :
    ¬ byElectionWins vA vB total ∧ ¬ byElectionWins vB vA total := by
  unfold byElectionWins
  omega

theorem plaElection_art30_witness_10ballots_3votes_no_winner :
    ¬ byElectionWins 3 3 10 := by
  unfold byElectionWins
  omega

/-- `f8e658801235`：《选举法》第 35 条第 1 款禁止“参加选举的公民”接受境外资助，第 2 款后果仅针对候选人。 -/
inductive ElectionActor where
  | voter
  | candidate
  deriving DecidableEq, Repr

def electionArt35Prohibits (_a : ElectionActor) : Bool := true

def electionArt35SanctionCovers : ElectionActor → Bool
  | .voter     => false
  | .candidate => true

theorem election_art35_voter_funding_sanction_gap :
    electionArt35Prohibits .voter = true ∧ electionArt35SanctionCovers .voter = false := by
  decide

/-- `b1a9a652cb13`：《地方组织法》第 51 × 55 条：常委会主任缺位时，推选代理主任须召开常委会会议，
但第 51 条仅授权主任召集，形成可达性死锁。 -/
inductive StandingCommStepLiteral : Bool → Bool → Prop where
  | electActingChair (chairPresent : Bool) (hConv : chairPresent = true) :
      StandingCommStepLiteral chairPresent true
  | chairBecomesVacant (chairPresent : Bool) :
      StandingCommStepLiteral chairPresent false

inductive StandingCommReachableLiteral : Bool → Bool → Prop where
  | refl (b : Bool) : StandingCommReachableLiteral b b
  | step {a b c : Bool} :
      StandingCommReachableLiteral a b → StandingCommStepLiteral b c → StandingCommReachableLiteral a c

theorem localOrg_art51_art55_chair_vacancy_deadlock (b : Bool) :
    StandingCommReachableLiteral false b → b = false := by
  intro h
  induction h with
  | refl => rfl
  | step _ hStep ih =>
    subst ih
    cases hStep with
    | electActingChair hConv => cases hConv
    | chairBecomesVacant => rfl

/-- 地方各级行政建制及其是否设立本级人大常委会的宪法/组织法事实。 -/
inductive LocalCongressLevel where
  | provincial
  | municipal
  | county
  | township
  deriving DecidableEq, Repr

def hasLocalStandingCommittee : LocalCongressLevel → Bool
  | .provincial => true
  | .municipal  => true
  | .county     => true
  | .township   => false

/-- `c4beb5e6e154`：《地方组织法》第 71 条未限“县级以上”，在乡级既无本级常委会亦无第 70 条所列组成部门职位。 -/
def localGovHasArt71Offices : LocalCongressLevel → Bool
  | .provincial => true
  | .municipal  => true
  | .county     => true
  | .township   => false

def localOrgArt71ObligationSatisfiable (lvl : LocalCongressLevel) : Bool :=
  hasLocalStandingCommittee lvl && localGovHasArt71Offices lvl

theorem localOrg_art71_township_unsatisfiable :
    localOrgArt71ObligationSatisfiable .township = false ∧
    localOrgArt71ObligationSatisfiable .county = true := by
  decide

def localOrgArt71ScopePatched (lvl : LocalCongressLevel) : Bool :=
  lvl != .township

theorem localOrg_art71_patched_always_satisfiable (lvl : LocalCongressLevel) :
    localOrgArt71ScopePatched lvl = true → localOrgArt71ObligationSatisfiable lvl = true := by
  cases lvl <;> decide

/-- `d5407a972567`：《代表法》第 39 条第 4 款乡镇代表闭会期间被限制人身自由须“立即报告乡镇人大”，
但乡镇闭会期间既非会期又无常委会。 -/
def deputyArt39CanReportImmediately (lvl : LocalCongressLevel) (inSession : Bool) : Bool :=
  inSession || hasLocalStandingCommittee lvl

theorem deputy_art39_township_recess_immediate_report_gap :
    deputyArt39CanReportImmediately .township false = false := by
  rfl

/-- `585d3bbcd547`：《代表法》第 46 条第 2 款主语为“各级人民政府”，统筹主体却仅列“本级人大常委会”。 -/
theorem deputy_art46_township_lacks_standing_committee_coordinator :
    hasLocalStandingCommittee .township = false ∧
    hasLocalStandingCommittee .county = true := by
  decide

/-! ## 九、其他宪法相关法逻辑矛盾、程序冲突与主体/前提错配 -/

/-- `274cc6000831`：《公职人员政务处分法》第 58 条第（三）项（处分不当→应当变更）与
第 59 条（事实清楚且适用法律正确→应当维持）的规范冲突。 -/
def disciplinaryArt58MustModify (appropriate : Bool) : Prop :=
  appropriate = false

def disciplinaryArt59MustUpholdLiteral (factsClear lawCorrect : Bool) : Prop :=
  factsClear = true ∧ lawCorrect = true

theorem disciplinary_art58_art59_simultaneous_modify_and_uphold :
    disciplinaryArt58MustModify false ∧ disciplinaryArt59MustUpholdLiteral true true := by
  exact ⟨rfl, ⟨rfl, rfl⟩⟩

def disciplinaryArt59MustUpholdPatched (factsClear lawCorrect appropriate : Bool) : Prop :=
  factsClear = true ∧ lawCorrect = true ∧ appropriate = true

theorem disciplinary_art58_art59_patched_disjoint (f l a : Bool) :
    ¬ (disciplinaryArt58MustModify a ∧ disciplinaryArt59MustUpholdPatched f l a) := by
  rintro ⟨hMod, _, _, hApp⟩
  rw [hMod] at hApp
  cases hApp

/-- `e8c0ab198138`：《集会游行示威法》第 9 条逾期视为许可与第 12 条法定不许可及第 27 条制止要件冲突。 -/
def assemblyDeemedPermittedLiteral (overdue : Bool) : Bool := overdue

def assemblyArt12MustDeny (prohibited : Bool) : Bool := prohibited

def assemblyArt27CanHalt (permitted : Bool) : Bool := !permitted

theorem assembly_art9_art12_art27_prohibited_overdue_clash :
    assemblyArt12MustDeny true = true ∧
    assemblyDeemedPermittedLiteral true = true ∧
    assemblyArt27CanHalt (assemblyDeemedPermittedLiteral true) = false := by
  decide

def assemblyDeemedPermittedPatched (overdue prohibited : Bool) : Bool :=
  overdue && !prohibited

theorem assembly_art9_patched_respects_art12 (overdue : Bool) :
    assemblyDeemedPermittedPatched overdue true = false ∧
    assemblyArt27CanHalt (assemblyDeemedPermittedPatched overdue true) = true := by
  cases overdue <;> decide

/-- `5f62715154e4`：《全国人大组织法》第 36 条第 2、3 款对专门委员会顾问同时配置两个任命主体且委员会无免职权。 -/
inductive AdvisorOrgan where
  | specialCommittee
  | npcStandingCommittee
  deriving DecidableEq, Repr

def npcOrgArt36CanAppoint : AdvisorOrgan → Bool
  | .specialCommittee     => true
  | .npcStandingCommittee => true

def npcOrgArt36CanRemove : AdvisorOrgan → Bool
  | .specialCommittee     => false
  | .npcStandingCommittee => true

theorem npcOrg_art36_dual_appoint_and_removal_asymmetry :
    npcOrgArt36CanAppoint .specialCommittee = true ∧
    npcOrgArt36CanAppoint .npcStandingCommittee = true ∧
    npcOrgArt36CanRemove .specialCommittee = false := by
  decide

/-- `4269737f1665`：《国家赔偿法》第 28、30 条赔偿委员会逾期不决定（超 3 个月/延长 6 个月）时，
第 30 条申诉仅针对“作出的决定”，申诉通道永久锁死。 -/
def stateCompArt30CanAppeal (decisionMadeAt : Option Nat) (now : Nat) : Prop :=
  ∃ d, decisionMadeAt = some d ∧ d ≤ now

theorem stateComp_art28_art30_overdue_blocks_appeal (now : Nat) :
    ¬ stateCompArt30CanAppeal none now := by
  rintro ⟨d, h, _⟩
  cases h

/-- `0f594a205803`：《戒严法》第 21、27、31 条：第 31 条在非戒严状态下授权立即拘留，
但第 27 条程序保障以第 21 条“戒严执勤人员”及“戒严期间”为适用前提。 -/
def martialLawArt31AllowsDetention (isMartialLaw : Bool) : Bool := !isMartialLaw
def martialLawArt27SafeguardApplies (isMartialLaw : Bool) : Bool := isMartialLaw

theorem martialLaw_art31_non_martial_detention_lacks_art27_safeguard :
    martialLawArt31AllowsDetention false = true ∧
    martialLawArt27SafeguardApplies false = false := by
  decide

/-- `6a27ed37a8e2`：《领海及毗连区法》第 14 条：首句以“船舶或者其小艇在毗连区内”作为紧追起点，
次句仅以“外国船舶是在毗连区内”触发第 13 条事由限制。 -/
def hotPursuitCanStart (motherInContiguous boatInContiguous : Bool) : Bool :=
  motherInContiguous || boatInContiguous

def hotPursuitArt13RestrictionAppliesLiteral (motherInContiguous : Bool) : Bool :=
  motherInContiguous

theorem territorialSea_art14_boat_only_bypasses_art13_restriction :
    hotPursuitCanStart false true = true ∧
    hotPursuitArt13RestrictionAppliesLiteral false = false := by
  decide

def hotPursuitArt13RestrictionAppliesPatched (motherInContiguous boatInContiguous : Bool) : Bool :=
  match motherInContiguous, boatInContiguous with
  | false, false => false
  | _, _         => true

theorem territorialSea_art14_patched_closes_boat_gap (m b : Bool) :
    hotPursuitCanStart m b = true → hotPursuitArt13RestrictionAppliesPatched m b = true := by
  cases m <;> cases b <;> decide

end CnLaw.Findings.NationalAudit.Constitutional
