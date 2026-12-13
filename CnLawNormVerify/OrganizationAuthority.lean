import CnLawNormVerify.Pilot
import CnLawNational.N.Constitutional.S035
import CnLaw.Semantics.Constitutional.Organization.Authority

/-! 2023年《立法法》第105条第1款。全国性法律就同一事项的新一般规定与旧特别规定不一致且
不能确定如何适用时的裁决权限。此为法定职权，无委托或地方辖区要件。
固定核查日为本版施行日；个案事实由调用者提供。 -/
namespace NormSemanticsPilot.OrganizationAuthority

open CnLaw CnLaw.Organization CnLaw.Semantics.Legislation CnLaw.Semantics.OrganizationAuthority

private def legislation : Snapshot :=
  ⟨"cn_02_035", "2023-03-13", CnLawNational.N.Constitutional.S035.items⟩

private def provision : Provision := ⟨"cn_02_035", "2023-03-13", ⟨105, 0⟩, "1"⟩

private def extractedWho : Option String :=
  match lookup provision legislation with
  | .found [r] => if r.kind == .power then some r.who else none
  | _ => none

private theorem source_actor : extractedWho = some "全国人民代表大会常务委员会" := by
  simp only [extractedWho, lookup, provision, legislation, CnLawNational.N.Constitutional.S035.items,
    List.filter_append]
  decide

-- The source-side identification is specific to this reviewed paragraph and edition.
-- Require the exact actor on the active official record; no alias or substring search.
private def sourceActor : Option OrgId :=
  match resolveOrgAt empiricalOrgs npcscOrgId 20230315, extractedWho with
  | .active rec, some who => if rec.name == who then some rec.org else none
  | _, _ => none

private theorem source_identified : sourceActor = some npcscOrgId := by
  unfold sourceActor
  rw [source_actor]
  decide

private def modelActor (route : Outcome) : Option OrgId :=
  match route with
  | .refer a => orgIdOfConflictAuthority a
  | _ => none

private def expectedActor := modelActor (referral (some .oldSpecialNewGeneralLaws))

private inductive Finding where
  | supported | authorityUnresolved | differentActors | actorUnresolved
  deriving DecidableEq

-- Identity compares the two identified actors. Authority evidence comes independently
-- from the existing referral model on supplied facts; missing facts remain open.
private def compareActors (source modeled : Option OrgId) (evidence : Outcome) : Finding :=
  match source, modeled with
  | some a, some b =>
    if a != b then .differentActors
    else if modelActor evidence == some b then .supported else .authorityUnresolved
  | _, _ => .actorUnresolved

private def establishedRoute :=
  art105Laws true true true ⟨some .left, some .right⟩

example : compareActors sourceActor expectedActor establishedRoute = .supported := by
  rw [source_identified]
  decide

example : compareActors sourceActor expectedActor (referral none) = .authorityUnresolved := by
  rw [source_identified]
  decide

-- Negative control: substitute the State Council from the existing administrative-regulation
-- route for the actor of paragraph 1. This tests distinct IDs, not a reported extraction error.
example : compareActors sourceActor (modelActor (referral (some .oldSpecialNewGeneralAdmin)))
    establishedRoute = .differentActors := by
  rw [source_identified]
  decide

end NormSemanticsPilot.OrganizationAuthority
