import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers

/-!
# 形式化范围：宪法第67条第14至17项（2018年；2004年对应13至16项正文核对）。代表任免、条约协定、衔级及勋章荣誉称号。

## 对象与动作不能互相替代
2018年第14项决定驻外全权代表任免，第15项决定外国条约和重要协定的批准与废除，
第16项规定衔级制度，第17项规定和决定授予勋章、荣誉称号。第14、15项的“决定”不能泛化为任意规定动作。
全权代表身份、外国缔结事实、协定重要性、其他专门衔级性质均非程序可从名称直接推出的事实。
模型用三态证据承担这些前提；例如仅证明与外国缔结而未证协定重要性，仍不能自动确认该项权限。
2004正文项号比2018少一项；相同措辞不表示相同的版本和项号。
-/
namespace CnLaw.Semantics.Constitution.CommitteeDistinctions

open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 第14至17项共用类型与条件模型 -/

/-- 第67条明列的规定或决定以及对应任免、批准废除行为，类型差异具有法律意义。 -/
@[legal_model] inductive Action where
  | decideAppointment | decideRemoval | decideRatification | decideAbrogation
  | prescribeSystem | prescribeAward | decideAward
  deriving DecidableEq, Repr

/-- 第67条第14—17项法定对象，条约及重要协定须另有性质认定。 -/
@[legal_model] inductive Subject where
  | representativeAbroad | treaty | agreement | militaryRanks | diplomaticRanks | otherSpecialRanks
  | nationalMedal | nationalHonor
  deriving DecidableEq, Repr

/-- 各事实须指向同一拟议行为；仅核验该行为所需条件。协定是否重要由外部认定。
记录全权身份、外国缔结、协定重要性与衔级性质等外部判断，未提供的字段保留未知，而非默认为满足。 -/
@[legal_model] structure Evidence where
  plenipotentiary : FactStatus := .undetermined
  concludedWithForeignState : FactStatus := .undetermined
  importantAgreement : FactStatus := .undetermined
  specialRankSystem : FactStatus := .undetermined

/-- 只识别常委会及相符动作、事项，外部资格或性质未核定时保留待定。
对 actor、action、subject 三者联合匹配；相应性质证据只在特定分支适用。不同事项不能因相同行为词而互相替代。 -/
@[legal_model] def authority (actor : OrgId) (action : Action) (subject : Subject) (e : Evidence) : FactStatus :=
  if actor != npcscOrgId then .negated else
  match subject, action with
  | .representativeAbroad, .decideAppointment | .representativeAbroad, .decideRemoval => e.plenipotentiary
  | .treaty, .decideRatification | .treaty, .decideAbrogation => e.concludedWithForeignState
  | .agreement, .decideRatification | .agreement, .decideAbrogation =>
    e.concludedWithForeignState.and e.importantAgreement
  | .militaryRanks, .prescribeSystem | .diplomaticRanks, .prescribeSystem => .established
  | .otherSpecialRanks, .prescribeSystem => e.specialRankSystem
  | .nationalMedal, .prescribeAward | .nationalMedal, .decideAward
  | .nationalHonor, .prescribeAward | .nationalHonor, .decideAward => .established
  | _, _ => .negated

/-! ## 第14项：驻外全权代表任免 -/

@[legal_source] def representativeBindingSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（十四）决定驻外全权代表的任免；"

@[legal_model] def representativeBinding : LegalModel (OrgId → Action → Subject → Evidence → FactStatus) :=
  ⟨{ source := representativeBindingSource, methods := [.literal]
     conclusion := "决定驻外全权代表任免须核定全权代表身份。"
     scopeNote := "仅第14项，不能代替具体任命手续；共用模型的其他分支由其他条款支持。"
     externalFacts := ["具体驻外代表是否具备全权身份。"] }, authority⟩

-- 驻外代表任免的身份未经查明，虽机关与动作匹配，仍不确认具体决定权限。
example : authority npcscOrgId .decideRemoval .representativeAbroad {} = .undetermined := by decide

/-! ## 第15至17项：批准废除、衔级制度及国家荣誉 -/


@[legal_source] def source2018Art67p1Item15 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（十五）决定同外国缔结的条约和重要协定的批准和废除；"

@[legal_source] def source2018Art67p1Item16 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（十六）规定军人和外交人员的衔级制度和其他专门衔级制度；"

@[legal_source] def source2018Art67p1Item17 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（十七）规定和决定授予国家的勋章和荣誉称号；"

@[legal_model] def otherCommitteeDistinctionsModelBinding : LegalModel (OrgId → Action → Subject → Evidence → FactStatus) :=
  ⟨{ source := source2018Art67p1Item15, methods := [.literal]
     conclusion := "第15项决定对外条约及重要协定的批准废除；第16项规定衔级制度；第17项规定和决定授予勋章和荣誉称号。"
     scopeNote := "三项明列动作与对象分别匹配；不把规定制度当具体授予。"
     supporting := [⟨source2018Art67p1Item16,.relatedProvision,"衔级制度。"⟩,⟨source2018Art67p1Item17,.relatedProvision,"国家勋章、荣誉称号。"⟩]
     externalFacts := ["协定的重要性、对外缔结、是否属专门衔级制度。"] }, authority⟩

-- 仅有与外国缔结的事实，不足以证明协定属于第15项重要协定。
example : authority npcscOrgId .decideRatification .agreement {concludedWithForeignState := .established} = .undetermined := by decide

end CnLaw.Semantics.Constitution.CommitteeDistinctions
