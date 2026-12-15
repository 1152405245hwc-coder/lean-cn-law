import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 个人独资企业委托、聘用管理中的权限限制与内部责任

《中华人民共和国个人独资企业法》1999-08-30 通过、2000-01-01 施行。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_519614134f3c4afa9d7cd373b5491fdb.html

第19条第2至4款、第20条第6、7项和第38条。限投资人已委托或聘用他人管理企业事务。
管理人身份及其民事行为能力另查。一次核验同一管理关系下的行为，分别输入各项证据。
-/

namespace CnLaw.Semantics.SoleProprietorship.ManagerAuthority
open CnLaw CnLaw.Organization

/-- 核对管理合同的书面形式和两项明确性，不输出合同成立或效力判断。 -/
@[legal_model] def writing (signedWritten scopeClear authorityClear : FactStatus) :=
  signedWritten.and (scopeClear.and authorityClear)

@[legal_model] def writingRule := LegalModel.mk
  { source := ⟨⟨.registered "cn_03_014", "2000-01-01", 19, "2"⟩,
      "投资人委托或者聘用他人管理个人独资企业事务，应当与受托人或者被聘用的人签订书面合同，明确委托的具体内容和授予的权利范围。"⟩
    methods := [.literal]
    conclusion := "须签订书面合同，明确委托的具体内容及授予的权利范围，三者分别核验。"
    scopeNote := "不判断欠缺书面形式时合同是否成立、有效，亦不确定对第三人的效力。"
    externalFacts := ["双方签订书面合同、具体内容明确、权利范围明确。"] }
  writing

theorem writing_iff (w s a : FactStatus) :
    writing w s a = .established ↔
      w = .established ∧ s = .established ∧ a = .established := by
  simp [writing, FactStatus.and_eq_established_iff]

theorem authority_unverified (w s : FactStatus) :
    writing w s .undetermined =
      if w = .negated ∨ s = .negated then .negated else .undetermined := by
  cases w <;> cases s <;> decide

/-- 核对投资人不得以该职权限制对抗第三人的路径。未命中不能反推出有权对抗。 -/
@[legal_model] def shield (restricted thirdParty goodFaith : FactStatus) :=
  restricted.and (thirdParty.and goodFaith)

@[legal_model] def shieldRule := LegalModel.mk
  { source := ⟨⟨.registered "cn_03_014", "2000-01-01", 19, "4"⟩,
      "投资人对受托人或者被聘用的人员职权的限制，不得对抗善意第三人。"⟩
    methods := [.literal]
    conclusion := "已核实投资人设置相关职权限制、相对人属于第三人且为善意时，该限制不得对抗该第三人。"
    scopeNote := "仅核本款不得对抗事由，不判断交易是否有效或相对人是否另受保护。"
    externalFacts := ["相关职权限制、相对人第三人身份、善意。"] }
  shield

theorem shield_iff (r t g : FactStatus) :
    shield r t g = .established ↔
      r = .established ∧ t = .established ∧ g = .established := by
  simp [shield, FactStatus.and_eq_established_iff]

theorem good_faith_pending (r t : FactStatus) :
    shield r t .undetermined = .undetermined ↔ r ≠ .negated ∧ t ≠ .negated := by
  cases r <;> cases t <;> decide

/-- 分别核对从事竞争业务、同本企业订立合同或交易。每一项均核对针对该行为的同意。 -/
@[legal_model] def conflicts (competes agreedCompetition deals agreedDeal : FactStatus) :=
  (competes.and agreedCompetition.not, deals.and agreedDeal.not)

@[legal_model] def conflictsRule := LegalModel.mk
  { source := ⟨⟨.registered "cn_03_014", "2000-01-01", 20, "1.6"⟩,
      "（六）未经投资人同意，从事与本企业相竞争的业务；"⟩
    methods := [.literal, .systematic]
    supporting := [⟨⟨⟨.registered "cn_03_014", "2000-01-01", 20, "1.7"⟩,
      "（七）未经投资人同意，同本企业订立合同或者进行交易；"⟩,
      .relatedProvision, "同本企业订约或者交易须另核相应同意。"⟩]
    conclusion := "两项禁止各以实施该行为且欠缺相应同意为前提。投资人可以对两项分别作出不同决定。"
    scopeNote := "只查第六、七项，不判断特定交易效力或其他违法责任。"
    externalFacts := ["管理人从事竞争业务、与本企业订约或交易、投资人同意的具体范围。"] }
  conflicts

theorem conflict_iff (c u t v : FactStatus) :
    ((conflicts c u t v).1 = .established ↔ c = .established ∧ u = .negated) ∧
    ((conflicts c u t v).2 = .established ↔ t = .established ∧ v = .negated) := by
  have spec (x y : FactStatus) :
      x.and y.not = .established ↔ x = .established ∧ y = .negated := by
    cases x <;> cases y <;> decide
  exact ⟨spec c u, spec t v⟩

theorem permissions_independent (u v : FactStatus) :
    conflicts .established u .established v = (u.not, v.not) := by
  cases u <;> cases v <;> rfl

theorem unresolved_consent (c t : FactStatus) :
    conflicts c .undetermined t .undetermined =
      (if c = .negated then .negated else .undetermined,
       if t = .negated then .negated else .undetermined) := by
  cases c <;> cases t <;> decide

theorem opposite_outcomes :
    conflicts .established .established .established .negated = (.negated, .established) ∧
    conflicts .established .negated .established .established = (.established, .negated) := by
  decide

/-- breach 是管理时违反双方合同的认定，非书面瑕疵或违反任一禁令的同义词。
investorHarm 是投资人遭受损害，causal 核对该违约与该损害之间的因果关系。 -/
@[legal_model] def damages (breach investorHarm causal : FactStatus) :=
  breach.and (investorHarm.and causal)

@[legal_model] def damagesRule := LegalModel.mk
  { source := ⟨⟨.registered "cn_03_014", "2000-01-01", 38, "1"⟩,
      "投资人委托或者聘用的人员管理个人独资企业事务时违反双方订立的合同，给投资人造成损害的，承担民事赔偿责任。"⟩
    methods := [.literal, .systematic]
    supporting := [⟨⟨⟨.registered "cn_03_014", "2000-01-01", 19, "3"⟩,
      "受托人或者被聘用的人员应当履行诚信、勤勉义务，按照与投资人签订的合同负责个人独资企业的事务管理。"⟩,
      .relatedProvision, "合同管理义务与诚信、勤勉义务并列，不将后两者自动等同于违反合同。"⟩]
    conclusion := "本条赔偿须核对管理行为违约、投资人损害及因果。对外不得对抗不免除对内责任。"
    scopeNote := "限第38条所列依据。第40条就第20条违法行为的处理另核，不推断赔偿数额或重复受偿。"
    externalFacts := ["管理时违反双方合同、投资人损害、该违约与损害间的因果关系。"] }
  damages

theorem damages_iff (b h c : FactStatus) :
    damages b h c = .established ↔
      b = .established ∧ h = .established ∧ c = .established := by
  simp [damages, FactStatus.and_eq_established_iff]

theorem causation_unresolved (b h : FactStatus) :
    damages b h .undetermined = .undetermined ↔ b ≠ .negated ∧ h ≠ .negated := by
  cases b <;> cases h <;> decide

theorem no_damage (b c : FactStatus) :
    damages b .negated c = .negated := by
  cases b <;> rfl

/-- 超越合同授权已构成违约且造成投资人损害时，善意第三人仍可受保护。 -/
theorem dual_effect (g h c : FactStatus) :
    (shield .established .established g, damages .established h c) =
      (g, h.and c) := by
  cases g <;> cases h <;> cases c <;> rfl

theorem external_and_internal :
    shield .established .established .established = .established ∧
    damages .established .established .established = .established ∧
    damages .established .established .undetermined = .undetermined ∧
    damages .established .established .negated = .negated := by decide

theorem violation_alone_insufficient (c u cause : FactStatus) :
    (conflicts c u .established .negated).2 = .established ∧
    damages .established .negated cause = .negated := by
  exact ⟨rfl, rfl⟩

end CnLaw.Semantics.SoleProprietorship.ManagerAuthority
