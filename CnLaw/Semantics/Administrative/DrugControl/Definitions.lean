import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国禁毒法》第2条：毒品法定定义与依法使用边界

2007年12月29日通过，2008年6月1日起施行（现行文本，施行日定位）。
官方来源：国家法律法规数据库 https://flk.npc.gov.cn/（核对日期 2026-12-15）。

依次核验：
- 第2条第1款：毒品的外延，先明列鸦片、海洛因、甲基苯丙胺（冰毒）、吗啡、
  大麻、可卡因六类，再以“国家规定管制的其他能够使人形成瘾癖的麻醉药品和
  精神药品”作为开放补充；
- 第2条第2款：基于医疗、教学、科研需要，依法可以生产、经营、使用、储存、
  运输麻醉药品和精神药品；
- 第21条第3款作为配套禁止规范，仅作解释支持，不并入第2条规则。

建模边界：
- 所列六类物质由法定名称直接识别；其他物质是否属于“国家规定管制的
  能够使人形成瘾癖的麻醉药品和精神药品”保留为外部核定事实，不自行设置
  管制目录、瘾癖标准或阈值。
- 第2条第1款与《刑法》第357条第1款的跨法定义比较不在本文件伪造条文；
  本任务文本未提供《刑法》第357条原文，跨法适用边界留待法学复核。
- 两份候选解释均为未核验假设，不进入现行规则集，不认定立法瑕疵、解释
  空白或有意留白。
-/

namespace CnLaw.Semantics.DrugControlDefinitions
open CnLaw CnLaw.Organization

@[legal_source] def art2p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_051", "2008-06-01", 2, "1"⟩
  quotation := "本法所称毒品，是指鸦片、海洛因、甲基苯丙胺（冰毒）、吗啡、大麻、可卡因，以及国家规定管制的其他能够使人形成瘾癖的麻醉药品和精神药品。"

@[legal_source] def art2p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_051", "2008-06-01", 2, "2"⟩
  quotation := "根据医疗、教学、科研的需要，依法可以生产、经营、使用、储存、运输麻醉药品和精神药品。"

@[legal_source] def art21p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_051", "2008-06-01", 21, "3"⟩
  quotation := "禁止非法生产、买卖、运输、储存、提供、持有、使用麻醉药品、精神药品和易制毒化学品。"

/-- 第2条第1款明文列举的六类物质。类型只表示法定名称，不表示现实物质鉴定。 -/
@[legal_model, legal_non_action] inductive NamedDrug where
  | opium | heroin | methamphetamine | morphine | cannabis | cocaine
  deriving DecidableEq, Repr

@[legal_model] def namedDrugs : LegalModel (List NamedDrug) :=
  LegalModel.mk
    { source := art2p1
      methods := [.literal]
      conclusion := "第2条第1款先明列六类毒品名称，再以国家规定管制的其他麻醉药品和精神药品补充。"
      scopeNote := "仅覆盖本款明列名称；不判断具体物质鉴定、纯度或数量。"
      externalFacts := ["具体物质是否属于六类明列物质之一，以及是否属于国家规定管制的其他相关药品。"] }
    [.opium, .heroin, .methamphetamine, .morphine, .cannabis, .cocaine]

@[legal_model] def namedDrugMapping : LegalModel.EnumerationMapping namedDrugs where
  entries := [("鸦片", [.opium]), ("海洛因", [.heroin]),
    ("甲基苯丙胺（冰毒）", [.methamphetamine]), ("吗啡", [.morphine]),
    ("大麻", [.cannabis]), ("可卡因", [.cocaine])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 开放补充类别的三个法定条件：国家规定管制、能够使人形成瘾癖、属于麻醉药品
或者精神药品。任一条件未证实均不推定为毒品。 -/
@[legal_model] structure ControlledOther where
  stateControlled : FactStatus
  addictionForming : FactStatus
  narcoticOrPsychotropic : FactStatus

@[legal_model] def otherDrugStatus (o : ControlledOther) : FactStatus :=
  FactStatus.all [o.stateControlled, o.addictionForming, o.narcoticOrPsychotropic]

/-- 待判断物质：要么是六类明列物质之一，要么按开放补充类别逐项核对。 -/
@[legal_model] structure DrugCandidate where
  named : Option NamedDrug
  other : ControlledOther

@[legal_model] def drugStatus (c : DrugCandidate) : FactStatus :=
  match c.named with
  | some _ => .established
  | none => otherDrugStatus c.other

@[legal_model] def drugDefinitionModel : LegalModel (DrugCandidate → FactStatus) :=
  LegalModel.mk
    { source := art2p1
      methods := [.literal]
      conclusion := "落入六类明列名称之一即属本法所称毒品；其他物质须同时满足国家规定管制、能够使人形成瘾癖且属于麻醉药品或精神药品。"
      scopeNote := "只判断是否落入第2条第1款的物质外延，不判断行为违法性、数量或刑事责任。"
      assumptions := ["六类明列名称作为封闭清单；开放类别不自行扩张。"]
      externalFacts := ["具体物质是否属于国家规定管制的其他能够使人形成瘾癖的麻醉药品或精神药品。"] }
    drugStatus

/-- 防误报；不作为缺陷入库；待法学复核。
六类明列物质直接成立；开放类别必须同时满足三个法定条件。 -/
theorem drugStatus_iff (c : DrugCandidate) :
    drugStatus c = .established ↔
      (∃ d, c.named = some d) ∨
      (c.named = none ∧ c.other.stateControlled = .established ∧
        c.other.addictionForming = .established ∧
        c.other.narcoticOrPsychotropic = .established) := by
  cases h : c.named with
  | none =>
    simp [drugStatus, otherDrugStatus, h, FactStatus.all, FactStatus.and_eq_established_iff]
  | some d =>
    simp [drugStatus, h]

/-- 第2条第2款所列五项活动的许可状态。 -/
@[legal_model] structure LawfulUseFacts where
  medical : FactStatus
  teaching : FactStatus
  research : FactStatus
  lawful : FactStatus
  controlledObject : FactStatus

@[legal_model] structure ActivityPermissions where
  produce : FactStatus
  operate : FactStatus
  use : FactStatus
  store : FactStatus
  transport : FactStatus

@[legal_model] def purposeSatisfied (f : LawfulUseFacts) : FactStatus :=
  (f.medical.or f.teaching).or f.research

@[legal_model] def lawfulUseAllowed (f : LawfulUseFacts) : FactStatus :=
  FactStatus.all [purposeSatisfied f, f.lawful, f.controlledObject]

@[legal_model] def permissions2p2 (f : LawfulUseFacts) : ActivityPermissions :=
  let allowed := lawfulUseAllowed f
  ⟨allowed, allowed, allowed, allowed, allowed⟩

@[legal_model] def lawfulUseModel : LegalModel (LawfulUseFacts → ActivityPermissions) :=
  LegalModel.mk
    { source := art2p2
      methods := [.literal, .systematic]
      supporting := [⟨art21p3, .relatedProvision, "第21条第3款另禁止非法生产、买卖、运输、储存、提供、持有、使用麻醉药品、精神药品和易制毒化学品；本款“依法”不取消该禁止。"⟩]
      conclusion := "医疗、教学、科研任一需要，加上依法及对象属于麻醉药品或精神药品，才触发本条允许的生产、经营、使用、储存、运输。"
      scopeNote := "仅核对第2款允许条件，不判断是否已获行政许可、是否构成非法行为或具体用途真实性。"
      externalFacts := ["用途是否属于医疗、教学或科研需要，行为是否依法，对象是否为麻醉药品或精神药品。"] }
    permissions2p2

/-- 防误报；不作为缺陷入库；待法学复核。
五项活动共享同一条件，任一 purpose 成立即可，不要求三种目的同时具备。 -/
theorem permissions2p2_iff (f : LawfulUseFacts) :
    (permissions2p2 f).produce = .established ↔
      ((f.medical = .established ∨ f.teaching = .established) ∨
        f.research = .established) ∧
      f.lawful = .established ∧ f.controlledObject = .established := by
  have hOr : ∀ a b : FactStatus,
      a.or b = .established ↔ a = .established ∨ b = .established := by
    intro a b
    cases a <;> cases b <;> decide
  unfold permissions2p2 lawfulUseAllowed purposeSatisfied
  simp only [FactStatus.all, FactStatus.and_eq_established_iff, hOr, and_true]

/-- 防误报；不作为缺陷入库；待法学复核。
五项活动在相同事实下得到相同许可状态，未对任何一项另设门槛。 -/
theorem permissions2p2_uniform (f : LawfulUseFacts) :
    (permissions2p2 f).produce = (permissions2p2 f).operate ∧
    (permissions2p2 f).produce = (permissions2p2 f).use ∧
    (permissions2p2 f).produce = (permissions2p2 f).store ∧
    (permissions2p2 f).produce = (permissions2p2 f).transport := by
  simp [permissions2p2]

/-- 候选解释比较用的简化事实：只关注明列物质、其他管制物质和依法使用的
医疗目的情形。辅助判断，不单独作为现行规则。 -/
@[legal_auxiliary "仅用于并列解释候选的合成比较，不进入现行规则集"]
structure DrugScopeCase where
  named : Option NamedDrug
  otherControlled : Bool
  lawfulPurpose : Bool
  lawfulConduct : Bool
  deriving DecidableEq, Repr

@[legal_auxiliary "候选解释比较谓词：按物质外延判断是否属于毒品"]
def substanceIsDrug (c : DrugScopeCase) : Bool :=
  match c.named with
  | some _ => true
  | none => c.otherControlled

@[legal_auxiliary "候选限缩解释比较谓词：依法使用的麻醉药品不称为毒品"]
def lawfulUseExcluded (c : DrugScopeCase) : Bool :=
  substanceIsDrug c && !(c.lawfulPurpose && c.lawfulConduct)

@[legal_model] def literalCandidate : Interpretation.Candidate DrugScopeCase where
  id := "drugcontrol-art2-literal-substance"
  provisionId := "cn_04_051:2008-06-01:2.1"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "《中华人民共和国禁毒法》第2条第1款"
             scopeNote := "按物质外延理解毒品定义；非有权解释，待法学复核。" }
  status := .unverified
  applies := fun _ => True
  holds := fun c => substanceIsDrug c = true

@[legal_model] def lawfulExcludedCandidate : Interpretation.Candidate DrugScopeCase where
  id := "drugcontrol-art2-exclude-lawful-use"
  provisionId := "cn_04_051:2008-06-01:2.1"
  methods := [.literal, .systematic]
  basis := { kind := .counterfactualOrDraft
             sourceTitle := "第2条第1款与第2款衔接的限缩假设"
             scopeNote := "假设依法使用中的麻醉药品和精神药品不落入“毒品”称谓；仅为待复核候选。" }
  status := .unverified
  applies := fun _ => True
  holds := fun c => lawfulUseExcluded c = true

@[legal_model] def drugScopeCandidates (_ : DrugScopeCase) :
    List (Interpretation.Candidate DrugScopeCase) :=
  [literalCandidate, lawfulExcludedCandidate]

@[legal_model] def drugScopeInterpretationModel :
    LegalModel (DrugScopeCase → List (Interpretation.Candidate DrugScopeCase)) :=
  LegalModel.mk
    { source := art2p1
      methods := [.literal, .systematic]
      supporting := [⟨art2p2, .relatedProvision, "第2款列明医疗、教学、科研需要下依法使用麻醉药品和精神药品的允许，作为候选解释的作用域边界。"⟩]
      conclusion := "按物质外延理解的候选与将依法使用情形排除出“毒品”称谓的候选并列，供跨法适用时核对作用域。"
      scopeNote := "两项候选均为待法学复核的未核验解释，均不进入现行规则集；本模型不选择任一作为现行结论，也不对《刑法》第357条作任何未提交原文的判断。"
      externalFacts := ["具体行为是否属于第2款医疗、教学、科研需要并依法进行。"] }
    drugScopeCandidates

@[legal_auxiliary "合成比较用作用域条件，不进入现行规则集"]
def lawfulMedicalDomain (c : DrugScopeCase) : Prop :=
  c.named = some .morphine ∧ c.lawfulPurpose = true ∧ c.lawfulConduct = true

/-- 防误报；不作为缺陷入库；待法学复核。
两名候选在“依法医疗使用吗啡”的合成情形上得出相反分类；全部候选未核验，
不进入现行规则集，不据此认定缺陷。 -/
theorem scopeCandidates_disagree_and_pending :
    drugScopeInterpretationModel.expected
        { named := some .morphine, otherControlled := false,
          lawfulPurpose := true, lawfulConduct := true } =
        [literalCandidate, lawfulExcludedCandidate] ∧
    Interpretation.DisagreeOn lawfulMedicalDomain
      literalCandidate.holds lawfulExcludedCandidate.holds ∧
    literalCandidate.isCurrent = false ∧ lawfulExcludedCandidate.isCurrent = false := by
  refine ⟨rfl, ?_, rfl, rfl⟩
  refine ⟨{ named := some .morphine, otherControlled := false,
            lawfulPurpose := true, lawfulConduct := true }, ?_, Or.inl ⟨rfl, ?_⟩⟩
  · exact ⟨rfl, rfl, rfl⟩
  · intro h
    simp [lawfulExcludedCandidate, lawfulUseExcluded, substanceIsDrug] at h

end CnLaw.Semantics.DrugControlDefinitions
