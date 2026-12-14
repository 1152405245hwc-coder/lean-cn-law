import CnLaw.Kernel.LegalModel
import CnLaw.Kernel.VotingThreshold

/-!
# 法律解释的审阅支持度

普通 Reading 与竞争 Candidate 都可独立复核。审阅投票是意见与证据的记录，
不是法定解释权、法律效力或采纳决定。使用既有投票计数、分母和比例比较；
不改变 Candidate.status，不从支持比例推导法定优先关系，也不将审阅者视为有权解释机关。
正式法定表决仍须由相应法源校验机关权限和具体程序。
-/
namespace CnLaw.Interpretation

open CnLaw.LawSource CnLaw.VotingThreshold

/-- 一般解释、可选竞争候选或独立核验发现均可接受复核。
发现标识和关联解释由审核侧提供；缺失模型的发现不必虚构一个 Reading。 -/
inductive ReviewSubject where
  | reading (readingId : String) (candidate : Option (String × String) := none)
  | verificationFinding (findingId : String) (relatedReadingId : Option String := none)
  deriving DecidableEq, Repr

/-- 审阅面向精确法源、所问争点及其内容版本。
revision 是审阅方核验的记录版本或摘要，不从声明名称推定内容没有变化。
本类型不依赖抽取 Norm 或核验工具。 -/
structure ReviewTarget where
  provision : Provision
  revision : String
  subject : ReviewSubject
  deriving DecidableEq, Repr

/-- 从实际解释法源取得版别及位置。支持尚待登记的真实法源，
不将它自动转换为已登记法律。 -/
def ReviewTarget.ofReading (reading : Reading SourceText) (readingId revision : String) :
    ReviewTarget :=
  ⟨reading.source.provision,revision,.reading readingId⟩

/-- 竞争候选明确关联具体解释。旧候选的字符串条文标识不替代精确法源；
候选内容与解释的关联仍由审阅方证实。 -/
def ReviewTarget.ofCandidate (reading : Reading SourceText) (readingId revision : String)
    (candidate : Candidate C) : ReviewTarget :=
  { ofReading reading readingId revision with
    subject := .reading readingId (some (candidate.provisionId,candidate.id)) }

/-- 核验发现独立作为争点；即使没有模型/解释，也能提交精确法源的缺口。 -/
def ReviewTarget.ofFinding (provision : Provision) (findingId revision : String)
    (relatedReadingId : Option String := none) : ReviewTarget :=
  ⟨provision,revision,.verificationFinding findingId relatedReadingId⟩

def ReviewSubject.valid : ReviewSubject → Bool
  | .reading id candidate => !id.isEmpty &&
      candidate.all (fun ids => !ids.1.isEmpty && !ids.2.isEmpty)
  | .verificationFinding id related => !id.isEmpty && related.all (!·.isEmpty)

/-- 同一解释的某次审阅记录。轮次、日期及出处区分各次独立审阅，不跨轮次
自动合并。审阅方负责确认参与者资格、去重及原始计数；本结构不把计数当成已确认事实。 -/
structure ReviewVote where
  target : ReviewTarget
  roundId : String
  recordedOn : Nat
  evidenceRef : String
  tally : Tally
  denominatorBase : DenominatorBase
  deriving DecidableEq, Repr

/-- 仅作内容版本和标识关联；不能据此推出解释的法律效力或内容等价。 -/
def ReviewVote.matches (vote : ReviewVote) (expected : ReviewTarget) : Bool :=
  vote.target == expected

/-- 计数结构、记录标识、出处及所选分母均须有效。
不在缺证时默认为零支持，也不把零分母当作零比例。 -/
def ReviewVote.valid (vote : ReviewVote) : Bool :=
  vote.target.subject.valid && !vote.target.revision.isEmpty &&
  !vote.target.provision.edition.isEmpty && !vote.target.provision.paragraph.isEmpty &&
  !vote.roundId.isEmpty && !vote.evidenceRef.isEmpty &&
  vote.tally.valid && decide (0 < vote.tally.denominator vote.denominatorBase)

/-- 返回精确的支持人数与选定分母，而非截断后的百分数。
结果仅用于审阅统计，不写入法律解释的效力及采纳状态。 -/
def ReviewVote.supportRatio? (vote : ReviewVote) (expected : ReviewTarget) :
    Option (Nat × Nat) :=
  if vote.valid && vote.matches expected then
    some (vote.tally.yes, vote.tally.denominator vote.denominatorBase)
  else none

/-- 可比较审阅支持度是否达到外部指定的统计门槛。
不从门槛通过推导正式法定表决通过或任何法律拘束力。 -/
def ReviewVote.meetsSupport? (vote : ReviewVote) (expected : ReviewTarget)
    (threshold : RatioThreshold) : Option Bool := do
  guard threshold.valid
  let (yes, base) ← vote.supportRatio? expected
  return threshold.meets yes base

-- 合成审阅记录：只检查精确计数与关联，不影射真实法律争议或审阅结果。
private def exampleReading : Reading SourceText :=
  { source := ⟨⟨.registered "fixture","v1",1,"1"⟩,"synthetic"⟩
    methods := [.literal], conclusion := "fixture", scopeNote := "synthetic" }

private def exampleCandidate : Candidate Unit where
  id := "candidate-a"
  provisionId := "fixture:v1:1"
  methods := [.literal]
  basis := { kind := .counterfactualOrDraft, sourceTitle := "合成候选" }
  status := .unverified
  applies := fun _ => True
  holds := fun _ => True

private def exampleTarget : ReviewTarget :=
  ReviewTarget.ofCandidate exampleReading "fixture-reading" "rev-1" exampleCandidate

private def ordinaryTarget : ReviewTarget :=
  ReviewTarget.ofReading exampleReading "fixture-reading" "rev-1"

private def exampleVote : ReviewVote :=
  ⟨exampleTarget, "round-1", 20260101, "synthetic",
   ⟨12, 0, 10, 8⟩, .presentEligible⟩

example : exampleVote.supportRatio? exampleTarget = some (8,10) := by decide
example : ({exampleVote with denominatorBase := .totalEligible}).supportRatio?
    exampleTarget = some (8,12) := by decide
example : exampleVote.meetsSupport? exampleTarget atLeastThreeQuarters = some true ∧
    ({exampleVote with denominatorBase := .totalEligible}).meetsSupport?
      exampleTarget atLeastThreeQuarters = some false := by decide
example : exampleVote.supportRatio? {exampleTarget with subject := .reading "fixture-reading" (some ("fixture:v1:1","candidate-b"))} = none := by decide
example : exampleVote.supportRatio?
    {exampleTarget with provision := {exampleTarget.provision with edition := "v2"}} = none := by decide
example : exampleVote.supportRatio? {exampleTarget with revision := "rev-2"} = none := by decide
example : ({exampleVote with tally := ⟨12,0,0,0⟩}).supportRatio?
    exampleTarget = none := by decide
example : ({exampleVote with tally := ⟨12,0,10,11⟩}).supportRatio?
    exampleTarget = none := by decide
example : ({exampleVote with evidenceRef := ""}).supportRatio?
    exampleTarget = none := by decide

/-- 一般解释也能复核；普通解释与候选解释的记录不混计。 -/
example : ({exampleVote with target := ordinaryTarget}).supportRatio? ordinaryTarget = some (8,10) ∧
    exampleVote.supportRatio? ordinaryTarget = none := by decide

private def exampleFinding : ReviewTarget :=
  ReviewTarget.ofFinding exampleReading.source.provision "uncovered-record" "rev-1"

-- 不存在关联 Reading 的核验发现也能独立审阅，且不能误用解释的票数。
example : ({exampleVote with target := exampleFinding}).supportRatio? exampleFinding = some (8,10) ∧
    exampleVote.supportRatio? exampleFinding = none := by decide

/-- 即使合成审阅票全数支持，未核验的法律解释依旧不得作为现行规则。 -/
example : ({exampleVote with tally := ⟨10,0,10,10⟩}).meetsSupport?
      exampleTarget strictHalf = some true ∧
    exampleCandidate.isCurrent = false := by decide

end CnLaw.Interpretation
