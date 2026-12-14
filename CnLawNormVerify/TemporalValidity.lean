import CnLawNormVerify.Adapter
import CnLaw.Kernel.TimePeriod

/-! # 效力的独立抽取对照
只解码单一整法施行句的明确公历日期。复杂的分期施行、局部废止和条件性施行
不由此适配器臆测；它们依赖已核对原文和相应的独立结构对照。 -/
namespace CnLawNormVerify.TemporalValidity
open CnLaw CnLaw.LawSource CnLaw.TimePeriod

private def chineseDate (s : String) : Option Ymd := do
  let [year, tail] := s.splitOn "年" | none
  let [month, tail] := tail.splitOn "月" | none
  let [day, ""] := tail.splitOn "日" | none
  let d : Ymd := ⟨← year.toNat?, ← month.toNat?, ← day.toNat?⟩
  guard d.valid
  return d

/-- 版别定位、原文一致和已支持的结构含义分别给出结果。 -/
structure Assessment where
  quotation : Option Bool
  structured : Option Bool
  deriving DecidableEq, Repr

private def modeledSubject (quote : String) : Option String := do
  let [actor, tail] := quote.splitOn "自" | none
  guard (["本法", "本条例", "本办法", "本规定", "本解释", "本规则", "本决定", "本细则"].contains actor)
  guard (tail.endsWith "日起施行。")
  return actor

private def compareRow (model : LegalModel CnLaw.TemporalValidity.Directive)
    (r : Norm) : Option Bool := do
  let .registered law := model.provision.law | none
  let [expected] := model.expected.effects | none
  let .corpus scope := expected.scope | none
  guard (scope == law && expected.kind == .commencement)
  let actor ← modeledSubject model.quotation
  guard (!r.who.isEmpty && r.cond.isEmpty && r.exc.isEmpty &&
    r.amt.isEmpty && r.scope.isEmpty && r.refs.isEmpty)
  let actual ← chineseDate r.when
  guard (r.what == "自" ++ r.when ++ "起施行")
  return r.kind == .effect && r.who == actor && actual.toDay == expected.day

/-- 不把抽取缺失当成法条没有施行规则；错引文也不掩盖结构字段的独立结果。 -/
def compare (model : LegalModel CnLaw.TemporalValidity.Directive) (snapshot : Snapshot) : Assessment :=
  let rows := (lookup model.provision snapshot).decode (fun rs =>
    match rs with | [r] => some r | _ => none)
  ⟨rows.map (fun r => r.quote == model.quotation), rows.bind (compareRow model)⟩

private def mutate (model : LegalModel CnLaw.TemporalValidity.Directive)
    (snapshot : Snapshot) (edit : Norm → Norm) : Snapshot :=
  { snapshot with items := snapshot.items.map (fun i =>
      if i.loc.sec.articleId == model.provision.article && i.loc.path == model.provision.paragraph then
        {i with rules := i.rules.map edit}
      else i) }

/-- 真实输入上的变异测试。日期的两个结构字段同时变化；引用、版别、缺抽和
未支持的适用域单独检查。测试采用与模型无关的另一个有效日期。 -/
def commencementRegressions (model : LegalModel CnLaw.TemporalValidity.Directive)
    (snapshot : Snapshot) : List Bool :=
  let baseline := compare model snapshot
  let different := if model.expected.effects.any (·.day == 19000101) then "1901年1月1日" else "1900年1月1日"
  let shifted := compare model (mutate model snapshot (fun r =>
    {r with when := different, what := "自" ++ different ++ "起施行"}))
  let wrongQuote := compare model (mutate model snapshot (fun r => {r with quote := r.quote ++ "？"}))
  let noExtraction := compare model { snapshot with items := [] }
  let wrongEdition := compare model {snapshot with edition := snapshot.edition ++ "-other"}
  let unsupported := compare model (mutate model snapshot (fun r => {r with scope := "未核对的局部范围"}))
  let contradictory := compare model (mutate model snapshot (fun r => {r with when := different}))
  let missingDate := compare model (mutate model snapshot (fun r => {r with when := ""}))
  [baseline == ⟨some true, some true⟩,
   shifted == ⟨some true, some false⟩,
   wrongQuote == ⟨some false, some true⟩,
   noExtraction == ⟨none, none⟩,
   wrongEdition == ⟨none, none⟩,
   unsupported == ⟨some true, none⟩,
   contradictory == ⟨some true, none⟩,
   missingDate == ⟨some true, none⟩]

end CnLawNormVerify.TemporalValidity
