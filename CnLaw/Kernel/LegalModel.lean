import CnLaw.Kernel.LawSource
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.TemporalValidity

/-! 具体法律模型的解释关联。
不加载全国抽取，也不判断解释的法律权威。 -/
namespace CnLaw

/-- 法律模型通过具体解释关联版本化法源，类型为实际模型判断而非抽取字段。 -/
structure LegalModel (α : Type) where
  reading : CnLaw.Interpretation.Reading LawSource.SourceText
  expected : α

namespace LegalModel
open LawSource

/-- 下游定位从解释的法源派生，不在作者模型中另填一份。 -/
def provision (m : LegalModel α) : Provision := m.reading.source.provision
def quotation (m : LegalModel α) : String := m.reading.source.quotation
def supporting (m : LegalModel α) : List SourceText := m.reading.supporting.map (·.source)
def readingCompleteness (m : LegalModel α) : Option Bool := some (m.reading.described && !m.quotation.trimAscii.isEmpty &&
    m.supporting.all (fun s => !s.quotation.trimAscii.isEmpty))

/-- 经登记的效力条款，一处来源可同时承载整体和局部效力事件。 -/
structure ReviewedValidity where
  source : SourceText
  expected : CnLaw.TemporalValidity.Directive
  effectOnly : Bool

/-- 法源及解释与登记效力相连；实际值只从登记对象取得。
作者不另行提供施行日期、效力窗口或重复比较函数。 -/
def validity (reading : CnLaw.Interpretation.Reading SourceText)
    (registered : ReviewedValidity) (_ : reading.source = registered.source) :
    LegalModel CnLaw.TemporalValidity.Directive :=
  ⟨reading, registered.expected⟩

/-- 既有版别事件中的一组条文变迁与前后原文。前后各为列表；
已登记的新增或删除可有单侧空表，未知变迁不构造本对象。 -/
structure ReviewedProvisionChange where
  event : CnLaw.Edition.Event
  change : CnLaw.Edition.Change
  before : List PositionedSource
  after : List PositionedSource
  recorded : change ∈ event.changes
  beforeMatches : before.map PositionedSource.position = change.before
  afterMatches : after.map PositionedSource.position = change.after
  addressesMatch : (before ++ after).all PositionedSource.addressMatches = true
  hasEndpoint : !(before ++ after).isEmpty = true

/-- 每个变迁端点的原文都进入解释证据，而不是只写两个条号。
这记录条文对应关系，不自动声称法律效果等价或修正适用于某个案件。 -/
def provisionChange (registered : ReviewedProvisionChange)
    (primary : Fin (registered.before ++ registered.after).length)
    (methods : List CnLaw.Interpretation.Method) (conclusion scopeNote : String) :
    LegalModel CnLaw.Edition.Change :=
  ⟨{ source := ((registered.before ++ registered.after).get primary).source,
      methods := methods,
      conclusion := conclusion,
      scopeNote := scopeNote,
      supporting := registered.before.map (fun s =>
        ⟨s.source, .historicalText, "登记的变迁前端点"⟩) ++
        registered.after.map (fun s =>
        ⟨s.source, .relatedProvision, "登记的变迁后端点"⟩) },
    registered.change⟩

/-- 明列模型的原文术语与类型化值精确对应。映射关联实际模型声明（包括版别），
正面表内的每个词组非空、互不重复，且它们的值恰好覆盖模型明列集合。
这不声称原文解释已经获得审定；同义词、未列项和开放列举须另有解释。 -/
structure EnumerationMapping (model : LegalModel (List α)) where
  entries : List (String × List α)
  termsPresent : entries.all (fun e => !(e.1 == "") && !e.2.isEmpty) = true
  distinctTerms : (entries.map Prod.fst).Nodup
  distinctValues : (entries.flatMap Prod.snd).Nodup
  complete : (entries.flatMap Prod.snd).Perm model.expected

/-- Canonical words must be readable in this exact source quotation, not
invented from a different edition. Explicit supporting paragraphs of that same
law and edition may supply an item. Alternative expressions remain a separate
interpretive question; this is a structural check only. -/
def EnumerationMapping.sourceTermsPresent {α : Type} {model : LegalModel (List α)}
    (mapping : EnumerationMapping model) : Bool :=
  mapping.entries.all (fun e =>
    !e.1.trimAscii.isEmpty &&
      (model.quotation.contains e.1 || model.supporting.any (fun source =>
        decide (source.provision.law = model.provision.law ∧
          source.provision.edition = model.provision.edition) && source.quotation.contains e.1)))

/-- 仅解码该版本已声明的明列词组；未知词组不猜测。 -/
def EnumerationMapping.decode {α : Type} {model : LegalModel (List α)} (mapping : EnumerationMapping model) (text : String) : Option (List α) :=
  (mapping.entries.find? (fun e => e.1 == text)).map Prod.snd

/-- 对照的法律行为类别；不暴露抽取记录的内部结构。 -/
inductive EnumerationRelation where | authority | procedure | composition
  deriving DecidableEq

/-- 专题作者只声明所解释的主体、前提、原文语句及类型化解码。
正反语句改写为可审查的例子，不直接操作 Norm。 -/
structure EnumerationProjection (model : LegalModel (List α)) where
  relation : EnumerationRelation
  paragraphRelations : List EnumerationRelation
  actor : String
  prerequisites : List String
  decode : String → Option (List α)
  variants : List ((String → String) × Option Bool) := []
  wrongActors : List String := []

/-- 正文版别见证使用已核对的条号标题（包含原文分隔空格）。 -/
structure HistoricalQuotation where
  source : SourceText
  heading : String

end LegalModel
end CnLaw
