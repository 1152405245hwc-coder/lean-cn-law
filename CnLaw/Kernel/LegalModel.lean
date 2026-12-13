import CnLaw.Kernel.LawSource
import CnLaw.Kernel.Interpretation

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

end LegalModel
end CnLaw
