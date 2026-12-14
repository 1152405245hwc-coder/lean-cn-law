import CnLaw.Kernel.Edition

/-! 法源身份、版本定位与原文。只记录来源，不承载模型或法律解释判断。 -/
namespace CnLaw.LawSource

/-- 已登记法律标识与作者自定义待登记键分开。自定义键即使等于正式编号也不自动确认。
正式法名用于候选提示，不证明版别对应。 -/
inductive LawIdentity where
  | registered (id : String)
  | pending (customKey officialTitle : String)
  deriving DecidableEq, Repr

/-- 精确的版本及条款位置。版别日的语义由来源元数据确定。 -/
structure Provision where
  law : LawIdentity
  edition : String
  article : ArticleId
  paragraph : String
  deriving DecidableEq, Repr

/-- 先于法律模型声明的法源对象。此对象只定位原文，不要求已有抽取 Norm。 -/
structure SourceText where
  provision : Provision
  quotation : String
  deriving DecidableEq

/-- 法源引用明确版别，不从当前日期推定最新版本。 -/
def SourceText.inEdition (edition : CnLaw.Edition.Reference) (article : ArticleId)
    (paragraph : String) (quotation : String) : SourceText :=
  ⟨⟨.registered edition.instrument, edition.key, article, paragraph⟩, quotation⟩

end CnLaw.LawSource
