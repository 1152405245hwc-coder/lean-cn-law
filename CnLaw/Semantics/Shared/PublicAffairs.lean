import CnLaw.Kernel.LegalModel.Attributes

/-!
# 公共事业领域的共享词汇

本类型提供可复用的主题身份，不给出各法中事业范围的统一定义，更不授予职权。
调用方须以自己的法源及解释说明所涉事项、主体、动作和适用范围。
科学与技术分别表示；“科技”“科教”等复合术语如何对应，不能仅凭字面自动决定。
-/
namespace CnLaw.Semantics.Shared.PublicAffairs

@[legal_auxiliary "跨法主题词汇，不代表统一法定外延或职权"]
inductive Field where
  | education | science | technology | culture | health | sports | familyPlanning
  deriving DecidableEq, Repr

end CnLaw.Semantics.Shared.PublicAffairs
