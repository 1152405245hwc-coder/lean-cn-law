import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Edition

/-!
# 宪法版本的统一身份

本文件复用 Kernel 的版本和文本地址结构，仅提供本法版本身份与已经固定的文本见证。
列出四次独立制宪及其修正后的版别，身份存在不代表已经取得独立整合正文或已完成模型。
目前法律模型实际使用1982年原始文本及1993、2004、2018年修正文本。
各专题可通过限定版本集合接收经过该模型核对的版本；身份可统一比较，不因共同使用类型自动扩大适用范围。
-/
namespace CnLaw.Semantics.Constitution

inductive Edition where
  | enacted1954 | enacted1975 | enacted1978 | amended1979 | amended1980
  | enacted1982 | amended1988 | amended1993 | amended1999 | amended2004 | amended2018
  deriving DecidableEq, Repr

/-- 本法唯一版别身份关联。四次独立制宪及七次修正的日期键
取自 corpus/constitution-history 中已固定正文或修正案的通过日期。
登记身份并不推定存在独立整合后的全篇正文，更不将通过日一律视为施行日。
完整正文与效力窗口的联合见证仍由下方独立证据决定。 -/
@[legal_edition_family]
def constitutionFamily : CnLaw.Edition.Family Edition :=
  let title := "中华人民共和国宪法"
  { instrument := "cn_01_001"
    registered := [(.enacted1954, ⟨⟨"cn_01_001", "1954-09-20"⟩, title⟩),
      (.enacted1975, ⟨⟨"cn_01_001", "1975-01-17"⟩, title⟩),
      (.enacted1978, ⟨⟨"cn_01_001", "1978-03-05"⟩, title⟩),
      (.amended1979, ⟨⟨"cn_01_001", "1979-07-01"⟩, title⟩),
      (.amended1980, ⟨⟨"cn_01_001", "1980-09-10"⟩, title⟩),
      (.enacted1982, ⟨⟨"cn_01_001", "1982-12-04"⟩, title⟩),
      (.amended1988, ⟨⟨"cn_01_001", "1988-04-12"⟩, title⟩),
      (.amended1993, ⟨⟨"cn_01_001", "1993-03-29"⟩, title⟩),
      (.amended1999, ⟨⟨"cn_01_001", "1999-03-15"⟩, title⟩),
      (.amended2004, ⟨⟨"cn_01_001", "2004-03-14"⟩, title⟩),
      (.amended2018, ⟨⟨"cn_01_001", "2018-03-11"⟩, title⟩)]
    nonempty := by decide
    sameInstrument := by decide
    uniqueKeys := by decide
    uniqueValues := by decide }

/-- 专题只接受已有依据的版本集合；此类型不另分配版本身份。 -/
@[legal_auxiliary "把同一版别身份限制在专题已核对的版本集合"]
abbrev ScopedEdition (editions : List Edition) := CnLaw.Edition.Selection editions

namespace ScopedEdition

@[legal_auxiliary "构造受限版本输入，成员证明防止扩大模型范围"]
def enacted1982 {es : List Edition} (h : Edition.enacted1982 ∈ es := by decide) : ScopedEdition es :=
  ⟨.enacted1982, h⟩

@[legal_auxiliary "构造受限版本输入，不改变版本身份"]
def amended1993 {es : List Edition} (h : Edition.amended1993 ∈ es := by decide) : ScopedEdition es :=
  ⟨.amended1993, h⟩

@[legal_auxiliary "构造受限版本输入，不改变版本身份"]
def amended2004 {es : List Edition} (h : Edition.amended2004 ∈ es := by decide) : ScopedEdition es :=
  ⟨.amended2004, h⟩

@[legal_auxiliary "构造受限版本输入，不改变版本身份"]
def amended2018 {es : List Edition} (h : Edition.amended2018 ∈ es := by decide) : ScopedEdition es :=
  ⟨.amended2018, h⟩

end ScopedEdition

/-! ## 已固定的修正前后正文（监察机关沿革核验所用）

正文摘要来自 corpus/constitution-history/sources.json，并以实际文本字节校验。
路径只是本历史文本集合的文本身份，不宣称旧版已经进入全国 Norm 登记。
-/

/-- 2004年修正文本至2018年修正案生效前。 -/
@[legal_auxiliary "固定历史正文的版本元数据；有效期供统一版本内核选择"]
def edition2004 : CnLaw.Edition.Version :=
  ⟨"cn_01_001", "constitution-history/edition-2004.txt",
   "d8deb870558057f3b9297a917a195ff300879a8eda713cbe5787798afbe87385",
   20040314, some (20180311, .superseded)⟩

/-- 2018年修正文本；当前历史记录未给出终止日期。 -/
@[legal_auxiliary "固定历史正文的版本元数据，不代替版本适用审查"]
def edition2018 : CnLaw.Edition.Version :=
  ⟨"cn_01_001", "constitution-history/edition-2018.txt",
   "68431ae41b965d0f9c2c06588f0933873c91c6b7e8de1987f865a63485804cdb",
   20180311, none⟩

/-- 仅返回本文件已固定的两版正文，其他身份不伪造摘要或适用窗口。 -/
@[legal_auxiliary "从统一版别身份选择已固定的正文元数据；缺数据返回 none"]
def Edition.pinnedText : Edition → Option CnLaw.Edition.Version
  | .amended2004 => some edition2004
  | .amended2018 => some edition2018
  | _ => none

/-- 公共选版入口；专题仍可明确限定已核对的版别集合。 -/
@[legal_auxiliary "复用统一版别窗口查询，不决定个案适用"]
def textInForceOn (editions : List Edition) (day : CnLaw.Edition.Day) : CnLaw.Edition.Lookup :=
  constitutionFamily.textAt Edition.pinnedText editions day

@[legal_auxiliary "正文查表后回到同一统一版别身份"]
def editionInForceOn (editions : List Edition) (day : CnLaw.Edition.Day) : Option Edition :=
  constitutionFamily.identityAt Edition.pinnedText editions day

-- 法名来自已核对的宪法文本；同名的2004年、2018年文本仍是不同版本。
example : constitutionFamily.namedReference? .amended2018 =
    some ⟨⟨"cn_01_001", "2018-03-11"⟩, "中华人民共和国宪法"⟩ := by decide
example : CnLaw.Edition.resolveNamed constitutionFamily.namedReferences "中华人民共和国宪法" none = none := rfl
example : CnLaw.Edition.resolveNamed constitutionFamily.namedReferences "中华人民共和国宪法"
    (some "2004-03-14") = some ⟨"cn_01_001", "2004-03-14"⟩ := by decide

example : constitutionFamily.keys.length = 11 := by decide
example : constitutionFamily.reference? .enacted1954 =
    some ⟨"cn_01_001", "1954-09-20"⟩ := by decide
example : constitutionFamily.reference? .amended1980 =
    some ⟨"cn_01_001", "1980-09-10"⟩ := by decide
example : Edition.pinnedText .enacted1954 = none := rfl
example : Edition.pinnedText .enacted1982 = none := rfl
example : Edition.pinnedText .amended1993 = none := rfl

end CnLaw.Semantics.Constitution
