/-!
# CnLaw.Kernel.Basic — 中国法律形式化核心原语

对标 `lexifina/lean-us-law` 的 `UsLaw/Kernel/Basic.lean` 并针对中国成文法体系扩展：
1. 用 `NormLevel` 和 `outranks` 比较语料清单的分类层序，供生成骨架核对配对关系；
2. 用 `OpenTextureTag` 记录“合理期限”“情节严重”“公序良俗”等显性用语的词表命中，
   供建模时查阅；
3. 定义条文（`Sec`）、带 O(1) 索引位置的规范定位（`Loc`）、交叉引用（`Ref`）与法典/法规载体（`Statute`），
   并提供经 Lean 4 内核验证的可靠性定理（`Sec.live_has`、`Loc.valid_has`、`Loc.inForce_live`、`Ref.ok_sound`）。
-/

namespace CnLaw

/-- 语料的规范类型与既有目录层序。实际法定位阶、管辖范围、变通和裁决条件见 2023 年《立法法》语义模块。 -/
inductive NormLevel where
  | constitution            -- 宪法（rank 0）
  | nationalLaw             -- 法律（全国人大及其常委会，rank 1）
  | adminRegulation         -- 行政法规（国务院，rank 2）
  | supervisionRegulation   -- 监察法规（国家监委，rank 2）
  | judicialInterpretation  -- 司法解释（最高法、最高检，rank 3）
  | departmentalRule        -- 部门规章（rank 4）
  | localRegulation         -- 地方性法规（rank 4）
  | normativeDocument       -- 规范性文件（rank 5）
  deriving DecidableEq, Repr, Inhabited

namespace NormLevel

def rank : NormLevel → Nat
  | .constitution => 0
  | .nationalLaw => 1
  | .adminRegulation => 2
  | .supervisionRegulation => 2
  | .judicialInterpretation => 3
  | .departmentalRule => 4
  | .localRegulation => 4
  | .normativeDocument => 5

def outranks (upper lower : NormLevel) : Bool :=
  upper.rank < lower.rank

def labelZh : NormLevel → String
  | .constitution => "宪法"
  | .nationalLaw => "法律"
  | .adminRegulation => "行政法规"
  | .supervisionRegulation => "监察法规"
  | .judicialInterpretation => "司法解释"
  | .departmentalRule => "部门规章"
  | .localRegulation => "地方性法规"
  | .normativeDocument => "规范性文件"

theorem outranks_irrefl (a : NormLevel) : a.outranks a = false := by
  cases a <;> rfl

theorem outranks_trans {a b c : NormLevel}
    (hab : a.outranks b = true) (hbc : b.outranks c = true) :
    a.outranks c = true := by
  unfold outranks at *
  simp only [decide_eq_true_eq] at *
  omega

end NormLevel

/-- 规范条文的效力状态。 -/
inductive Status where
  | inForce   -- 现行有效
  | repealed  -- 已废止
  | amended   -- 已被修正/取代
  | reserved  -- 保留/空缺
  | unknown   -- 未知
  deriving DecidableEq, Repr, Inhabited

/--
条文中显性不确定或裁量用语的词表标签，供人工复核。
未命中的概念也可能在边界案件中产生歧义；事实归类由语义模型作为外部输入接收。
-/
inductive OpenTextureTag where
  | indeterminateStandard  -- 不确定法律概念（如“重大误解”“其他合理理由”）
  | discretionaryMay       -- 授权性裁量（如“可以”“酌情”）
  | fairnessOrGoodFaith    -- 诚实信用/公平原则（如“诚实信用”“显失公平”）
  | severityThreshold      -- 程度阈值（如“情节严重”“明显不当”）
  | reasonableScope        -- 合理范围/期限（如“合理期限”“必要限度”）
  | publicOrderGoodMorals  -- 公序良俗/社会公共利益
  deriving DecidableEq, Repr, Inhabited

namespace OpenTextureTag

def labelZh : OpenTextureTag → String
  | .indeterminateStandard => "不确定概念"
  | .discretionaryMay => "裁量授权（可以/酌情）"
  | .fairnessOrGoodFaith => "诚信/公平原则"
  | .severityThreshold => "程度阈值（严重/明显）"
  | .reasonableScope => "合理范围/期限"
  | .publicOrderGoodMorals => "公序良俗/公共利益"

end OpenTextureTag

/-- 点号后的字符是印刷编号，不是小数值。保留所有零。 -/
def validArticleDigits (digits : String) : Bool :=
  !digits.isEmpty && digits.toList.all Char.isDigit

/-- 正式条号的互斥形态。普通条号没有增设号，点号也不是增设号。 -/
inductive ArticleExtension where
  | plain
  | inserted (number : Nat) (positive : 0 < number)
  | dotted (digits : String) (valid : validArticleDigits digits = true)
  deriving DecidableEq, Repr, Inhabited

namespace ArticleExtension

/-- 仅供兼容既有语料的数字后缀：零解码为无后缀，而非「之零」。 -/
def fromLegacy : Nat → ArticleExtension
  | 0 => .plain
  | n + 1 => .inserted (n + 1) (Nat.zero_lt_succ n)

instance (n : Nat) : OfNat ArticleExtension n := ⟨fromLegacy n⟩
instance : Coe Nat ArticleExtension := ⟨fromLegacy⟩

end ArticleExtension

/-- 唯一的版内条文身份。旧双字段构造暂可编译，以便存量迁移；
作者应使用普通、增设、点号的显式构造入口。 -/
structure ArticleId where
  base : Nat
  extension : ArticleExtension := .plain
  deriving DecidableEq, Repr, Inhabited

namespace ArticleId

/-- 普通编号。 -/
def ordinary (n : Nat) : ArticleId := ⟨n, .plain⟩

/-- 无独立编号的正文（历史语料的 body 地址，不是第零条）。 -/
def body : ArticleId := ordinary 0

def inserted (n suffix : Nat) (positive : 0 < suffix := by decide) : ArticleId :=
  ⟨n, .inserted suffix positive⟩

def dotted (part : Nat) (digits : String) (valid : validArticleDigits digits = true := by decide) :
    ArticleId := ⟨part, .dotted digits valid⟩

instance (n : Nat) : OfNat ArticleId n := ⟨ordinary n⟩

/-- 只在普通/增设体系内适配旧的数字接口；点号不可丢失而假冒普通条。 -/
def numberedParts? (a : ArticleId) : Option (Nat × Nat) :=
  match a.extension with
  | .plain => some (a.base, 0)
  | .inserted n _ => some (a.base, n)
  | .dotted .. => none

/-- 兼容旧外部键的显示，不用于比较或推定正文顺序。 -/
def key (a : ArticleId) : String :=
  match a.extension with
  | .plain => toString a.base
  | .inserted n _ => toString a.base ++ "_" ++ toString n
  | .dotted digits _ => toString a.base ++ "." ++ digits

/-- 仅普通/增设编号的数字顺序诊断；点号须用已核对的 ArticleSpan 顺序。 -/
def before (a b : ArticleId) : Bool :=
  match a.numberedParts?, b.numberedParts? with
  | some (x, s), some (y, t) => decide (x < y ∨ (x = y ∧ s < t))
  | _, _ => false

/-- 仅普通/增设编号的连续性诊断。 -/
def followedBy (a b : ArticleId) : Bool :=
  match a.numberedParts?, b.numberedParts? with
  | some (x, s), some (y, t) =>
    decide ((y = x ∧ t = s + 1) ∨ (y = x + 1 ∧ t = 0))
  | _, _ => false

theorem followedBy_before {a b : ArticleId} (h : a.followedBy b = true) :
    a.before b = true := by
  cases ha : a.numberedParts? with
  | none => simp [followedBy, ha] at h
  | some pairA =>
    cases hb : b.numberedParts? with
    | none => simp [followedBy, ha, hb] at h
    | some pairB =>
      rcases pairA with ⟨x, s⟩
      rcases pairB with ⟨y, t⟩
      simp [followedBy, before, ha, hb] at h ⊢
      omega

end ArticleId

/-- 条文内部的任意深度结构路径（1-based 序数列表）：
`[]` 表示条文自身，`[p]` 表示第 `p` 款，`[p, i]` 表示第 `p` 款第 `i` 项，`[p, i, s]` 表示第 `s` 目，依此类推。 -/
abbrev StructuralPath := List Nat

/--
单条法律条文（Section）。
`subs` 记录每一款的路径（如 `"1"` 表示第一款，`"2"` 表示第二款，依此类推，遵循《立法技术规范》将“项”归并入所属“款”）及其效力状态。
-/
structure Sec where
  id : String
  lawId : String
  articleNo : Nat
  status : Status
  subs : List (String × Status)
  openTexture : List OpenTextureTag := []
  sourceFile : String := ""
  lineNo : Nat := 0
  articleSuffix : ArticleExtension := .plain
  /-- Printed paths below a paragraph, relative to this article. -/
  childPaths : List (List Nat) := []
  deriving DecidableEq, Repr, Inhabited

namespace Sec

def articleId (s : Sec) : ArticleId := ⟨s.articleNo, s.articleSuffix⟩

/-- 路径 `path` 是否存在（`""` 表示条文自身）。 -/
def has (s : Sec) (path : String) : Bool :=
  path == "" || s.subs.any (fun x => x.1 == path)

/-- 路径 `path` 是否存在且现行有效。 -/
def live (s : Sec) (path : String) : Bool :=
  s.status == .inForce && (path == "" || s.subs.any (fun x => x.1 == path && x.2 == .inForce))

/-- 统计指定路径 `path` 在款列表中的出现次数（大于等于 2 表示编号重复）。 -/
def count (s : Sec) (path : String) : Nat :=
  (s.subs.filter (fun x => x.1 == path)).length

/-- 核对单个路径的原始登记；深层路径必须另外验证祖先。 -/
private def recordedPath (s : Sec) (path : StructuralPath) : Bool :=
  match path with
  | [] => true
  | [n + 1] => s.has (toString (n + 1))
  | _ => s.childPaths.contains path

/-- 检验路径及所有祖先是否存在，且各层均为正序数。
原文登记是输入，不应仅凭一个孤立的深层路径认定该位置存在。 -/
def hasPath (s : Sec) (path : StructuralPath) : Bool :=
  path.all (fun n => decide (0 < n)) &&
  (List.range (path.length + 1)).all (fun n => s.recordedPath (path.take n))

theorem hasPath_nil (s : Sec) : s.hasPath [] = true := rfl

theorem hasPath_paragraph (s : Sec) (n : Nat) :
    s.hasPath [n + 1] = s.has (toString (n + 1)) := by
  simp [hasPath, recordedPath, List.range_succ]

theorem hasPath_positive {s : Sec} {path : StructuralPath}
    (h : s.hasPath path = true) : ∀ n ∈ path, 0 < n := by
  intro n hn
  exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 n hn)

/-- 合法路径的任意前缀仍为合法路径。 -/
theorem hasPath_take {s : Sec} {path : StructuralPath}
    (h : s.hasPath path = true) (k : Nat) :
    s.hasPath (path.take k) = true := by
  obtain ⟨hpos, hprefix⟩ := Bool.and_eq_true_iff.mp h
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro n hn
    exact List.all_eq_true.mp hpos n (List.mem_of_mem_take hn)
  · apply List.all_eq_true.mpr
    intro n hn
    have hle : n ≤ (path.take k).length := by
      have := List.mem_range.mp hn
      omega
    rw [List.length_take] at hle
    have hnk : n ≤ k := Nat.le_trans hle (Nat.min_le_left _ _)
    have hnp : n ≤ path.length := Nat.le_trans hle (Nat.min_le_right _ _)
    rw [List.take_take, Nat.min_eq_left hnk]
    apply List.all_eq_true.mp hprefix n
    exact List.mem_range.mpr (Nat.lt_succ_of_le hnp)

/-- 合法的深层定位必须具有原文登记，不能凭空补造。 -/
theorem hasPath_deep_mem {s : Sec} {a b : Nat} {rest : StructuralPath}
    (h : s.hasPath (a :: b :: rest) = true) : a :: b :: rest ∈ s.childPaths := by
  have hp := (Bool.and_eq_true_iff.mp h).2
  have him := List.mem_range.mpr (Nat.lt_succ_self (a :: b :: rest).length)
  have hrec := List.all_eq_true.mp hp _ him
  simpa [recordedPath] using hrec

-- 合成结构回归：孤立的深层登记、零序数均不可作为合法定位。
private def pathFixture : Sec :=
  { id := "fixture", lawId := "fixture_law", articleNo := 1
    status := .inForce, subs := [("1", .inForce)]
    childPaths := [[1, 2], [1, 2, 3], [1, 4, 5], [1, 0], [0]] }

example : pathFixture.hasPath [1, 2, 3] = true := by decide
example : pathFixture.hasPath [1, 4, 5] = false := by decide
example : pathFixture.hasPath [1, 0] = false := by decide
example : pathFixture.hasPath [0] = false := by decide

theorem live_has {s : Sec} {p : String} (h : s.live p = true) : s.has p = true := by
  unfold live at h
  unfold has
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h ⊢
  obtain ⟨_, h | ⟨x, hx, hx2⟩⟩ := h
  · exact Or.inl h
  · exact Or.inr ⟨x, hx, hx2.1⟩

end Sec

/-- 取列表中第 `i` 个元素（从 0 开始），用于 O(1) 定位（避免长列表线性扫描）。 -/
def nth : List (String × Status) → Nat → Option (String × Status)
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n

theorem nth_mem : ∀ (l : List (String × Status)) (i : Nat) (x : String × Status), nth l i = some x → x ∈ l
  | [], _, _, h => by simp [nth] at h
  | y :: ys, 0, x, h => by
      simp only [nth, Option.some.injEq] at h
      subst h
      exact List.mem_cons.2 (Or.inl rfl)
  | y :: ys, i + 1, x, h => by
      simp only [nth] at h
      exact List.mem_cons.2 (Or.inr (nth_mem ys i x h))

/--
规范定位点（`Loc`）：指向某条文或其下的某一款，并附带 `idx` 索引以实现内核级快速核验。
-/
structure Loc where
  sec : Sec
  path : String
  idx : Option Nat
  deriving DecidableEq, Repr, Inhabited

namespace Loc

def valid (l : Loc) : Bool :=
  match l.idx with
  | none => l.path == ""
  | some i =>
    match nth l.sec.subs i with
    | some x => x.1 == l.path
    | none => false

def inForce (l : Loc) : Bool :=
  l.sec.status == .inForce &&
  match l.idx with
  | none => l.path == ""
  | some i =>
    match nth l.sec.subs i with
    | some x => x.1 == l.path && x.2 == .inForce
    | none => false

theorem valid_has {l : Loc} (h : l.valid = true) : l.sec.has l.path = true := by
  obtain ⟨s, p, i⟩ := l
  cases i with
  | none =>
    simp only [valid, beq_iff_eq] at h
    simp [Sec.has, h]
  | some i =>
    simp only [valid] at h
    cases hx : nth s.subs i with
    | none => simp [hx] at h
    | some x =>
      simp only [hx, beq_iff_eq] at h
      unfold Sec.has
      simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
      exact Or.inr ⟨x, nth_mem s.subs i x hx, h⟩

theorem inForce_live {l : Loc} (h : l.inForce = true) : l.sec.live l.path = true := by
  obtain ⟨s, p, i⟩ := l
  cases i with
  | none =>
    simp only [inForce, Bool.and_eq_true, beq_iff_eq] at h
    simp [Sec.live, h.1, h.2]
  | some i =>
    simp only [inForce, Bool.and_eq_true, beq_iff_eq] at h
    cases hx : nth s.subs i with
    | none => simp [hx] at h
    | some x =>
      simp only [hx, Bool.and_eq_true, beq_iff_eq] at h
      unfold Sec.live
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
      exact ⟨h.1, Or.inr ⟨x, nth_mem s.subs i x hx, h.2⟩⟩

/-- 将传统条/款定位 `Loc` 转换为统一结构路径；非法定位或非编号款返回 `none`。 -/
def structuralPath? (l : Loc) : Option StructuralPath :=
  if !l.valid then none
  else match l.idx with
  | none => some []
  | some i =>
    if toString (i + 1) == l.path then some [i + 1] else none

theorem structuralPath_hasPath {l : Loc} {path : StructuralPath}
    (h : l.structuralPath? = some path) : l.sec.hasPath path = true := by
  unfold structuralPath? at h
  cases hv : l.valid with
  | false => simp [hv] at h
  | true =>
    cases hi : l.idx with
    | none =>
      simp [hv, hi] at h
      subst h
      rfl
    | some i =>
      simp only [hv, hi, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · rename_i heq
        cases h
        have hhas : l.sec.has l.path = true := valid_has hv
        have hp : toString (i + 1) = l.path := beq_iff_eq.mp heq
        simpa [Sec.hasPath_paragraph, hp] using hhas
      · cases h

end Loc

/-- 条文间的显式交叉引用（如“依照本法第四十七条的规定”）。 -/
structure Ref where
  site : Loc
  target : Loc
  words : String
  deriving DecidableEq, Repr, Inhabited

namespace Ref

def ok (r : Ref) : Bool :=
  r.site.inForce && r.target.inForce

theorem ok_sound {r : Ref} (h : r.ok = true) :
    r.site.sec.live r.site.path = true ∧ r.target.sec.live r.target.path = true := by
  unfold ok at h
  simp only [Bool.and_eq_true] at h
  exact ⟨Loc.inForce_live h.1, Loc.inForce_live h.2⟩

end Ref

/-- 一部完整法律、行政法规或司法解释的结构化表示。 -/
structure Statute where
  id : String
  titleZh : String
  titleEn : String
  level : NormLevel
  enactedDate : String
  effectiveDate : String
  chinaLawPath : String
  expectedStartArticle : Nat := 1
  sections : List Sec
  deriving DecidableEq, Repr, Inhabited

end CnLaw
