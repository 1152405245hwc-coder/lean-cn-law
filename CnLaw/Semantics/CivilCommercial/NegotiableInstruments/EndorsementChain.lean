import CnLaw.Kernel.LegalModel.Attributes

/-!
# 票据法第30、31条 · 被背书人补记和转让背书的连续性
《中华人民共和国票据法》2004-08-28 修正施行。
https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=10593
最高人民法院关于审理票据纠纷案件若干问题的规定，2020 年修正，2021-01-01 施行。
https://cicc.court.gov.cn/html/1/380/385/12842.html
限两份文本共同适用的境内普通纸质汇票。核对经过确认的票面身份衔接，
不从形式连续推定善意、签章真实或实体权利终局归属。
-/

namespace CnLaw.Semantics.NegotiableInstruments.EndorsementChain
open CnLaw

@[legal_source] def namedText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 30, "1"⟩
  quotation := "汇票以背书转让或者以背书将一定的汇票权利授予他人行使时，必须记载被背书人名称。"

@[legal_source] def supplementText : LawSource.SourceText where
  provision := ⟨.pending "spc-bill-disputes-2020" "最高人民法院关于审理票据纠纷案件若干问题的规定",
    "2021-01-01", 48, "1"⟩
  quotation := "依照票据法第二十七条和第三十条的规定，背书人未记载被背书人名称即将票据交付他人的，持票人在票据被背书人栏内记载自己的名称与背书人记载具有同等法律效力。"

/-- 同一汇票上的单次转让背书。身份均用已核定的同一套编号表示。
signer 是背书签章人。original 是背书人记载的被背书人。
holderFill 是交付后持票人亲自在被背书人栏补记的（持票人，所记名称）。 -/
@[legal_model] structure Entry where
  signer : Nat
  original : Option Nat
  holderFill : Option (Nat × Nat)

@[legal_model] def endorsee : LegalModel (Entry → Option Nat) :=
  ⟨{ source := namedText
     methods := [.literal, .systematic]
     conclusion := "限转让背书。背书人记载与交付后持票人依法自填本名两条路径均可提供衔接身份。"
     supporting := [⟨supplementText, .relatedProvision, "交付时空白，持票人在被背书人栏填写自己名称的效力。"⟩]
     scopeNote := "空白未补、两种记录并存或补记他人姓名时，不据这两条路径确认身份。"
     externalFacts := ["交付事实、票面原记载、补记者为当时持票人、补记位置与内容、身份同一性。"] },
   fun e => match e.original, e.holderFill with
   | some n, none => some n
   | none, some (h, n) => if h = n then some n else none
   | _, _ => none⟩

theorem name_iff (e : Entry) (n : Nat) :
    endorsee.expected e = some n ↔
      (e.original = some n ∧ e.holderFill = none) ∨
      (e.original = none ∧ e.holderFill = some (n, n)) := by
  rcases e with ⟨s, _ | a, _ | ⟨h, b⟩⟩ <;> simp [endorsee]
  grind

theorem own_name (s h : Nat) :
    endorsee.expected ⟨s, none, some (h, h)⟩ = endorsee.expected ⟨s, some h, none⟩ := by
  simp [endorsee]

theorem other_name (s h n : Nat) (hne : h ≠ n) :
    endorsee.expected ⟨s, none, some (h, n)⟩ = none := by
  simp [endorsee, hne]

theorem conflicting_records (s a h b : Nat) :
    endorsee.expected ⟨s, some a, some (h, b)⟩ = none := rfl

@[legal_source] def evidenceText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 31, "1"⟩
  quotation := "以背书转让的汇票，背书应当连续。持票人以背书的连续，证明其汇票权利；非经背书转让，而以其他合法方式取得汇票的，依法举证，证明其汇票权利。"

@[legal_source] def connectionText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 31, "2"⟩
  quotation := "前款所称背书连续，是指在票据转让中，转让汇票的背书人与受让汇票的被背书人在汇票上的签章依次前后衔接。"

@[legal_source] def endpointsText : LawSource.SourceText where
  provision := ⟨.pending "spc-bill-disputes-2020" "最高人民法院关于审理票据纠纷案件若干问题的规定",
    "2021-01-01", 49, "1"⟩
  quotation := "依照票据法第三十一条的规定，连续背书的第一背书人应当是在票据上记载的收款人，最后的票据持有人应当是最后一次背书的被背书人。"

/-- 以当前应签章者为起点，逐手核对签章与记名。空后缀只返回当前身份。 -/
@[legal_model] def follow : Nat → List Entry → Option Nat
  | p, [] => some p
  | p, e :: es =>
    if p = e.signer then (endorsee.expected e).bind fun n => follow n es else none

@[legal_model] def endpoint : LegalModel (Nat → List Entry → Option Nat) :=
  ⟨{ source := evidenceText
     methods := [.literal, .systematic]
     conclusion := "从票载收款人开始，非空转让背书每手签章和被背书人依次衔接时，返回可与末位持票人比对的唯一身份。"
     supporting := [⟨connectionText, .relatedProvision, "每手受让人与下一手转让人须衔接。"⟩,
                    ⟨endpointsText, .relatedProvision, "首手是收款人，末手被背书人与最后持票人相同。"⟩,
                    ⟨namedText, .relatedProvision, "核对每手被背书人。"⟩,
                    ⟨supplementText, .relatedProvision, "持票人依法补记自己的名称。"⟩]
     scopeNote := "与 some 持票人编号相等才通过。无背书、断链或记录不足均不能据本路径证明，其他合法取得须另行举证。"
     externalFacts := ["汇票及交付、可转让性、签章形式、票载收款人、实际持票人、依次排列的完整转让背书记录。"] },
   fun p es => match es with
   | [] => none
   | _ :: _ => follow p es⟩

theorem empty_not_proof (p : Nat) : endpoint.expected p [] = none := rfl

theorem single_iff (p h : Nat) (e : Entry) :
    endpoint.expected p [e] = some h ↔ p = e.signer ∧ endorsee.expected e = some h := by
  change follow p [e] = some h ↔ _
  rw [follow]
  split <;> cases he : endorsee.expected e <;> simp_all [follow]

theorem wrong_first (p : Nat) (e : Entry) (es : List Entry) (h : p ≠ e.signer) :
    endpoint.expected p (e :: es) = none := by
  change follow p (e :: es) = none
  rw [follow, ite_eq_right h]

@[legal_auxiliary "逐段计算与一次计算的等价性"]
private theorem follow_append (p : Nat) (xs ys : List Entry) :
    follow p (xs ++ ys) = (follow p xs).bind (fun n => follow n ys) := by
  induction xs generalizing p with
  | nil => rfl
  | cons e xs ih =>
    simp only [List.cons_append, follow]
    split
    · cases endorsee.expected e with
      | none => rfl
      | some n => exact ih n
    · rfl

/-- 在任意非空前段之后再背书，前段末位必须就是新一手的签章人。 -/
theorem append_one_iff (p h : Nat) (xs : List Entry) (hne : xs ≠ []) (e : Entry) :
    endpoint.expected p (xs ++ [e]) = some h ↔
      endpoint.expected p xs = some e.signer ∧ endorsee.expected e = some h := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    change follow p ((x :: xs) ++ [e]) = some h ↔
      follow p (x :: xs) = some e.signer ∧ _
    rw [follow_append]
    cases follow p (x :: xs) with
    | none => simp
    | some n => simpa [endpoint] using single_iff n h e

/-- 只往后追加任意多记录，无法修复已经断裂的非空前段。 -/
theorem broken_prefix (p : Nat) (xs ys : List Entry) (hne : xs ≠ [])
    (h : endpoint.expected p xs = none) :
    endpoint.expected p (xs ++ ys) = none := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    change follow p (x :: xs) = none at h
    change follow p ((x :: xs) ++ ys) = none
    rw [follow_append, h]
    rfl

theorem mismatched_middle (p q : Nat) (xs : List Entry) (e : Entry) (ys : List Entry)
    (h : endpoint.expected p xs = some q) (hne : q ≠ e.signer) :
    endpoint.expected p (xs ++ e :: ys) = none := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    change follow p (x :: xs) = some q at h
    change follow p ((x :: xs) ++ e :: ys) = none
    rw [follow_append, h]
    exact wrong_first q e ys hne

theorem self_fill_anywhere (p s h : Nat) (xs ys : List Entry) :
    endpoint.expected p (xs ++ ⟨s, none, some (h, h)⟩ :: ys) =
    endpoint.expected p (xs ++ ⟨s, some h, none⟩ :: ys) := by
  have step (n : Nat) :
      follow n (⟨s, none, some (h, h)⟩ :: ys) = follow n (⟨s, some h, none⟩ :: ys) := by
    simp only [follow, own_name]
  cases xs with
  | nil => exact step p
  | cons x xs =>
    change follow p ((x :: xs) ++ _) = follow p ((x :: xs) ++ _)
    rw [follow_append, follow_append]
    simp only [step]

/-- 末手记名与主张权利的持票人不符，即使其余背书完好，也不能沿该链证明。 -/
theorem wrong_last (p h : Nat) (xs : List Entry) (e : Entry)
    (bad : endorsee.expected e ≠ some h) :
    endpoint.expected p (xs ++ [e]) ≠ some h := by
  cases xs with
  | nil => exact fun he => bad (((single_iff p h e).mp he).2)
  | cons x xs => exact fun he => bad (((append_one_iff p h (x :: xs) (by simp) e).mp he).2)

/-- 限首手交付时留白、次手记名。持票人身份必须与后续签章衔接。 -/
theorem fill_between (p h n s t u : Nat) :
    endpoint.expected p [⟨s, none, some (h, n)⟩, ⟨t, some u, none⟩] = some u ↔
      p = s ∧ h = n ∧ n = t := by
  change endpoint.expected p ([⟨s, none, some (h, n)⟩] ++ [⟨t, some u, none⟩]) = some u ↔ _
  rw [append_one_iff p u [⟨s, none, some (h, n)⟩] (by simp) ⟨t, some u, none⟩,
      single_iff, name_iff, name_iff]
  simp
  grind

-- 收款人1，依次转给2、3、4。中间持票人自填本名可以衔接，留白或冒填他名均不能据此衔接。
example :
    let a : Entry := ⟨1, some 2, none⟩
    let b : Entry := ⟨2, none, some (3, 3)⟩
    let c : Entry := ⟨3, some 4, none⟩
    endpoint.expected 1 [a,b,c] = some 4 ∧
    endpoint.expected 1 [a,{b with holderFill := none},c] = none ∧
    endpoint.expected 1 [a,{b with holderFill := some (9, 3)},c] = none := by decide

-- 两端无误仍需核对中间签章。末位持票人5无法由末手记名4直接证明。
example :
    let a : Entry := ⟨1, some 2, none⟩
    let b : Entry := ⟨2, some 4, none⟩
    endpoint.expected 1 [a,{b with signer := 3}] = none ∧
    endpoint.expected 3 [a,b] = none ∧
    endpoint.expected 1 [a,b] ≠ some 5 := by decide

end CnLaw.Semantics.NegotiableInstruments.EndorsementChain
