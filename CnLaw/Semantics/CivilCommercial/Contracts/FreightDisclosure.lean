import Std

/-!
# Freight disclosure and accompanying documents

《中华人民共和国民法典》第825、826条。
2020-05-28通过，2021-01-01施行。
官方文本：
https://www.court.gov.cn/zixun/xiangqing/233181.html

相关依据：
民法典第577、584、591、592条；
合同编通则司法解释（法释〔2023〕13号）第63、69条，
2023-12-05施行。
https://www.court.gov.cn/zixun/xiangqing/419382.html

本模块针对已经认定的货运事实和单笔承运人损失。
金额单位为整数分。责任触发不等于最终赔偿额。
必要性、重要性、因果关系及手续要求由外部依法认定。
未查明的事实不得直接录入为否定事实。
-/

namespace CnLaw.Semantics.FreightDisclosure

/-- Status of a necessary freight disclosure item.
    Materiality of an omission is externally assessed. -/
inductive Status where
  | accurate
  | falseStatement
  | omittedImportant
  | omittedOther
  deriving DecidableEq, Repr

/-- Causal linkage concerns this item's conduct and the same
    identified carrier loss, not an unrelated loss. -/
structure Item where
  status : Status
  causedLoss : Bool
  deriving DecidableEq, Repr

def Item.accurate (i : Item) : Bool :=
  decide (i.status = .accurate)

def Item.qualifies (i : Item) : Bool :=
  decide
    (i.status = .falseStatement ∨
     i.status = .omittedImportant) &&
  i.causedLoss

/-- The consignee field includes the legally applicable
    named or order-based identification alternative.
    Other necessary particulars form an open-ended list. -/
structure Disclosure where
  consignee : Item
  cargoName : Item
  nature : Item
  weight : Item
  quantity : Item
  deliveryPlace : Item
  otherNecessary : List Item
  deriving DecidableEq, Repr

def Disclosure.items (d : Disclosure) : List Item :=
  [d.consignee, d.cargoName, d.nature,
   d.weight, d.quantity, d.deliveryPlace] ++
    d.otherNecessary

/-- Article 825 paragraph 1: accurate disclosure. -/
def accuracy (d : Disclosure) : Bool :=
  d.items.all Item.accurate

/-- Negative loss data are invalid, not a legal finding
    that the carrier suffered no loss. -/
def lossValid (lossFen : Int) : Bool :=
  decide (0 ≤ lossFen)

/-- Article 825 paragraph 2: statutory liability trigger
    for the identified carrier loss.

    Multiple qualifying defects do not multiply this loss.
    This predicate does not calculate the final award.
-/
def compensationTrigger
    (d : Disclosure) (lossFen : Int) : Bool :=
  decide (0 < lossFen) &&
    d.items.any Item.qualifies

/-- Required procedures may include approval, inspection,
    or other legally required formalities.

    Completion and submission concern all required
    procedures and their corresponding documents.
-/
structure Formalities where
  approvalRequired : Bool
  inspectionRequired : Bool
  otherRequired : Bool
  allCompleted : Bool
  allSubmitted : Bool
  deriving DecidableEq, Repr

def Formalities.required (f : Formalities) : Bool :=
  f.approvalRequired ||
  f.inspectionRequired ||
  f.otherRequired

inductive DocumentOutcome where
  | notRequired
  | satisfied
  | breach
  deriving DecidableEq, Repr

/-- Article 826: independent duty to submit documents
    evidencing completion of the required procedures. -/
def documentOutcome (f : Formalities) : DocumentOutcome :=
  if f.required then
    if f.allCompleted && f.allSubmitted then
      .satisfied
    else
      .breach
  else
    .notRequired

structure Assessment where
  disclosureAccurate : Bool
  validLoss : Bool
  compensationUnder825 : Bool
  documents : DocumentOutcome
  deriving DecidableEq, Repr

def assess
    (d : Disclosure) (lossFen : Int)
    (f : Formalities) : Assessment :=
  ⟨accuracy d,
   lossValid lossFen,
   compensationTrigger d lossFen,
   documentOutcome f⟩

/-- Mandatory disclosure items cannot disappear through
    an empty list of other necessary particulars. -/
theorem declaration_items_nonempty (d : Disclosure) :
    d.items ≠ [] := by
  simp [Disclosure.items]

/-- Representative theorem covering both paragraphs
    of Article 825. The causal witness must be the same
    item that constitutes a qualifying defect. -/
theorem art825_rule_iff
    (d : Disclosure) (lossFen : Int) :
    (accuracy d = true ↔
      ∀ i ∈ d.items, i.status = .accurate) ∧
    (compensationTrigger d lossFen = true ↔
      0 < lossFen ∧
      ∃ i ∈ d.items,
        (i.status = .falseStatement ∨
         i.status = .omittedImportant) ∧
        i.causedLoss = true) := by
  constructor
  · simp [accuracy, Item.accurate, List.all_eq_true]
  · simp [compensationTrigger, Item.qualifies,
          List.any_eq_true]

/-- Changing only causation distinguishes qualifying
    conduct from conduct that does not cause this loss.
    Materiality is an express omission-side condition. -/
theorem item_cause_boundaries (linked : Bool) :
    Item.qualifies ⟨.falseStatement, linked⟩ = linked ∧
    Item.qualifies ⟨.omittedImportant, linked⟩ = linked ∧
    Item.qualifies ⟨.omittedOther, linked⟩ = false ∧
    Item.qualifies ⟨.accurate, linked⟩ = false := by
  cases linked <;> decide

/-- Accurate particulars alone cannot trigger the
    Article 825 paragraph 2 liability path. -/
theorem accurate_excludes_compensation
    (d : Disclosure) (lossFen : Int)
    (h : accuracy d = true) :
    compensationTrigger d lossFen = false := by
  cases ht : compensationTrigger d lossFen with
  | false => rfl
  | true =>
    have hall := (art825_rule_iff d lossFen).1.mp h
    have hc := (art825_rule_iff d lossFen).2.mp ht
    rcases hc.2 with ⟨i, hi, hk, _⟩
    have ha := hall i hi
    simp [ha] at hk

/-- Exact integer-fen boundary, without a minimum
    positive loss threshold beyond one integer fen. -/
theorem loss_boundary
    (d : Disclosure) (lossFen : Int) :
    (lossValid lossFen = true ↔ 0 ≤ lossFen) ∧
    (lossFen ≤ 0 →
      compensationTrigger d lossFen = false) ∧
    (0 < lossFen →
      compensationTrigger d lossFen =
        d.items.any Item.qualifies) := by
  constructor
  · simp [lossValid]
  constructor
  · intro h
    have hn : ¬ 0 < lossFen := by omega
    simp [compensationTrigger, hn]
  · intro h
    simp [compensationTrigger, h]

/-- A negative input is explicitly invalid. The negative
    input branch must not be used as a merits decision. -/
theorem negative_loss_invalid
    (d : Disclosure) (lossFen : Int)
    (h : lossFen < 0) :
    lossValid lossFen = false ∧
    compensationTrigger d lossFen = false := by
  constructor
  · have hn : ¬ 0 ≤ lossFen := by omega
    simp [lossValid, hn]
  · exact (loss_boundary d lossFen).2.1 (by omega)

/-- Representative theorem for Article 826.
    No required procedure, satisfied duty, and breached
    duty are three distinct outcomes. -/
theorem art826_rule_iff (f : Formalities) :
    (documentOutcome f = .notRequired ↔
      f.approvalRequired = false ∧
      f.inspectionRequired = false ∧
      f.otherRequired = false) ∧
    (documentOutcome f = .satisfied ↔
      (f.approvalRequired = true ∨
       f.inspectionRequired = true ∨
       f.otherRequired = true) ∧
      f.allCompleted = true ∧
      f.allSubmitted = true) ∧
    (documentOutcome f = .breach ↔
      (f.approvalRequired = true ∨
       f.inspectionRequired = true ∨
       f.otherRequired = true) ∧
      (f.allCompleted = false ∨
       f.allSubmitted = false)) := by
  cases f with
  | mk a i o c s =>
    cases a <;> cases i <;> cases o <;>
      cases c <;> cases s <;> decide

/-- Cross-article independence.

    Article 826 facts cannot automatically generate or
    extinguish the Article 825 liability trigger.
    Disclosure and loss facts cannot alone determine
    whether the Article 826 duty has been performed.
-/
theorem independent
    (d e : Disclosure) (n m : Int)
    (f g : Formalities) :
    (assess d n f).disclosureAccurate =
      (assess d n g).disclosureAccurate ∧
    (assess d n f).validLoss =
      (assess d n g).validLoss ∧
    (assess d n f).compensationUnder825 =
      (assess d n g).compensationUnder825 ∧
    (assess d n f).documents =
      (assess e m f).documents := by
  exact ⟨rfl, rfl, rfl, rfl⟩

private def cleanItem : Item :=
  ⟨.accurate, false⟩

private def cleanDisclosure : Disclosure :=
  ⟨cleanItem, cleanItem, cleanItem,
   cleanItem, cleanItem, cleanItem, []⟩

private def falseDecl (linked : Bool) : Disclosure :=
  { cleanDisclosure with
    weight := ⟨.falseStatement, linked⟩ }

private def omitDecl
    (status : Status) (linked : Bool) : Disclosure :=
  { cleanDisclosure with
    nature := ⟨status, linked⟩ }

private def crossDecl : Disclosure :=
  { (falseDecl false) with
    consignee := ⟨.accurate, true⟩ }

private def bothDecl : Disclosure :=
  { (falseDecl true) with
    nature := ⟨.omittedImportant, true⟩ }

private def otherDecl : Disclosure :=
  { cleanDisclosure with
    otherNecessary := [⟨.falseStatement, true⟩] }

private def goodDocs : Formalities :=
  ⟨true, false, false, true, true⟩

private def missingDocs : Formalities :=
  ⟨true, false, false, true, false⟩

private def incompleteDocs : Formalities :=
  ⟨true, false, false, false, true⟩

private def noDocs : Formalities :=
  ⟨false, false, false, false, false⟩

/-- Normal case and both causal paths, including
    an open-ended necessary disclosure item. -/
theorem example_positive_paths :
    assess cleanDisclosure 100 goodDocs =
      ⟨true, true, false, .satisfied⟩ ∧
    assess (falseDecl true) 100 goodDocs =
      ⟨false, true, true, .satisfied⟩ ∧
    assess (omitDecl .omittedImportant true) 100 goodDocs =
      ⟨false, true, true, .satisfied⟩ ∧
    assess otherDecl 100 goodDocs =
      ⟨false, true, true, .satisfied⟩ := by
  decide

/-- Single-variable counterexamples and a cross-item
    causal mismatch. A breach is not itself proof
    of causally resulting carrier loss. -/
theorem example_declaration_edges :
    assess (falseDecl false) 100 goodDocs =
      ⟨false, true, false, .satisfied⟩ ∧
    assess (omitDecl .omittedImportant false) 100 goodDocs =
      ⟨false, true, false, .satisfied⟩ ∧
    assess (omitDecl .omittedOther true) 100 goodDocs =
      ⟨false, true, false, .satisfied⟩ ∧
    assess crossDecl 100 goodDocs =
      ⟨false, true, false, .satisfied⟩ ∧
    assess bothDecl 100 goodDocs =
      assess (falseDecl true) 100 goodDocs := by
  decide

/-- The same defect and causation at -1, 0 and +1 fen. -/
theorem example_loss_edges :
    assess (falseDecl true) (-1) goodDocs =
      ⟨false, false, false, .satisfied⟩ ∧
    assess (falseDecl true) 0 goodDocs =
      ⟨false, true, false, .satisfied⟩ ∧
    assess (falseDecl true) 1 goodDocs =
      ⟨false, true, true, .satisfied⟩ := by
  decide

/-- Four cross-article quadrants are reachable.
    Completion without submission and submission without
    completion both fail the Article 826 duty. -/
theorem example_document_edges :
    assess cleanDisclosure 0 goodDocs =
      ⟨true, true, false, .satisfied⟩ ∧
    assess cleanDisclosure 0 missingDocs =
      ⟨true, true, false, .breach⟩ ∧
    assess (falseDecl true) 100 goodDocs =
      ⟨false, true, true, .satisfied⟩ ∧
    assess (falseDecl true) 100 missingDocs =
      ⟨false, true, true, .breach⟩ ∧
    assess (falseDecl true) 100 incompleteDocs =
      ⟨false, true, true, .breach⟩ ∧
    assess (falseDecl true) 100 noDocs =
      ⟨false, true, true, .notRequired⟩ := by
  decide

/-- Approval is not the exclusive trigger.
    Switching off the sole requirement changes breach
    into non-applicability rather than performance. -/
theorem example_requirement_edges :
    documentOutcome
      ⟨false, true, false, false, false⟩ =
        .breach ∧
    documentOutcome
      ⟨false, false, true, true, true⟩ =
        .satisfied ∧
    documentOutcome
      ⟨true, false, false, true, false⟩ =
        .breach ∧
    documentOutcome
      ⟨false, false, false, true, false⟩ =
        .notRequired ∧
    documentOutcome
      ⟨true, true, false, true, false⟩ =
        .breach := by
  decide

end CnLaw.Semantics.FreightDisclosure
