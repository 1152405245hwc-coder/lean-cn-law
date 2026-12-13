import Std

/-!
《中华人民共和国民法典》第724、731条。
2020-05-28通过，2021-01-01施行。

第724条：三项法定事由、无法使用、非因承租人原因及因果关系。
第731条：安全或健康危险产生独立解除权，订约时知情不阻却。

本模块仅判断两条规定下的实体解除权，
不判断合同效力、解除通知效力、赔偿及租金结算。
-/

namespace CnLaw.Semantics.LeaseHazard

/-- Each Boolean represents an established factual or legal finding.
    Unknown findings require external review. -/
structure Facts where
  unusable : Bool
  nonTenantCause : Bool
  sealed : Bool
  detained : Bool
  judicialOrAdministrative : Bool
  lawfulMeasure : Bool
  measureCausesUnusable : Bool
  titleDisputed : Bool
  titleCausesUnusable : Bool
  mandatoryUseViolation : Bool
  lawOrAdministrativeRegulation : Bool
  violationCausesUnusable : Bool
  safetyRisk : Bool
  healthRisk : Bool
  qualityNonconforming : Bool
  knewQualityAtFormation : Bool
  deriving DecidableEq, Repr

/-- Article 724(1): lawful sealing or detention by the relevant
    public authority, causally preventing use. -/
def measureGround (f : Facts) : Bool :=
  ((f.sealed || f.detained) &&
    f.judicialOrAdministrative) &&
    (f.lawfulMeasure && f.measureCausesUnusable)

/-- Article 724(2): a title dispute causally preventing use. -/
def titleGround (f : Facts) : Bool :=
  f.titleDisputed && f.titleCausesUnusable

/-- Article 724(3): violation of mandatory use conditions
    prescribed by law or administrative regulation. -/
def violationGround (f : Facts) : Bool :=
  f.mandatoryUseViolation &&
    (f.lawOrAdministrativeRegulation &&
      f.violationCausesUnusable)

/-- Entitlement under Article 724, not automatic termination. -/
def art724 (f : Facts) : Bool :=
  (f.unusable && f.nonTenantCause) &&
    (measureGround f ||
      (titleGround f || violationGround f))

/-- Independent entitlement under Article 731.
    Knowledge and ordinary quality defects are not gates. -/
def art731 (f : Facts) : Bool :=
  f.safetyRisk || f.healthRisk

/-- Entitlement under at least one of the two articles. -/
def canTerminate (f : Facts) : Bool :=
  art724 f || art731 f

/-- Complete characterization of Article 724. -/
theorem art724_iff (f : Facts) :
    art724 f = true ↔
      (f.unusable = true ∧ f.nonTenantCause = true) ∧
        ((((f.sealed = true ∨ f.detained = true) ∧
            f.judicialOrAdministrative = true) ∧
            (f.lawfulMeasure = true ∧
              f.measureCausesUnusable = true)) ∨
          ((f.titleDisputed = true ∧
              f.titleCausesUnusable = true) ∨
            (f.mandatoryUseViolation = true ∧
              (f.lawOrAdministrativeRegulation = true ∧
                f.violationCausesUnusable = true)))) := by
  simp only [art724, measureGround, titleGround,
    violationGround, Bool.and_eq_true, Bool.or_eq_true]

/-- Complete characterization of Article 731. -/
theorem art731_iff (f : Facts) :
    art731 f = true ↔
      f.safetyRisk = true ∨ f.healthRisk = true := by
  simp only [art731, Bool.or_eq_true]

theorem either_article_iff (f : Facts) :
    canTerminate f = true ↔
      art724 f = true ∨ art731 f = true := by
  simp only [canTerminate, Bool.or_eq_true]

/-- Article 724 does not apply when use remains possible. -/
theorem art724_usable_excluded (f : Facts) :
    art724 { f with unusable := false } = false := by
  simp [art724]

/-- Article 724 requires the non-tenant-cause finding. -/
theorem art724_tenant_cause_excluded (f : Facts) :
    art724 { f with nonTenantCause := false } = false := by
  simp [art724]

/-- Mere coexistence of a statutory circumstance and inability
    to use does not establish the necessary causal relation. -/
theorem art724_no_causal_ground (f : Facts) :
    art724 {
      f with
      measureCausesUnusable := false
      titleCausesUnusable := false
      violationCausesUnusable := false
    } = false := by
  simp [art724, measureGround, titleGround, violationGround]

/-- Either safety or health danger suffices independently. -/
theorem art731_each_risk_sufficient (f : Facts) :
    art731 { f with safetyRisk := true } = true ∧
    art731 { f with healthRisk := true } = true := by
  simp [art731]

/-- Knowledge of the quality defect at contract formation
    cannot defeat Article 731. -/
theorem art731_knowledge_irrelevant (f : Facts) :
    art731 { f with knewQualityAtFormation := true } =
    art731 { f with knewQualityAtFormation := false } :=
  rfl

/-- A separate formal quality-defect finding is neither
    necessary nor sufficient for Article 731. -/
theorem art731_quality_irrelevant (f : Facts) :
    art731 { f with qualityNonconforming := true } =
    art731 { f with qualityNonconforming := false } :=
  rfl

theorem art731_no_risk (f : Facts) :
    art731 {
      f with safetyRisk := false, healthRisk := false
    } = false :=
  rfl

/-- The non-tenant-cause and inability-to-use gates of Article
    724 are not imported into Article 731. -/
theorem art731_independent_gates (f : Facts) :
    art731 {
      f with unusable := false, nonTenantCause := false
    } = art731 f :=
  rfl

/-- Minimal negative fixture. -/
def emptyFacts : Facts where
  unusable := false
  nonTenantCause := false
  sealed := false
  detained := false
  judicialOrAdministrative := false
  lawfulMeasure := false
  measureCausesUnusable := false
  titleDisputed := false
  titleCausesUnusable := false
  mandatoryUseViolation := false
  lawOrAdministrativeRegulation := false
  violationCausesUnusable := false
  safetyRisk := false
  healthRisk := false
  qualityNonconforming := false
  knewQualityAtFormation := false

def sealCase : Facts :=
  { emptyFacts with
    unusable := true
    nonTenantCause := true
    sealed := true
    judicialOrAdministrative := true
    lawfulMeasure := true
    measureCausesUnusable := true }

def detentionCase : Facts :=
  { sealCase with sealed := false, detained := true }

def titleCase : Facts :=
  { emptyFacts with
    unusable := true
    nonTenantCause := true
    titleDisputed := true
    titleCausesUnusable := true }

def violationCase : Facts :=
  { emptyFacts with
    unusable := true
    nonTenantCause := true
    mandatoryUseViolation := true
    lawOrAdministrativeRegulation := true
    violationCausesUnusable := true }

def knownDefectCase : Facts :=
  { emptyFacts with
    qualityNonconforming := true
    knewQualityAtFormation := true }

/-- Positive witnesses for all three statutory grounds,
    including both forms of the first ground. -/
theorem art724_positive_witnesses :
    art724 sealCase = true ∧
    art724 detentionCase = true ∧
    art724 titleCase = true ∧
    art724 violationCase = true := by
  decide

/-- Single-variable counterexamples for sealing. -/
theorem art724_seal_boundaries :
    art724 { sealCase with sealed := false } = false ∧
    art724 {
      sealCase with judicialOrAdministrative := false
    } = false ∧
    art724 { sealCase with lawfulMeasure := false } = false ∧
    art724 {
      sealCase with measureCausesUnusable := false
    } = false ∧
    art724 { sealCase with unusable := false } = false ∧
    art724 { sealCase with nonTenantCause := false } = false := by
  decide

theorem art724_detention_boundary :
    art724 { detentionCase with detained := false } = false ∧
    art724 {
      detentionCase with measureCausesUnusable := false
    } = false := by
  decide

/-- A title dispute without causation does not suffice. -/
theorem art724_title_boundaries :
    art724 { titleCase with titleDisputed := false } = false ∧
    art724 {
      titleCase with titleCausesUnusable := false
    } = false ∧
    art724 { titleCase with unusable := false } = false ∧
    art724 { titleCase with nonTenantCause := false } = false := by
  decide

/-- A wrong source level, absent mandatory violation or absent
    causation defeats the isolated third ground. -/
theorem art724_violation_boundaries :
    art724 {
      violationCase with mandatoryUseViolation := false
    } = false ∧
    art724 {
      violationCase with lawOrAdministrativeRegulation := false
    } = false ∧
    art724 {
      violationCase with violationCausesUnusable := false
    } = false ∧
    art724 { violationCase with unusable := false } = false ∧
    art724 { violationCase with nonTenantCause := false } = false := by
  decide

/-- Known nonconformity alone is insufficient; introducing
    either statutory danger changes the result. -/
theorem art731_known_defect_boundary :
    art731 knownDefectCase = false ∧
    art731 { knownDefectCase with safetyRisk := true } = true ∧
    art731 { knownDefectCase with healthRisk := true } = true := by
  decide

/-- Neither article entails the other; both can coexist. -/
theorem articles_independent_witnesses :
    (art724 sealCase = true ∧ art731 sealCase = false) ∧
    (art724 { emptyFacts with safetyRisk := true } = false ∧
      art731 { emptyFacts with safetyRisk := true } = true) ∧
    (art724 { titleCase with healthRisk := true } = true ∧
      art731 { titleCase with healthRisk := true } = true) := by
  decide

/-- Failure to establish Article 724 does not extinguish
    independently established Article 731 entitlement. -/
theorem art731_survives_art724_failure :
    art724 {
      titleCase with nonTenantCause := false, safetyRisk := true
    } = false ∧
    art731 {
      titleCase with nonTenantCause := false, safetyRisk := true
    } = true ∧
    canTerminate {
      titleCase with nonTenantCause := false, safetyRisk := true
    } = true := by
  decide

theorem empty_facts_no_ground :
    art724 emptyFacts = false ∧
    art731 emptyFacts = false ∧
    canTerminate emptyFacts = false := by
  decide

end CnLaw.Semantics.LeaseHazard
