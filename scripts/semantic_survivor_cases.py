"""Fixed Lean observations for the eight-department mutation benchmark.

These are model regression contracts. Never take Lean code or expected values
from a mutant's diagnostics. All inputs are synthetic, including invalid ones.
"""
from dataclasses import dataclass


@dataclass(frozen=True)
class Probe:
    expression: str
    expected: str
    alternative: str
    scope: str = "model"
    control: str = ""
    unfold: str = ""  # Prop-valued definitions need unfolding before decide.


NAMESPACES = {
    "constitutional": "CnLaw.Semantics.Legislation.RecordReview",
    "economic": "CnLaw.Semantics.IncomeTax",
    "social": "CnLaw.Semantics.LaborContract",
    "ecology": "CnLaw.Findings.NationalAudit.Ecological",
    "property": "CnLaw.Semantics.CoOwnerTerminatePropertyMgmt",
}

# Two independent normal forms. Both the original and the mutant must prove
# the same statement for *every* input in the stated domain.
WAGE = """example (n : Nat) : doubleWagePenaltyMonths n = min (n - 1) 11 := by
  unfold doubleWagePenaltyMonths
  split <;> omega"""

DEGREE = """example (d : SpecialAdditionalDeductions) (h : d.valid = true) :
    specialAdditionalTotalFen d =
      (d.infantCare.map ChildDeduction.annualFen).sum +
      (d.childEdu.map ChildDeduction.annualFen).sum + d.degreeEduMonths * 40000 +
      (if d.hasVocationalCert then 360000 else 0) + min d.majorMedicalExcessFen 8000000 +
      min d.housingLoanMonths 12 * 100000 + min d.rentMonths 12 * rentDeductionMonthlyFen d.rentTier +
      min d.elderlyMonths 12 * min d.elderlyMonthlyFen (elderlyMonthlyCapFen d.elderlyOnlyChild) := by
  simp only [SpecialAdditionalDeductions.valid, Bool.and_eq_true, decide_eq_true_eq] at h
  have h12 : d.degreeEduMonths ≤ 12 := by omega
  have h13 : d.degreeEduMonths ≤ 13 := by omega
  unfold specialAdditionalTotalFen
  first | rw [Nat.min_eq_left h12] | rw [Nat.min_eq_left h13]"""


def deductions(infant="[]", child="[]", degree=0):
    return f"⟨{infant}, {child}, {degree}, false, 0, 0, .none, 0, false, 0, 0⟩"


def property_case(day):
    return f"⟨true, some 100, {day}, none, false, none, false, none, some 1⟩"


# Keyed by the engine's edit fingerprint, not a row number or a line alone.
# Control statements keep nearby, unaffected behavior under test as well.
PROBES = {
    "2c72b74f04d3": Probe("ordinaryReviewTarget .admin", "true", "false"),
    "84b4eca5194e": Probe("requestBody .stateCouncil", "true", "false",
                          control="example : requestBody .otherStateOrgan = false := by decide"),
    "9f2a4df1ba2e": Probe("intake .stateCouncil .admin false true false false",
                          ".outsideArt110", ".requestJointReview",
                          control="example : intake .stateCouncil .admin true true false false = "
                                  ".requestJointReview := by decide"),
    "9abb0f4cb7f2": Probe("proactive .councilFilingOffice .localRegulation true false", "true", "false"),
    "5e77d2783380": Probe("writtenOpinion .admin false .directWritten false false true", "false", "true"),
    "8ef8f9aaa6c6": Probe("coordinationComplete .request true true false", "false", "true"),
    "7fdef4cdaead": Probe("otherRecipientSetsProcedure .localRegulation true true true", "true", "false"),

    "6fa2e7f17ec2": Probe("comprehensiveIncomeAmountFen ⟨0, 100, 0, 0⟩", "80", "85"),
    "d13676daaef3": Probe("rentDeductionMonthlyFen .tier1500", "150000", "150001"),
    "e521df1f070e": Probe("rentDeductionMonthlyFen .tier1500", "150000", "0"),
    "3bac5cb4cdab": Probe("rentDeductionMonthlyFen .tier1100", "110000", "0"),
    "741aadf6efa3": Probe("rentDeductionMonthlyFen .tier800", "80000", "0"),
    "d99af32e550a": Probe("elderlyMonthlyCapFen true", "300000", "300001"),
    "c028d5f4561d": Probe("SpecialAdditionalDeductions.valid " + deductions(infant="[⟨12, false⟩]"),
                          "true", "false", "validator"),
    "4294e0df7a49": Probe("SpecialAdditionalDeductions.valid " + deductions(infant="[⟨13, false⟩]"),
                          "false", "true", "validator"),
    "c1d846ac82ae": Probe("SpecialAdditionalDeductions.valid " + deductions(child="[⟨12, false⟩]"),
                          "true", "false", "validator"),
    # The caller must check valid. Separate a change to a defensive cap from
    # a change to the validator itself (e.g. admitting a thirteenth month).
    "4808e0282d0e": Probe("specialAdditionalTotalFen " + deductions(degree=13),
                          "480000", "520000", "outside_valid",
                          DEGREE + "\nexample : SpecialAdditionalDeductions.valid " +
                          deductions(degree=13) + " = false := by decide"),
    "13aa1bec9ca2": Probe("comprehensiveTaxableIncomeFen ⟨6000001, 0, 0, 0⟩ 0 " +
                          deductions() + " 0", "1", "0"),

    "834ab1ea6451": Probe("maxProbationMonths (.fixedTerm 3)", "1", "0",
                          control="example : maxProbationMonths (.fixedTerm 2) = 0 := by decide"),
    "e4828434cd6e": Probe("maxProbationMonths (.fixedTerm 3)", "1", "0"),
    "a9644f273281": Probe("maxProbationMonths .openEnded", "6", "0"),
    "e85d6cb450af": Probe("countedHalfMonths ⟨0, 6⟩", "2", "1",
                          control="example : countedHalfMonths ⟨0, 5⟩ = 1 := by decide"),
    "31376abb0c79": Probe("doubleWagePenaltyMonths 1", "0", "0", "all_nat", WAGE),

    "33cfacc6a450": Probe("grasslandArt69PatchedMaxFineFen 1 0", "12", "13", "proposal"),
    "f98a48f92881": Probe("qinghaiTibetArt56PatchedMinFineFen 1", "10000000", "10000001", "proposal"),
    "7d55e00ec242": Probe("energyArt71FineValid 1 2", "True", "False", unfold="energyArt71FineValid"),
    "dd93ca1c5b7b": Probe("energyArt71FineValid 1 3", "False", "True", unfold="energyArt71FineValid"),
    "41dae86f5003": Probe("wildlifeArt52Para3FineValid 1 1", "True", "False",
                          unfold="wildlifeArt52Para3FineValid"),
    "261f5b1199e5": Probe("wildlifeArt52Para3PatchedValid 10 100 1 1", "False", "True",
                          "proposal", unfold="wildlifeArt52Para3PatchedValid"),
    "04f300315b39": Probe("renewableArt30FineValid 1 1", "True", "False", unfold="renewableArt30FineValid"),
    "63b5518bc15a": Probe("circularArt54OverdueRevocation .produce", "true", "false"),
    "adf6cc265024": Probe("biosecurityArt61Para3AssistBanned .acquire", "true", "false"),
}

# A separate control, never counted as a historical benchmark survivor.
PROPERTY = Probe("providerBreachDamagesFen " + property_case(159), "none", "some 0", "synthetic",
                 "example : providerBreachDamagesFen " + property_case(160) + " = some 1 := by decide")
