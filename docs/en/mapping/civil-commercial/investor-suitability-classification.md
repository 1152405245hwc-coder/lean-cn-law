## Investor suitability: numeric thresholds for professional investors and conditions for applying to convert (`CnLaw/Semantics/CivilCommercial/InvestorSuitability/Classification.lean`)

Source: `corpus/investor_suitability_measures.md` (Measures for the Suitability Management of Securities and Futures Investors, 2022 amendment; corpus in #2165, track proposal in #2163), Article 8(4)–(5), Article 10, paragraph 1, and Article 11, paragraph 3. Amounts are in units of CNY 10,000 and experience in whole years. "Not less than" is read as inclusive. Institutional, product and fund professional investors (Article 8(1)–(3)), alternative forms of experience, and whether the institution approves conversion are inputs and are not decided by the model.

| Provision and boundary | Executable definitions | Universal theorems |
|---|---|---|
| Articles 8 and 10, paragraph 1. Professional and ordinary investors are mutually exclusive and exhaustive | `Profile`, `professional`, `ordinary` | `classification_exclusive_exhaustive` |
| Article 8(4) and Article 11, paragraph 3(1). An entity meeting the professional-investor conditions necessarily meets the conditions for applying to convert | `entityProfessional`, `entityMayApply` | `entityProfessional_mayApply` |
| Article 8(5) and Article 11, paragraph 3(2). A natural person meeting the professional-investor conditions necessarily meets the conditions for applying to convert | `naturalProfessional`, `naturalMayApply` | `naturalProfessional_mayApply` |
| Unified statement for non-institutional professional investors | `mayApply` | `professional_mayApply` |
| The converse fails: one example for each subject type meets the application conditions but is not a professional investor | `naturalApplicantOnly`, `entityApplicantOnly` | `converse_fails_natural`, `converse_fails_entity` |
| Inclusive "not less than" in Article 8: a natural person with financial assets of exactly 5 million and 2 years of experience, and an entity with net assets of exactly 20 million, are professional investors; 10,000 less is not | `naturalAtBoundary`, `entityAtBoundary` | `natural_boundary_inclusive`, `natural_boundary_below`, `entity_boundary_inclusive`, `entity_boundary_below` |
