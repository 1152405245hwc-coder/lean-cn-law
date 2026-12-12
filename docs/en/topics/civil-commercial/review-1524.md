### Article 17 of the SPC Security System Interpretation: liability caps for invalid security (positive verification, not listed as a defect)

This topic positively verifies the five legally determined branches of Article 17 of the *SPC Security System Interpretation* and adds no `SEMANTIC_FAULTS`. In exact integer fen, the cap on the unsatisfied portion is one half where the main contract is valid, the security contract is invalid and both parties are at fault; the full amount where only the guarantor is at fault; zero where only the creditor is at fault; zero where an invalid main contract causes the security contract to be invalid and the guarantor is not at fault; and one third where the guarantor is at fault.

Examples: with an unsatisfied portion of 10,000 fen, the cap is 5,000 fen where both parties are at fault and 3,333 fen where the main contract is invalid and the guarantor is at fault (one third rounded down). The model and its 14 public theorems are in [`InvalidSecurityLiability.lean`](../../../../CnLaw/Semantics/CivilCommercial/Property/InvalidSecurityLiability.lean), all registered in `CnLaw/AxiomAudit.lean`.

This topic does not determine fault, causation, partial inability to satisfy, counter-security or recourse. Where the debtor's contracting act constitutes a crime, Articles 21 and 24 of Fa Shi [2026] No. 19 must first determine validity, fault and the scope of liability before this model applies.

Rounding down gives the largest allowed amount in whole fen.
