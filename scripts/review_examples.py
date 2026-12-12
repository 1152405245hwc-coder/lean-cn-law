"""Replay screened and cross-source boundaries in existing Lean models."""
import json
from hashlib import sha256
from pathlib import Path

import z3

from national_z3_sweep import scan_class_a_sentence


def minimum(variables, constraint):
    query = z3.Optimize()
    for variable in variables:
        query.add(variable >= 0)
        query.minimize(variable)
    query.add(constraint)
    status = query.check()
    if status != z3.sat:
        reason = query.reason_unknown() if status == z3.unknown else "no witness"
        raise ValueError(f"Cannot replay review example: {reason}")
    return [query.model().eval(x).as_long() for x in variables]


def penalty_boundary(root: Path):
    """First integer fen where the severe maximum reaches the ordinary minimum."""
    path = root / "results/national_300_norms/numeric_penalty_catalog.jsonl"
    rows = [r for r in map(json.loads, path.read_text(encoding="utf-8").splitlines())
            if (r["law_id"], r["article"], r["para"]) == ("cn_03_007", "252", 1)]
    encoded = json.dumps(rows, sort_keys=True, ensure_ascii=False).encode()
    if sha256(encoded).hexdigest() != "000460e34178668364e8358b88e22c0a5a63e960201202b43ce8526729cd4da8":
        raise ValueError("Recheck Company Law Art. 252, including the actors and exceptions")
    [pair], _, _ = scan_class_a_sentence(rows[0]["quote"])
    if pair["mode"] != "severity_prop_vs_fixed":
        raise ValueError("Expected a fixed and a proportional sanction on the same subject")
    upper = pair["prop_hi"]
    fen = z3.Int("unpaid_fen")
    [first] = minimum([fen], upper.numerator * fen >= pair["fix_lo_fen"] * upper.denominator)
    return first


def examples(root: Path):
    first = penalty_boundary(root)
    # Check the law and both implementing sources before using these reviewed translations.
    for name, digest in {
        "labor_contract_law": "cb6a849c083e0464424b755966ed0f9e1d1e2838b7a6a403de567d6987101428",
        "labor_dispatch_interim_rules": "43274183740f705652605473c741b0d3f00d252931e4a5a9461f8052cec6b4ee",
        "labor_dispute_interp2": "4ccd4c85abdb96c41183004340b8fae6e4ccf683e21a5b96d09c7263df6b2540",
    }.items():
        if sha256((root / f"corpus/{name}.md").read_bytes()).hexdigest() != digest:
            raise ValueError(f"Recheck the edition and scope of {name}")

    # Same unit and time. One worker classified as genuine outsourcing vs confirmed dispatch.
    direct, dispatch = z3.Ints("direct dispatch")
    workforce = direct + dispatch
    d, n = minimum([direct, dispatch], z3.And(
        dispatch > 0, 10 * dispatch == workforce, 10 * (dispatch + 1) > workforce + 1))
    # Only completed whole months of negotiated extension; expiry must be established independently.
    months = z3.Int("completed_months")
    [m] = minimum([months], z3.And(months < 12, months + 1 >= 12))

    return f"""
open CnLaw.Semantics.NationalZ3Discoveries

/-- Company Law Art. 252 (effective 2024-07-01). Compare ranges if both tiers are
considered separately. The amount alone does not establish an aggravated case. -/
theorem review_company_boundary :
    (companyArt252SevereRange100 {first-1}).2 < companyArt252GeneralRange100.1 ∧
    companyArt252GeneralRange100.1 ≤ (companyArt252SevereRange100 {first}).2 := by decide

theorem review_company_boundary_iff (fen : Nat) :
    (companyArt252SevereRange100 fen).2 < companyArt252GeneralRange100.1 ↔ fen < {first} := by
  unfold companyArt252SevereRange100 companyArt252GeneralRange100
  omega

open CnLaw.Semantics.LaborDispatchRatio

/-- Labor Contract Law Art. 66(3), Interim Provisions on Labor Dispatch Arts. 4, 25, 27.
Ordinary post-transition scope. The classification is supplied, not inferred from the ratio. -/
theorem review_dispatch_classification :
    assess .ordinary (some ⟨{d}, {n}, 0, 1⟩) = .withinCap ⟨{n}, {d+n}, by decide⟩ ∧
    assess .ordinary (some ⟨{d}, {n}, 1, 0⟩) = .aboveCap ⟨{n+1}, {d+n+1}, by decide⟩ ∧
    assess .requiresReview (some ⟨{d}, {n}, 1, 0⟩) = .requiresReview ∧
    assess (.exempt .foreignEnterpriseResidentRepresentativeOffice) (some ⟨{d}, {n}, 1, 0⟩) =
      .exempt .foreignEnterpriseResidentRepresentativeOffice := by decide

open CnLaw.Semantics.LaborContract

/-- Art. 14(2)(3) and Art. 10(1) of the 2025 second labour dispute interpretation.
One counted contract, one negotiated extension. This tests the count condition only. -/
theorem review_extension_count :
    twoFixedTermsEstablished 1 true [⟨.negotiatedExtension {m}, true⟩] = false ∧
    twoFixedTermsEstablished 1 true [⟨.negotiatedExtension {m+1}, true⟩] = true ∧
    twoFixedTermsEstablished 1 true [⟨.negotiatedExtension {m+1}, false⟩] = false ∧
    twoFixedTermsEstablished 1 false [⟨.negotiatedExtension {m+1}, true⟩] = false := by decide

theorem review_extension_count_iff (count months : Nat) (applies expired : Bool) :
    twoFixedTermsEstablished count applies [⟨.negotiatedExtension months, expired⟩] = true ↔
      2 ≤ count ∨ (applies = true ∧ expired = true ∧ 12 ≤ months) := by
  simp [twoFixedTermsEstablished, Art10Event.qualifies]
"""
