"""Independent, revision-bound approval of a model's NormVerify deferral.

A declaration is a request, not an exemption. CI reads approvals from the
trusted comparison base, never from the proposed change. Maintainers merge an
approval separately; the public review reference records the decision.
"""
from datetime import date, datetime, timezone
import hashlib
import json
import re
import subprocess

APPROVAL_FILE = "scripts/verification/normverify_deferrals.json"
_FIELDS = {"declaration", "reason", "moduleSha256", "sourceSha256", "expires", "review"}


def read_approvals(root, base):
    result = subprocess.run(["git", "show", f"{base}:{APPROVAL_FILE}"], cwd=root,
                            text=True, capture_output=True, check=False)
    if result.returncode:
        return []  # no trusted approval registry on this base
    rows = json.loads(result.stdout)
    if not isinstance(rows, list):
        raise ValueError("NormVerify approvals must be a list")
    return rows


def resolve_approvals(bindings, sources, approvals, module_digest, today=None):
    """Return exact approved bindings and unapproved requests; no wildcard."""
    today = today or datetime.now(timezone.utc).date()
    entries = {}
    for row in approvals:
        if not isinstance(row, dict) or set(row) != _FIELDS or any(
                not isinstance(v, str) or not v.strip() for v in row.values()):
            raise ValueError("Invalid NormVerify deferral approval")
        if row["declaration"] in entries:
            raise ValueError("Duplicate NormVerify deferral approval")
        if any(not re.fullmatch("[0-9a-f]{64}", row[k]) for k in ("moduleSha256", "sourceSha256")):
            raise ValueError("NormVerify deferral requires exact SHA-256 values")
        if not row["review"].startswith("https://github.com/"):
            raise ValueError("NormVerify deferral requires a public review reference")
        date.fromisoformat(row["expires"])
        entries[row["declaration"]] = row
    approved, requests = {}, {}
    for binding in bindings:
        reason = binding.get("normDeferralRequest")
        if reason is None:
            continue
        name = binding["declaration"]
        row = entries.get(name)
        matches = [s for s in sources.values()
                   if (s["law"], s["edition"]) == (binding["law"], binding["edition"])]
        if (row and binding.get("directModel") and binding.get("registration") == "registered"
                and len(matches) == 1 and row["sourceSha256"] == matches[0]["sha256"]
                and row["reason"] == reason and date.fromisoformat(row["expires"]) >= today
                and row["moduleSha256"] == module_digest(binding["module"])):
            approved[name] = (binding, row)
        else:
            requests[name] = binding
    return approved, requests


def approved_deferrals(bindings, sources, root, base, affected=None):
    def module_digest(module):
        path = root.joinpath(*module.split(".")).with_suffix(".lean")
        return hashlib.sha256(path.read_bytes()).hexdigest() if path.is_file() else None
    approved, requested = resolve_approvals(bindings, sources, read_approvals(root, base), module_digest)
    for name, (binding, row) in approved.items():
        print("REVIEW [approved NormVerify deferral] " + json.dumps(
            {"declaration": name, "source": binding["quotation"], **row}, ensure_ascii=False))
    for name, binding in requested.items():
        print("REVIEW [unapproved NormVerify deferral request] " + json.dumps(
            {"declaration": name, "reason": binding["normDeferralRequest"]}, ensure_ascii=False))
    if affected is not None and any(b["module"] in affected for b in requested.values()):
        raise SystemExit("NormVerify deferral requires independent, current base approval")
    return approved


def select_non_deferred(checks, approved):
    """Do not suppress other projections in the same article or module."""
    return [c for c in checks if c["arguments"][0]["declaration"] not in approved]


def scoped_deferral_verdict(verdict, units, deferrals):
    """Conserve actual diagnostics and allow only the exact pinned source spans.

    A deferral never turns into confirmed coverage. Missing sources and any
    other previously confirmed spans still require the original gate.
    """
    if not deferrals:
        return verdict
    whole = units.get("0", "")
    def locate(path, quote):
        unit = units.get(path, "")
        if (not unit or not quote or whole.count(unit) != 1 or unit.count(quote) != 1):
            return set()
        start = whole.index(unit) + unit.index(quote)
        return {i for i in range(start, start + len(quote))
                if not whole[i].isspace() and whole[i] not in "，。；：、！？（）,.!?;:"}
    ranges = set()
    for binding, _ in deferrals:
        primary = binding["quotation"]
        unit = units.get(binding["paragraph"], "")
        if not primary or unit.count(primary) != 1 or whole.count(unit) != 1:
            continue
        offset = whole.index(unit) + unit.index(primary)
        primary_positions = locate(binding["paragraph"], primary)
        # Only this model's explicit, uniquely located legal mappings; its
        # supporting quotation or an unrelated rule in the same paragraph
        # cannot enlarge the approved comparison scope.
        for mapping in binding.get("mappedText", []):
            for term in mapping["terms"]:
                if term and primary.count(term) == 1:
                    start = offset + primary.index(term)
                    ranges |= {i for i in range(start, start + len(term))
                               if i in primary_positions}
    actual_status = verdict["status"]
    gaps = {i for span in verdict.get("unverifiedSourceSpans", [])
            for i in range(span["start"], span["end"])}
    # Never permit a missing/ambiguous source or unread record to be waived.
    scoped = bool(ranges and verdict.get("readableRecords") and actual_status in ("complete", "partial"))
    waived = [o for o in verdict.get("definiteOmissions", [])
              if scoped and (positions := locate(o["path"], o["quote"])) and positions <= ranges]
    return {**verdict, "status": "partial" if actual_status == "complete" else actual_status,
            "preDeferralStatus": actual_status,
            "approvedDeferrals": [row for _, row in deferrals],
            "deferredOmissions": waived,
            "deferralCoversRegression": scoped and (actual_status == "complete" or bool(gaps and gaps <= ranges))}
