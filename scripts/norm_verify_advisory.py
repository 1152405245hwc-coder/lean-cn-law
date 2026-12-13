"""Non-blocking diagnostic pilot: Python proposes spans; Lean checks witnesses."""

import argparse
import json
import subprocess

# Preserve the original parser-helper import surface.
from norm_verify_cases import (
    DEFAULT_CASES, RESIDUAL, anchor, check_generated_registry, list_cases,
    parse_diagnostic_span, run_cases, typed,
)


def main(argv: list[str] | None = None) -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    select = parser.add_mutually_exclusive_group()
    select.add_argument("--list", "--list-cases", action="store_true", help="list case IDs without Lean")
    select.add_argument("--case", action="append", metavar="ID", help="run a case (repeatable)")
    select.add_argument("--all", action="store_true", help="run all registered cases")
    args = parser.parse_args(argv)
    if args.list:
        print("\n".join(list_cases()))
        return
    explicit = args.all or args.case is not None
    ids = list_cases() if args.all else args.case if explicit else list(DEFAULT_CASES)
    try:
        if not explicit:
            check_generated_registry()
        rows = run_cases(ids)
    except ValueError as exc:
        parser.error(str(exc))
    except subprocess.CalledProcessError as exc:
        parser.exit(1, f"Norm verification failed: {exc}\n{exc.output or ''}\n")
    if explicit:
        print(json.dumps(rows, ensure_ascii=False, indent=2))
        return
    print("WARNING [synthetic, Lean witness] <10 calendar days vs ≤10: day 10.")
    print("WARNING [Civil Code 194(2), legacy 180-day model] 6 calendar months vs 180 days: units differ; no automatic conversion.")
    print("ALIGNED [Civil Code 194(2), StatutoryTimePeriodBridge] exact 6 calendar months (181–184 days, e.g. 2024-03-11 → 2024-09-11 = 184 days) + Art. 194(1)(5) residual preserved.")
    print(f"REVIEW [Civil Code 194(1), item 5] explicit residual, not automatically adjudicated: {RESIDUAL}")
    print("All checks are informational; no PR/CI gate was changed.")


if __name__ == "__main__":
    main()
