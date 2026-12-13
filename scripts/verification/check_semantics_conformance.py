"""Required incremental architecture check; semantic agreement is a separate advisory."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))


def changed_modules(base):
    output = subprocess.check_output(
        ["git", "diff", "--name-only", "-z", "--diff-filter=ACMR", base, "HEAD", "--", "CnLaw/Semantics"],
        cwd=ROOT,
    )
    return sorted({p[:-5].replace("/", ".") for p in output.decode().split("\0") if p.endswith(".lean")})


def scripts_lean_violations(base, root=ROOT, head="HEAD"):
    """Legacy Lean scripts can shrink; new Lean belongs to a library or test target."""
    changes = subprocess.check_output(
        ["git", "diff", "--no-renames", "--name-only", "-z", "--diff-filter=AMT",
         base, head, "--", ":(icase,glob)scripts/**/*.lean"], cwd=root,
    )
    violations = []
    for path in filter(None, changes.decode().split("\0")):
        before = subprocess.run(["git", "show", f"{base}:{path}"], cwd=root,
                                capture_output=True, check=False)
        after = subprocess.check_output(["git", "show", f"{head}:{path}"], cwd=root)
        # Require an ordered byte-line subsequence, so migrations can remove
        # legacy material but cannot add or rewrite Lean inside scripts.
        old_lines = iter(before.stdout.splitlines(keepends=True))
        if before.returncode or not all(
            any(new == old for old in old_lines) for new in after.splitlines(keepends=True)
        ):
            violations.append(path)
    return violations


def main():
    parser = argparse.ArgumentParser(__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--base")
    mode.add_argument("--inventory", action="store_true", help="report all existing Semantics files; advisory")
    args = parser.parse_args()
    if args.inventory:
        modules = sorted(".".join(p.relative_to(ROOT).with_suffix("").parts)
                         for p in (ROOT / "CnLaw/Semantics").rglob("*.lean"))
    else:
        violations = scripts_lean_violations(args.base)
        if violations:
            raise SystemExit(
                "New or rewritten Lean is not allowed in scripts; move it to its owning "
                "Lean library or reviewed test module:\n" + "\n".join(violations)
            )
        modules = changed_modules(args.base)
    if not modules:
        print("No added or modified Semantics modules.")
        return
    if any(not all(part.isidentifier() for part in m.split(".")) for m in modules):
        raise ValueError("Unsupported module name in Semantics change")
    subprocess.run(["lake", "build", "CnLawNormVerify.Conformance", *modules], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory() as tmp:
        driver = Path(tmp) / "Audit.lean"
        driver.write_text("".join(f"import {m}\n" for m in modules)
                          + "import CnLawNormVerify.Conformance\n"
                          + "\n#eval auditSemantics [" + ", ".join(f'"{m}"' for m in modules) + "]"
                          + (' "." true' if args.inventory else "") + "\n")
        subprocess.run(["lake", "env", "lean", str(driver)], cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
