"""Required incremental architecture check; semantic agreement is a separate advisory."""
import argparse
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def changed_modules(base):
    output = subprocess.check_output(
        ["git", "diff", "--name-only", "-z", "--diff-filter=ACMR", base, "HEAD", "--", "CnLaw/Semantics"],
        cwd=ROOT,
    )
    return sorted({p[:-5].replace("/", ".") for p in output.decode().split("\0") if p.endswith(".lean")})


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
        modules = changed_modules(args.base)
    if not modules:
        print("No added or modified Semantics modules.")
        return
    if any(not all(part.isidentifier() for part in m.split(".")) for m in modules):
        raise ValueError("Unsupported module name in Semantics change")
    subprocess.run(["lake", "build", *modules], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory() as tmp:
        driver = Path(tmp) / "Audit.lean"
        driver.write_text("".join(f"import {m}\n" for m in modules)
                          + (ROOT / "scripts/check_semantics_conformance.lean").read_text()
                          + "\n#eval auditSemantics [" + ", ".join(f'"{m}"' for m in modules) + "]"
                          + (' "." true' if args.inventory else "") + "\n")
        subprocess.run(["lake", "env", "lean", str(driver)], cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
