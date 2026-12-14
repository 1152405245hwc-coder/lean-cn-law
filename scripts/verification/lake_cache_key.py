#!/usr/bin/env python3
"""Stable Lake cache input fingerprint from committed Lean source trees.

Cache hits are only an optimization; Lake still validates every build target.
"""
from pathlib import Path
import hashlib
import subprocess

ROOT = Path(__file__).resolve().parents[2]
INPUTS = (
    "lean-toolchain", "lakefile.toml", "lake-manifest.json",
    "CnLaw", "CnLaw.lean", "Main.lean",
    "CnLawNormVerify", "CnLawNormVerify.lean",
    "CnLawNational", "CnLawNational.lean",
)


def fingerprint(root=ROOT, revision="HEAD"):
    # Git's tree IDs recursively commit to file names, modes and bytes.
    # Sorting explicit entries avoids glob traversal order / ignored files.
    entries = subprocess.check_output(
        ["git", "ls-tree", "-z", revision, "--", *INPUTS], cwd=root
    ).split(b"\0")
    rows = {}
    for entry in filter(None, entries):
        metadata, name = entry.split(b"\t", 1)
        rows[name.decode("utf-8")] = metadata
    if set(rows) != set(INPUTS):
        raise ValueError("missing committed Lake cache input(s): " +
                         ", ".join(sorted(set(INPUTS) - set(rows))))
    return hashlib.sha256(b"\0".join(
        name.encode("utf-8") + b"\t" + rows[name] for name in sorted(rows)
    )).hexdigest()


if __name__ == "__main__":
    print(fingerprint())
