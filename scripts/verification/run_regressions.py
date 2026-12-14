#!/usr/bin/env python3
"""Run an exhaustive deterministic shard of the scripts/tests unittest suite."""
from __future__ import annotations

import argparse
import sys
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parents[2]


def cases(suite):
    for test in suite:
        if isinstance(test, unittest.TestSuite):
            yield from cases(test)
        else:
            yield test


def partition(tests, index: int, count: int):
    """Preserve discovery order; interleave sorted IDs for class-level balance."""
    if not 0 <= index < count:
        raise ValueError("shard index must be in [0, count)")
    ids = [test.id() for test in tests]
    if len(ids) != len(set(ids)):
        raise ValueError("duplicate test IDs in unittest discovery")
    selected = set(sorted(ids)[index::count])
    if not selected:
        raise ValueError("empty regression shard")
    return [test for test in tests if test.id() in selected]


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--index", required=True, type=int)
    parser.add_argument("--count", required=True, type=int)
    parser.add_argument("--list", action="store_true", help="list selected test IDs without running")
    args = parser.parse_args(argv)
    # Match python -m unittest discovery, which also exposes the repository
    # root for tests importing scripts as a package.
    sys.path.insert(0, str(ROOT))
    loader = unittest.TestLoader()
    discovered = list(cases(loader.discover(str(ROOT / "scripts/tests"))))
    if loader.errors:
        print("\n".join(loader.errors), file=sys.stderr)
        return 1
    try:
        selected = partition(discovered, args.index, args.count)
    except ValueError as error:
        parser.error(str(error))
    if args.list:
        for test in selected:
            print(test.id())
        return 0
    print(f"Regression shard {args.index + 1}/{args.count}: {len(selected)}/{len(discovered)} tests", flush=True)
    result = unittest.TextTestRunner(verbosity=1, durations=20).run(unittest.TestSuite(selected))
    return 0 if result.wasSuccessful() else 1


if __name__ == "__main__":
    raise SystemExit(main())
