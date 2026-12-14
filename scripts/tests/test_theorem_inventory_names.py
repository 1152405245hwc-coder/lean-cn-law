"""Cross-check explicit Lean theorem names used to generate audit inventories."""

import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))

from build_national_skeleton import render_root_and_audit  # noqa: E402
from sync_registry import scan_public_theorems_in_source  # noqa: E402
from verification.verify_national import collect_declared_theorems, parse_audit_file  # noqa: E402


class TheoremInventoryTests(unittest.TestCase):
    def check_names(self, source: str, expected: set[str]) -> None:
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "Sample.lean"
            path.write_text(source, encoding="utf-8")
            with self.subTest(scanner="registry"):
                self.assertCountEqual(scan_public_theorems_in_source(source), expected)
            with self.subTest(scanner="national"):
                names = collect_declared_theorems([path])
                self.assertEqual(names, expected)
                _, audit = render_root_and_audit(sorted(names), n_laws=1, n_arts=1, n_paras=1)
                audit_path = path.with_name("AxiomAudit.lean")
                audit_path.write_text(audit, encoding="utf-8")
                self.assertTrue(expected.issubset(parse_audit_file(audit_path)))

    def test_attribute_spacing(self):
        for gap in (" ", "", "\t", "\n"):
            with self.subTest(gap=gap):
                self.check_names(f"@[simp]{gap}theorem probe : (1 : Nat) = 1 := rfl\n", {"probe"})

    def test_distinct_prime_suffix(self):
        self.check_names("theorem probe : True := trivial\ntheorem probe' : True := trivial\n",
                         {"probe", "probe'"})

    def test_full_names(self):
        self.check_names(
            "namespace Outer.Inner\ntheorem nested : True := trivial\nend Outer.Inner\n"
            "theorem Outer.qualified : True := trivial\n"
            "theorem valid₂ : True := trivial\ntheorem «two words» : True := trivial\n",
            {"Outer.Inner.nested", "Outer.qualified", "valid₂", "«two words»"},
        )

    def test_scoped_visibility_and_token_boundaries(self):
        self.check_names(
            "namespace/- gap -/Outer\n"
            "section Local\n"
            "@[simp]private theorem hidden : True := trivial\n"
            "private/- gap -/theorem hidden' : True := trivial\n"
            "/- @[simp]theorem fake : True := trivial -/\n"
            "theorem/- gap -/visible : True := trivial\n"
            "@[simp]protected theorem other : True := trivial\n"
            "end Local\nend Outer\n",
            {"Outer.visible", "Outer.other"},
        )

    def test_escaped_namespace_does_not_leak(self):
        self.check_names(
            "namespace «two words»\n"
            "theorem visible : True := trivial\n"
            "end «two words»\n"
            "theorem outside : True := trivial\n",
            {"«two words».visible", "outside"},
        )
