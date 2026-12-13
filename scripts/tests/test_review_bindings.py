"""Unit tests: real project imports/codecs; compiled process results are fixtures.

Run: python -m unittest discover -s scripts/tests -p test_review_bindings.py -v
No test invokes Lake, edits project data, or proves a fixture was compiled.
"""

from __future__ import annotations

from contextlib import contextmanager, redirect_stderr, redirect_stdout
from copy import deepcopy
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import review_bindings as rb


HEAD = "d" * 40


def source(article):
    return {
        "registration": "registered", "law": "fixture-law", "title": "",
        "edition": "fixture-edition", "article": article, "suffix": 0,
        "paragraph": " 第一款\r\n保留 ",
        "quotation": f' 原文{article}：“引号” \\ 路径\r\n第二行\t e\u0301 ≠ é ',
    }


def discovered(name="Fixture.Models.binding", module="Fixture.Modules.Z"):
    return {
        "module": module, "declaration": name, "kind": "scope", **source(1),
        "reading": "declared", "models": ["Fixture.modelZ", "Fixture.modelA"],
        "modelTypes": ["Fixture.TypeZ", "Fixture.TypeA"],
        "supporting": [{**source(3), "module": module}, {**source(2), "module": module}],
        "directModel": True, "enumerationMappings": ["not projected"],
        "enumerationProjections": ["not projected"],
    }


def reading():
    return {
        "methods": ["Method.Z", "Method.A", "Method.Z"],
        "conclusion": " 解释甲\r\n原样保留\u0085\u2028\u2029 ", "scopeNote": " 范围甲 ",
        "assumptions": ["假设乙", "假设甲", "假设乙"],
        "externalFacts": ["事实乙", "事实甲"],
        "supports": [
            {"role": "Role.ForThree", "scopeNote": "来源三的范围"},
            {"role": "Role.ForTwo", "scopeNote": "来源二的范围"},
        ],
    }


def assembled(raw=None, detail=None):
    raw = deepcopy(discovered() if raw is None else raw)
    detail = deepcopy(reading() if detail is None else detail)
    result = {k: raw[k] for k in rb.BINDING_FIELDS}
    result["supporting"] = [{k: s[k] for k in rb.SOURCE_FIELDS} for s in raw["supporting"]]
    detail["supports"] = [
        {**support, "source": deepcopy(src)}
        for src, support in zip(result["supporting"], detail["supports"], strict=True)
    ]
    result["readingDetail"] = detail
    return result


def protocol(raw=None, detail=None):
    raw = discovered() if raw is None else raw
    return rb.PREFIX + json.dumps({
        "declaration": raw["declaration"], "readingDetail": reading() if detail is None else detail,
    }, ensure_ascii=False) + "\n"


def resign(document):
    document = deepcopy(document)
    document.pop("sha256", None)
    document["sha256"] = rb.build_review.digest(rb.build_review.canonical(document))
    return json.dumps(document, ensure_ascii=False)


class BindingTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        # Obtain the real old-format shape without Lean. Declaration summaries
        # below are explicitly synthetic, not evidence from a real compiler.
        impact = rb.review_impact.snapshot(rb.build_review.collect(), HEAD, lean=False)
        impact["questions"] = dict(list(impact["questions"].items())[:1])
        roots = {name for q in impact["questions"].values() for name in rb.review_impact.roots(q)}
        impact["declarations"] = {
            name: {"type": rb.build_review.digest("fixture type"), "value": None, "deps": []}
            for name in sorted(roots)
        }
        cls.impact = rb.review_impact.decode(rb.review_impact.encode(impact))

    def setUp(self):
        self.out, self.err = io.StringIO(), io.StringIO()
        self.stdout = redirect_stdout(self.out)
        self.stderr = redirect_stderr(self.err)
        self.stdout.__enter__()
        self.stderr.__enter__()
        self.addCleanup(self.stdout.__exit__, None, None, None)
        self.addCleanup(self.stderr.__exit__, None, None, None)

    def test_roundtrip_validates_impact_and_keeps_text(self):
        original = assembled()
        encoded = rb.encode(self.impact, [original])
        impact, rows = rb.decode(encoded)
        self.assertEqual(impact, self.impact)
        self.assertEqual(rows[0]["quotation"], original["quotation"])
        self.assertEqual(rows[0]["paragraph"], original["paragraph"])
        self.assertEqual(rows[0]["readingDetail"]["conclusion"], original["readingDetail"]["conclusion"])
        self.assertIn("解释甲", encoded)
        self.assertNotIn("\r", encoded)
        self.assertTrue(encoded.endswith("\n"))
        self.assertIn("independent Norm verification remain unverified", json.loads(encoded)["notice"])

    def test_projects_only_shared_fields_without_mutation_or_early_source_sort(self):
        raw = discovered()
        original = deepcopy(raw)
        projected = rb._bindings([raw], discovered=True)[0]
        self.assertEqual(raw, original)
        self.assertNotIn("directModel", projected)
        self.assertNotIn("enumerationMappings", projected)
        self.assertNotIn("enumerationProjections", projected)
        self.assertNotIn("module", projected["supporting"][0])
        self.assertEqual([s["article"] for s in projected["supporting"]], [3, 2])
        self.assertNotIn("readingDetail", projected)

    def test_set_order_is_reproducible_without_losing_duplicates(self):
        rows = [assembled(), assembled(discovered("Fixture.Models.other", "Fixture.Modules.A"))]
        rows[0]["models"].append("Fixture.modelZ")
        alternate = deepcopy(rows[::-1])
        for row in alternate:
            for key in ("models", "modelTypes", "supporting"):
                row[key].reverse()
            row["readingDetail"]["supports"].reverse()
        self.assertEqual(rb.encode(self.impact, rows), rb.encode(self.impact, alternate))
        decoded = rb.decode(rb.encode(self.impact, rows))[1]
        self.assertEqual(decoded[0]["models"].count("Fixture.modelZ"), 2)

    def test_registered_empty_and_null_title_and_pending_title(self):
        for title in ("", None):
            row = assembled()
            row["title"] = title
            self.assertEqual(rb.decode(rb.encode(self.impact, [row]))[1][0]["title"], title)
        for title in ("", None, "  "):
            row = assembled()
            row.update(registration="pending", title=title)
            with self.subTest(title=title), self.assertRaises(ValueError):
                rb.encode(self.impact, [row])

    def test_same_status_different_interpretation_is_visible(self):
        before = assembled()
        changes = {
            "methods": ["Method.New"], "conclusion": "解释乙",
            "scopeNote": "范围乙", "assumptions": ["新假设"],
            "externalFacts": ["新外部事实"],
        }
        baseline = rb.encode(self.impact, [before])
        for field, value in changes.items():
            after = deepcopy(before)
            after["readingDetail"][field] = value
            with self.subTest(field=field):
                new_text = rb.encode(self.impact, [after])
                old_impact, old_rows = rb.decode(baseline)
                new_impact, new_rows = rb.decode(new_text)
                self.assertEqual(old_impact, new_impact)
                self.assertEqual(old_rows[0]["reading"], new_rows[0]["reading"])
                self.assertNotEqual(old_rows[0]["readingDetail"], new_rows[0]["readingDetail"])
                self.assertNotEqual(baseline, new_text)
        for field in ("role", "scopeNote"):
            after = deepcopy(before)
            after["readingDetail"]["supports"][0][field] = "changed"
            self.assertNotEqual(baseline, rb.encode(self.impact, [after]))

    def test_interpretation_lists_keep_order_and_repetition(self):
        before = assembled()
        for field in ("methods", "assumptions", "externalFacts"):
            decoded = rb.decode(rb.encode(self.impact, [before]))[1][0]
            self.assertEqual(decoded["readingDetail"][field], before["readingDetail"][field])
            after = deepcopy(before)
            after["readingDetail"][field] = after["readingDetail"][field][1:] + after["readingDetail"][field][:1]
            self.assertNotEqual(rb.encode(self.impact, [before]), rb.encode(self.impact, [after]))

    def test_same_source_with_distinct_roles_is_not_collapsed(self):
        raw = discovered()
        raw["supporting"][1] = deepcopy(raw["supporting"][0])
        row = rb.decode(rb.encode(self.impact, [assembled(raw)]))[1][0]
        self.assertEqual(len(row["supporting"]), 2)
        self.assertEqual(len(row["readingDetail"]["supports"]), 2)
        self.assertEqual({s["role"] for s in row["readingDetail"]["supports"]}, {"Role.ForThree", "Role.ForTwo"})

    def test_missing_fields_are_rejected(self):
        for field in (*rb.BINDING_FIELDS, "readingDetail"):
            row = assembled()
            del row[field]
            with self.subTest(field=field), self.assertRaises(ValueError):
                rb.encode(self.impact, [row])
        for field in rb.SOURCE_FIELDS:
            raw = discovered()
            del raw["supporting"][0][field]
            with self.subTest(source_field=field), self.assertRaises(ValueError):
                rb._bindings([raw], discovered=True)
        for field in rb.READING_FIELDS:
            row = assembled()
            del row["readingDetail"][field]
            with self.subTest(reading_field=field), self.assertRaises(ValueError):
                rb.encode(self.impact, [row])

    def test_invalid_shapes_types_and_enums(self):
        bad = {
            "module": [None, ""], "declaration": [None, "  "], "kind": ["theorem", []],
            "registration": ["verified", {}], "article": [True, 0, -1, 1.0, "1"],
            "suffix": [False, -1, 0.0], "edition": [None, 2021], "quotation": [None],
            "paragraph": [[]], "reading": ["passed", None], "title": [123],
            "models": [None, "name", [1]], "modelTypes": [{}], "supporting": [None, {}],
        }
        for field, values in bad.items():
            for value in values:
                row = assembled()
                row[field] = value
                with self.subTest(field=field, value=value), self.assertRaises(ValueError):
                    rb.encode(self.impact, [row])
        for field, value in (("methods", [1]), ("conclusion", None), ("scopeNote", 1),
                             ("assumptions", "text"), ("externalFacts", {}), ("supports", None)):
            row = assembled()
            row["readingDetail"][field] = value
            with self.subTest(detail=field), self.assertRaises(ValueError):
                rb.encode(self.impact, [row])

    def test_discovery_must_be_nonempty_list_and_declarations_unique(self):
        for value in ([], {}, None, "", iter([discovered()])):
            with self.subTest(value=type(value).__name__), self.assertRaises(ValueError):
                rb._bindings(value, discovered=True)
        raw = discovered()
        with self.assertRaisesRegex(ValueError, "duplicate declaration"):
            rb._bindings([raw, deepcopy(raw)], discovered=True)
        with self.assertRaises(ValueError):
            rb.encode(self.impact, [assembled(), assembled()])

    def test_unlinked_binding_and_missing_reading_status_remain_visible(self):
        row = assembled()
        self.assertNotIn(row["declaration"], self.impact["declarations"])
        for status in ("declared", "incomplete", "missing"):
            row["reading"] = status
            decoded = rb.decode(rb.encode(self.impact, [row]))[1][0]
            self.assertEqual(decoded["reading"], status)
            self.assertIn("readingDetail", decoded)

    def test_compiled_snapshot_is_required(self):
        impact = deepcopy(self.impact)
        impact["declarations"] = None
        with self.assertRaises(ValueError):
            rb.encode(impact, [assembled()])
        document = json.loads(rb.encode(self.impact, [assembled()]))
        document["impact"] = impact
        with self.assertRaises(ValueError):
            rb.decode(resign(document))

    def test_outer_checksum_covers_binding_and_interpretation(self):
        document = json.loads(rb.encode(self.impact, [assembled()]))
        for field in ("quotation", "readingDetail"):
            changed = deepcopy(document)
            if field == "quotation":
                changed["bindings"][0][field] += "篡改"
            else:
                changed["bindings"][0][field]["conclusion"] += "篡改"
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "checksum"):
                rb.decode(json.dumps(changed))

    def test_impact_integrity_and_structure_are_both_checked(self):
        document = json.loads(rb.encode(self.impact, [assembled()]))
        document["impact"]["head"] = "e" * 40
        with self.assertRaisesRegex(ValueError, "checksum"):
            rb.decode(json.dumps(document))
        document["impact"]["questions"] = {}
        with self.assertRaises(ValueError):
            rb.decode(resign(document))

    def test_json_duplicate_keys_nonfinite_and_envelope_errors(self):
        text = rb.encode(self.impact, [assembled()])
        for bad in ('{"format":"duplicate",' + text[1:], text.replace('"article": 1', '"article": NaN', 1)):
            with self.subTest(text=bad[:40]), self.assertRaises(ValueError):
                rb.decode(bad)
        for field in ("notice", "format", "sha256"):
            document = json.loads(text)
            document[field] = "wrong"
            with self.subTest(field=field), self.assertRaises(ValueError):
                rb.decode(json.dumps(document))
        document = json.loads(text)
        document["bindings"][0]["unknown"] = "not allowed in stored projection"
        with self.assertRaises(ValueError):
            rb.decode(resign(document))

    def test_support_source_count_and_identity_are_checked(self):
        row = assembled()
        row["readingDetail"]["supports"].pop()
        with self.assertRaisesRegex(ValueError, "count mismatch"):
            rb.encode(self.impact, [row])
        row = assembled()
        row["readingDetail"]["supports"][0]["source"]["quotation"] += "other"
        with self.assertRaisesRegex(ValueError, "multiset mismatch"):
            rb.encode(self.impact, [row])

    def test_readings_uses_validated_names_and_pure_declaration_calls(self):
        raw = discovered()
        rows = rb._bindings([raw], discovered=True)
        module_token = rb.nv.lean_name(raw["module"])
        declaration_token = rb.nv.lean_name(raw["declaration"])
        with patch.object(rb.nv, "lean_name", wraps=rb.nv.lean_name) as validator, \
             patch.object(rb, "_run", side_effect=["build diagnostic", protocol(raw)]) as run:
            result = rb._readings(rows)
        self.assertEqual(run.call_args_list[0].args[0], ["lake", "build", "CnLawNormVerify.ReviewReadings"])
        self.assertEqual(run.call_args_list[1].args[0], ["lake", "env", "lean", "--stdin"])
        code = run.call_args_list[1].kwargs["input"]
        self.assertIn(f"import {module_token}\n", code)
        self.assertIn(f'emit "Fixture.Models.binding" (_root_.{declaration_token})', code)
        self.assertNotIn(raw["quotation"], code)
        self.assertNotIn("#check", code)
        self.assertEqual(validator.call_count, 2)
        roles = {s["source"]["article"]: s["role"] for s in result[0]["readingDetail"]["supports"]}
        self.assertEqual(roles, {3: "Role.ForThree", 2: "Role.ForTwo"})

    def test_reverse_sources_and_roles_together_produces_same_evidence(self):
        raw, detail = discovered(), reading()
        with patch.object(rb, "_run", side_effect=["", protocol(raw, detail)]):
            first = rb._readings(rb._bindings([raw], discovered=True))
        raw["supporting"].reverse()
        detail["supports"].reverse()
        with patch.object(rb, "_run", side_effect=["", protocol(raw, detail)]):
            second = rb._readings(rb._bindings([raw], discovered=True))
        self.assertEqual(rb.encode(self.impact, first), rb.encode(self.impact, second))

    def test_validator_rejection_prevents_lake(self):
        native_validator = rb.nv.lean_name
        for field in ("module", "declaration"):
            row = discovered()
            row[field] = 'Bad\n#eval IO.println "injected"'

            def reject(name):
                if name == row[field]:
                    raise ValueError("simulated upstream name rejection")
                return native_validator(name)

            with self.subTest(field=field), patch.object(rb.nv, "lean_name", side_effect=reject), \
                 patch.object(rb, "_run") as run:
                with self.assertRaisesRegex(ValueError, "upstream name rejection"):
                    rb._readings(rb._bindings([row], discovered=True))
                run.assert_not_called()
        for invalid in (None, False, ""):
            with patch.object(rb.nv, "lean_name", return_value=invalid), patch.object(rb, "_run") as run:
                with self.assertRaises(ValueError):
                    rb._readings(rb._bindings([discovered()], discovered=True))
                run.assert_not_called()

    def test_name_renderer_is_used_without_changing_protocol_identity(self):
        def render(name):
            return ".".join(f"«{part}»" for part in name.split("."))

        with patch.object(rb.nv, "lean_name", side_effect=render), \
             patch.object(rb, "_run", side_effect=["", protocol()]) as run:
            rows = rb._readings(rb._bindings([discovered()], discovered=True))
        code = run.call_args.kwargs["input"]
        self.assertIn("import «Fixture».«Modules».«Z»", code)
        self.assertIn('emit "Fixture.Models.binding" (_root_.«Fixture».«Models».«binding»)', code)
        self.assertEqual(rows[0]["declaration"], "Fixture.Models.binding")

    def test_incomplete_duplicate_unknown_or_invalid_lean_output_fails(self):
        missing_support = reading()
        missing_support["supports"].pop()
        extra_field = reading()
        extra_field["guess"] = "not allowed"
        duplicate_key = protocol().replace('"declaration":', '"declaration":"duplicate","declaration":', 1)
        outputs = (
            "", "a diagnostic only\n", protocol() + protocol(),
            protocol(discovered("Fixture.unknown")), rb.PREFIX + "{bad json}\n",
            duplicate_key, protocol(detail=missing_support), protocol(detail=extra_field),
        )
        for output in outputs:
            with self.subTest(output=output[:70]), patch.object(rb, "_run", side_effect=["", output]):
                with self.assertRaises(ValueError):
                    rb._readings(rb._bindings([discovered()], discovered=True))

    def test_nonzero_process_with_complete_output_is_still_failure(self):
        failure = subprocess.CalledProcessError(1, ["lake"], output=protocol(), stderr="compile failure")
        with patch.object(rb, "_run", side_effect=["", failure]):
            with self.assertRaises(subprocess.CalledProcessError):
                rb._readings(rb._bindings([discovered()], discovered=True))

    def test_multi_binding_extraction_imports_sorted_unique_modules(self):
        raw = [discovered("Fixture.z", "Fixture.Modules.Z"), discovered("Fixture.a", "Fixture.Modules.A"),
               discovered("Fixture.b", "Fixture.Modules.A")]
        with patch.object(rb, "_run", side_effect=["", "".join(protocol(r) for r in raw)]) as run:
            result = rb._readings(rb._bindings(raw, discovered=True))
        code = run.call_args.kwargs["input"]
        import_a = "import " + rb.nv.lean_name("Fixture.Modules.A")
        import_z = "import " + rb.nv.lean_name("Fixture.Modules.Z")
        self.assertLess(code.index(import_a), code.index(import_z))
        self.assertEqual(code.count(import_a), 1)
        self.assertEqual(len(result), 3)

    def test_subprocess_arguments_and_git_local_inputs(self):
        completed = subprocess.CompletedProcess(["git"], 0, "output", "visible diagnostic\n")
        with patch.object(rb.subprocess, "run", return_value=completed) as run:
            self.assertEqual(rb._run(["git", "rev-parse", "HEAD"]), "output")
        self.assertEqual(run.call_args.kwargs["cwd"], rb.ROOT)
        self.assertTrue(run.call_args.kwargs["check"])
        self.assertNotIn("shell", run.call_args.kwargs)
        self.assertIn("visible diagnostic", self.err.getvalue())
        with patch.object(rb, "_run", side_effect=[HEAD + "\n", " M scripts/example.py\n"]) as run:
            self.assertEqual(rb._git_state(), (HEAD, " M scripts/example.py\n"))
        self.assertEqual([c.args[0] for c in run.call_args_list], [
            ["git", "rev-parse", "HEAD"], ["git", "status", "--porcelain"],
        ])

    @contextmanager
    def capture_fixture(self, *, status="", after=None):
        with tempfile.TemporaryDirectory() as directory:
            registrations = Path(directory) / "registrations.json"
            registrations.write_text('{"fixture":"registrations"}', encoding="utf-8")
            raw = [discovered("Fixture.z", "Fixture.Modules.Z"), discovered("Fixture.a", "Fixture.Modules.A")]
            impact = deepcopy(self.impact)
            impact["head"] = HEAD + ("+local" if status else "")
            events = []

            def discover(data, *, all_models):
                self.assertEqual(data, {"fixture": "registrations"})
                self.assertIs(all_models, True)
                events.append("discover")
                return deepcopy(raw)

            def snapshot(data, head, *, lean, modules, anchors):
                self.assertEqual(data, {"fixture": "questions"})
                self.assertEqual(head, impact["head"])
                self.assertIs(lean, True)
                self.assertEqual(modules, ["Fixture.Modules.A", "Fixture.Modules.Z"])
                self.assertEqual(anchors, ["Fixture.a", "Fixture.modelA", "Fixture.modelZ", "Fixture.z"])
                events.append("snapshot")
                return deepcopy(impact)

            with (
                patch.object(rb.nv, "REGISTRATIONS", registrations),
                patch.object(rb.nv, "discover_bindings", side_effect=discover) as discovery,
                patch.object(rb, "_git_state", side_effect=[(HEAD, status), after or (HEAD, status)]),
                patch.object(rb, "_run", side_effect=["", "".join(protocol(r) for r in raw)]),
                patch.object(rb.build_review, "collect", return_value={"fixture": "questions"}),
                patch.object(rb.review_impact, "snapshot", side_effect=snapshot) as snap,
            ):
                yield events, discovery, snap, registrations

    def test_collection_discovers_before_extended_snapshot_and_marks_local(self):
        for status in ("", " M fixture.py\n"):
            with self.subTest(status=status), self.capture_fixture(status=status) as (events, discovery, snap, _):
                impact, rows = rb.collect()
                self.assertEqual(impact["head"], HEAD + ("+local" if status else ""))
                self.assertEqual(events, ["discover", "snapshot"])
                self.assertEqual(len(rows), 2)
                discovery.assert_called_once()
                snap.assert_called_once()

    def test_collection_observed_head_or_status_change_is_failure(self):
        for after in (("e" * 40, ""), (HEAD, " M changed\n")):
            with self.subTest(after=after), self.capture_fixture(after=after):
                with self.assertRaisesRegex(ValueError, "changed"):
                    rb.collect()

    def test_old_snapshot_signature_has_no_fallback(self):
        with self.capture_fixture(), patch.object(rb.review_impact, "snapshot", side_effect=TypeError("modules unsupported")) as snap:
            with self.assertRaisesRegex(TypeError, "modules unsupported"):
                rb.collect()
            snap.assert_called_once()
            self.assertIn("modules", snap.call_args.kwargs)

    def test_registration_or_discovery_failure_does_not_reach_snapshot(self):
        for problem in ("bad json", "empty", "exception", "missing file"):
            with self.subTest(problem=problem), self.capture_fixture() as (_, discovery, snap, registrations):
                if problem == "bad json":
                    registrations.write_text("{", encoding="utf-8")
                elif problem == "missing file":
                    registrations.unlink()
                elif problem == "empty":
                    discovery.side_effect = None
                    discovery.return_value = []
                else:
                    discovery.side_effect = RuntimeError("discovery failed")
                with self.assertRaises((ValueError, RuntimeError, FileNotFoundError)):
                    rb.collect()
                snap.assert_not_called()

    def test_cli_writes_new_readable_file_and_warns_about_zero_exact_intersection(self):
        with tempfile.TemporaryDirectory() as directory, self.capture_fixture():
            output = Path(directory) / "bindings.json"
            self.assertEqual(rb.main(["-o", str(output)]), 0)
            data = output.read_bytes()
            self.assertFalse(data.startswith(b"\xef\xbb\xbf"))
            self.assertNotIn(b"\r", data)
            impact, rows = rb.decode(data.decode("utf-8"))
            self.assertEqual(impact["head"], HEAD)
            self.assertEqual(len(rows), 2)
            self.assertIn("Created", self.out.getvalue())
            self.assertIn("not evidence of no impact", self.err.getvalue())
            self.assertIn("remain unverified", self.err.getvalue())

    def test_existing_file_and_dangling_symlink_are_never_overwritten(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "bindings.json"
            output.write_bytes(b"keep exactly\r\n")
            with patch.object(rb, "collect") as collect:
                self.assertEqual(rb.main(["-o", str(output)]), 1)
                collect.assert_not_called()
            self.assertEqual(output.read_bytes(), b"keep exactly\r\n")
            link = Path(directory) / "dangling.json"
            link.symlink_to(Path(directory) / "absent.json")
            with patch.object(rb, "collect") as collect:
                self.assertEqual(rb.main(["-o", str(link)]), 1)
                collect.assert_not_called()
            self.assertTrue(link.is_symlink())

    def test_exclusive_create_handles_file_appearing_during_collection(self):
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "bindings.json"

            def collect():
                output.write_text("another writer", encoding="utf-8")
                return self.impact, [assembled()]

            with patch.object(rb, "collect", side_effect=collect):
                self.assertEqual(rb.main(["-o", str(output)]), 1)
            self.assertEqual(output.read_text(encoding="utf-8"), "another writer")

    def test_failure_never_creates_success_file_even_system_exit_zero(self):
        failures = (
            RuntimeError("discovery failed"), ValueError("bad evidence"), SystemExit(0),
            subprocess.CalledProcessError(1, ["lake"], output=protocol(), stderr="compile failed"),
        )
        with tempfile.TemporaryDirectory() as directory:
            for i, failure in enumerate(failures):
                output = Path(directory) / f"failure-{i}.json"
                with self.subTest(failure=type(failure).__name__), patch.object(rb, "collect", side_effect=failure):
                    self.assertEqual(rb.main(["-o", str(output)]), 1)
                    self.assertFalse(output.exists())


if __name__ == "__main__":
    unittest.main()
