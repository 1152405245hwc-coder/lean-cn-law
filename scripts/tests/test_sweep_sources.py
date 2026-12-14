"""Offline checks for edition and source consistency in both Z3 sweeps."""

import contextlib
import io
import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch
from urllib.parse import quote

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))

import admin_regs_z3_sweep as admin  # noqa: E402
import national_z3_sweep as national  # noqa: E402
import numeric_rule_trace as trace  # noqa: E402


class SweepSourceTests(unittest.TestCase):
    @contextlib.contextmanager
    def copied_outputs(self, sweep):
        with contextlib.ExitStack() as stack:
            root = Path(stack.enter_context(tempfile.TemporaryDirectory()))
            for name in ("OUT_JSON", "OUT_CSV", "OUT_REPORT"):
                original = getattr(sweep, name)
                target = root / original.name
                target.write_bytes(original.read_bytes())
                stack.enter_context(patch.object(sweep, name, target))
            yield sweep.OUT_JSON.read_text(encoding="utf-8")

    def check_cli(self, sweep, expected, diagnostic=""):
        paths = (sweep.OUT_JSON, sweep.OUT_CSV, sweep.OUT_REPORT)
        before = [(p.read_bytes(), p.stat().st_mtime_ns) for p in paths]
        diagnostics = io.StringIO()
        with contextlib.redirect_stderr(diagnostics), contextlib.redirect_stdout(diagnostics):
            status = sweep.main(["--check-committed"])
        output = diagnostics.getvalue()
        self.assertEqual(status, expected, output)
        if diagnostic:
            self.assertIn(diagnostic, output)
            self.assertNotIn("out of sync", output)
            self.assertNotIn("does not match integer counts", output)
        self.assertEqual([(p.read_bytes(), p.stat().st_mtime_ns) for p in paths], before)

    @staticmethod
    def write_payload(sweep, payload):
        rows = payload["findings"]
        if sweep is admin:
            payload["summary"]["distinct_regulations_with_findings"] = len(
                {row["reg_short_title"] for row in rows}
            )
        sweep.OUT_JSON.write_bytes(sweep.render_json_text(payload).encode())
        sweep.OUT_CSV.write_bytes(sweep.render_csv_text(rows).encode())
        sweep.OUT_REPORT.write_bytes(sweep.render_report_md(payload).encode())

    def test_committed_sources(self):
        for sweep in (national, admin):
            with self.subTest(sweep=sweep.__name__), self.copied_outputs(sweep), \
                    patch.object(national, "require_z3", side_effect=AssertionError("offline solver call")):
                self.check_cli(sweep, 0)

    def test_duplicate_json_keys_at_each_object_level(self):
        for sweep in (national, admin):
            with self.subTest(sweep=sweep.__name__), self.copied_outputs(sweep) as raw:
                finding_start = raw.index('"findings":')
                for key, offset in (
                    ("findings", 0), ("summary", 0), ("as_of", 0),
                    ("as_of", finding_start), ("official_url", finding_start),
                ):
                    with self.subTest(key=key, offset=offset):
                        marker = json.dumps(key) + ": "
                        changed = raw[:offset] + raw[offset:].replace(marker, marker + "null, " + marker, 1)
                        self.assertNotEqual(raw, changed)
                        # Last-key-wins decoding would preserve the original payload.
                        self.assertEqual(json.loads(changed), json.loads(raw))
                        sweep.OUT_JSON.write_bytes(changed.encode())
                        self.check_cli(sweep, 1, "duplicate JSON key")
                row = json.loads(raw)["findings"][0]
                marker = '"id": ' + json.dumps(row["id"])
                sweep.OUT_JSON.write_bytes(raw.replace(marker, marker + ", " + marker, 1).encode())
                self.check_cli(sweep, 1, "duplicate JSON key")

    def test_duplicate_embedded_witness_keys_in_both_orders(self):
        for sweep, field in (
            (national, "complete_interval_inversion"), (admin, "floor_inversion"),
        ):
            with self.subTest(sweep=sweep.__name__), self.copied_outputs(sweep) as raw:
                self.check_cli(sweep, 0)
                for first, last in ((False, True), (True, False)):
                    with self.subTest(first=first, last=last):
                        payload = json.loads(raw)
                        row = payload["findings"][0]
                        witness = row["z3_witness"]
                        self.assertIs(json.loads(witness)[field], True)
                        marker = json.dumps(field) + ": true"
                        self.assertEqual(witness.count(marker), 1)
                        duplicate = ", ".join(
                            f"{json.dumps(field)}: {json.dumps(value)}" for value in (first, last)
                        )
                        row["z3_witness"] = witness.replace(marker, duplicate, 1)
                        self.assertIs(json.loads(row["z3_witness"])[field], last)
                        # Keep all outputs in sync: rejection must name the duplicate.
                        self.write_payload(sweep, payload)
                        self.check_cli(sweep, 1, f"duplicate JSON key {field!r}")

    def test_rerendered_row_drift_is_rejected(self):
        for sweep in (national, admin):
            with self.subTest(sweep=sweep.__name__), self.copied_outputs(sweep) as raw:
                rows = json.loads(raw)["findings"]
                identity = "law_id" if sweep is national else "reg_short_title"
                other = next(row for row in rows if row[identity] != rows[0][identity])
                self.assertNotEqual(rows[0]["official_url"], other["official_url"])
                cases = [
                    ("as_of", "1900-01-01", "as_of"),
                    ("as_of", None, "as_of"),
                    ("as_of", [], "as_of"),
                    ("official_url", other["official_url"], "official_url"),
                    (identity, "unknown-source-identity", "source"),
                    ("provision_id", other["provision_id"], "source"),
                ]
                if sweep is admin:
                    cases.append(("effective_date", "1900-01-01", "source"))
                for field, value, diagnostic in cases:
                    with self.subTest(field=field, value=value):
                        payload = json.loads(raw)
                        payload["findings"][0][field] = value
                        self.write_payload(sweep, payload)
                        self.check_cli(sweep, 1, diagnostic)
                payload = json.loads(raw)
                del payload["findings"][0]["as_of"]
                self.write_payload(sweep, payload)
                self.check_cli(sweep, 1, "as_of")

    def test_consistent_date_drift_still_rejects_another_edition(self):
        for sweep in (national, admin):
            with self.subTest(sweep=sweep.__name__), self.copied_outputs(sweep) as raw:
                payload = json.loads(raw)
                payload["summary"]["as_of"] = "1900-01-01"
                for row in payload["findings"]:
                    row["as_of"] = payload["summary"]["as_of"]
                self.write_payload(sweep, payload)
                self.check_cli(sweep, 1, "summary.as_of")

    def test_rerendered_same_law_article_and_citation_drift(self):
        company = "/cn/law/cn_03_007/art252/p1"
        for sweep in (national, admin):
            with self.subTest(sweep=sweep.__name__), self.copied_outputs(sweep) as raw:
                rows = json.loads(raw)["findings"]
                i = 0
                if sweep is national:
                    i = next(i for i, row in enumerate(rows) if row["provision_id"] == company)
                row = rows[i]
                citation = row["citation_zh"]
                date = citation.split("（", 1)[1].split("）", 1)[0]
                cases = [("citation_zh", citation.replace(date, "1900-01-01", 1))]
                if sweep is national:
                    cases.extend([
                        ("citation_zh", citation.replace("《公司法》", "《商业银行法》", 1)),
                        ("citation_zh", citation.replace("第252条", "第265条", 1)),
                        ("citation_zh", citation.replace("第1款", "第2款", 1)),
                        ("official_url", row["official_url"].replace("第252条.md", "第265条.md")),
                        ("provision_id", company.replace("art252", "art999999")),
                        ("provision_id", company.replace("/p1", "/p999")),
                    ])
                for field, value in cases:
                    with self.subTest(field=field, value=value):
                        self.assertNotEqual(row[field], value)
                        payload = json.loads(raw)
                        payload["findings"][i][field] = value
                        self.write_payload(sweep, payload)
                        self.check_cli(sweep, 1, field)


class SourceScopeTests(unittest.TestCase):
    def test_source_scope_preserves_loaded_names_and_line_anchors(self):
        base = national.GITHUB_MIRROR_BLOB_BASE + "/"
        for source, file in (
            ("宪法", "宪法/第001条.md"),
            ("法律/示例法典", "法律/示例法典/第0001条.md"),
            ("法律/示例法", "法律/示例法/第133条之一.md"),
            ("行政法规/示例规定", "行政法规/示例规定/全文.md"),
            ("行政法规/示例规定", "行政法规/示例规定/附表/另名正文.md"),
            ("决定/2024/示例决定.md", "决定/2024/示例决定.md"),
        ):
            for path in (file, quote(file)):
                for anchor in ("", "#L9", "#L9-L12"):
                    with self.subTest(source=source, path=path, anchor=anchor):
                        self.assertTrue(national._source_url_matches(base + path + anchor, source))

    def test_source_scope_rejects_wrong_owner_and_ambiguous_paths(self):
        base = national.GITHUB_MIRROR_BLOB_BASE + "/"
        source = "法律/示例法"
        for url in (
            base + "法律/其他法/第001条.md",
            base + source + "附则/第001条.md",
            base + source + "/../其他法/第001条.md",
            base + source + "/%2e%2e/其他法/第001条.md",
            base + source + "/./第001条.md",
            base + source + "//第001条.md",
            base + source + "/\\其他法/第001条.md",
            base + source + "/第001条.md?path=其他法",
            base + source + "/第001条%00.md",
            base + source + "/第001条%0A.md",
            base + source + "/第001条%7F.md",
            national.GITHUB_MIRROR_BLOB_BASE + "extra/" + source + "/第001条.md",
            base.replace(national.PINNED_COMMIT, "0" * 40) + source + "/第001条.md",
            None,
        ):
            with self.subTest(url=url):
                self.assertFalse(national._source_url_matches(url, source))
        file = "决定/2024/示例决定.md"
        for suffix in (".old", "/全文.md"):
            self.assertFalse(national._source_url_matches(base + file + suffix, file))

    @contextlib.contextmanager
    def source_fixture(self, sweep, source):
        title, effective = "名称与路径不同的规范", "2024-01-01"
        citation = f"《{title}》（{effective}）第133条之一第2款"
        if sweep is national:
            record = {"law_id": "fixture", "mirror_path": source,
                      "short_title": title, "effective_date": effective}
            authority = {"pinned_mirror_commit": sweep.PINNED_COMMIT,
                         "as_of_date": sweep.AS_OF_DATE, "statutes": [record]}
            row = {"law_id": "fixture", "provision_id": "/cn/law/fixture/art133_1/p2", "citation_zh": citation}
            with tempfile.TemporaryDirectory() as td:
                path = Path(td) / "source-index.json"
                path.write_text(json.dumps(authority), encoding="utf-8")
                body = source if source.endswith(".md") else source + "/全文.md"
                sections = {"133_1": ({2}, source + "/第133条之一.md", 1), "0": ({1}, body, 1)}
                with patch.object(sweep, "SKELETON_INDEX_PATH", path), \
                        patch.object(trace, "read_sections", return_value=sections):
                    yield authority, record, row, path
        else:
            record = {"short_title": title, "effective": effective,
                      "status": "in_force", "path": source}
            authority = {"mirror": {"commit": sweep.PINNED_COMMIT},
                         "as_of": sweep.AS_OF_DATE, "instruments": [record]}
            row = {"reg_short_title": title, "effective_date": effective, "citation_zh": citation,
                   "provision_id": f"/cn/admin_reg/{admin._reg_slug(source)}/art133_1/p2"}
            with patch.object(admin.arc, "verify_committed_artifacts", return_value=authority):
                yield authority, record, row, None

    def test_source_metadata_accepts_inserted_articles_and_unnumbered_bodies(self):
        for sweep in (national, admin):
            for source, file, unnumbered in (
                ("其他目录/规范", "其他目录/规范/第133条之一.md", False),
                ("其他目录/规范", "其他目录/规范/全文.md", True),
                ("其他目录/决定.md", "其他目录/决定.md", True),
            ):
                with self.subTest(sweep=sweep.__name__, source=source, file=file):
                    with self.source_fixture(sweep, source) as (_, _, row, _):
                        if unnumbered:
                            head = row["provision_id"].split("/art", 1)[0]
                            row["provision_id"] = head + ("/art0" if sweep is national else "/full/line9")
                            row["citation_zh"] = row["citation_zh"].split("）", 1)[0] + "）全文"
                        row["citation_zh"] += " × 《其他法》（2020-01-01）第5条"
                        row.update(id="fixture", official_url=f"{national.GITHUB_MIRROR_BLOB_BASE}/{file}#L9")
                        self.assertEqual(sweep._check_finding_sources([row]), [])
                        row["official_url"] = f"{national.GITHUB_MIRROR_BLOB_BASE}/其他目录/别的规范/全文.md"
                        errors = sweep._check_finding_sources([row])
                        self.assertTrue(any("official_url" in error for error in errors), errors)

    def test_national_first_citation_matches_explicit_location(self):
        source = "其他目录/规范"
        with self.source_fixture(national, source) as (authority, record, row, path):
            record["short_title"] = "关于《示例法》的决定"
            path.write_text(json.dumps(authority), encoding="utf-8")
            prefix = f"《{record['short_title']}》（{record['effective_date']}）"
            for location, citation, valid in (
                ("art133_1/p2", "第133条之一第2款", True),
                ("art133_1/p2", "第一百三十三条之一第二款", True),
                ("art133_1/p2", "第133条之1第2款", True),
                ("art133_1/p2", "第133_1条第2款", True),
                ("art133_1/p2", "第133_1条第2(3)款〔扫描说明〕", True),
                ("art133_1/p2", "第133条之一", True),
                ("art133_1", "第133_1条 × 第5条第9款", True),
                ("art133_1/p2", "第133条之一 × 《其他法》（2020-01-01）第5条第9款", True),
                ("art0", "全文", True),
                ("art0", "第0条 × 第5条第9款", True),
                ("art0/p1", "第0条第1款", True),
                ("art133_1/p2", "第133条第2款", False),
                ("art133_1/p2", "第133条之二第2款", False),
                ("art133_1/p2", "第133_2条第2款", False),
                ("art133_1/p2", "第133条之一第1款", False),
                ("art133_1/p2", "第133_1条第1(2)款", False),
                ("art133_1/p2", "第133条之零第2款", False),
                ("art133_1/p2", "第133条之一第" + "1" * 5000 + "款", False),
                ("art133_1/p2", "第133条第2款 × 第133条之一第2款", False),
                ("art133_1/p2", "未标条号 × 第133条之一第2款", False),
                ("art133_1", "第133条之一第2款", False),
                ("art133_1/p2", "全文", False),
                ("art0", "第133条之一", False),
            ):
                with self.subTest(location=location, citation=citation):
                    file = "全文.md" if location.startswith("art0") else "第133条之一.md"
                    row.update(
                        id="fixture", provision_id=f"/cn/law/fixture/{location}",
                        citation_zh=prefix + citation,
                        official_url=f"{national.GITHUB_MIRROR_BLOB_BASE}/{source}/{file}#L9",
                    )
                    errors = national._check_finding_sources([row])
                    expected = [] if valid else ["citation_zh does not match provision_id for fixture"]
                    self.assertEqual(errors, expected)

    def test_missing_national_section_evidence_rejects_matching_directory(self):
        with self.source_fixture(national, "法律/示例法") as (_, _, row, _):
            row["official_url"] = national.GITHUB_MIRROR_BLOB_BASE + "/法律/示例法/第133条之一.md"
            with patch.object(trace, "read_sections", side_effect=OSError("missing section shard")):
                errors = national._check_finding_sources([row])
            self.assertTrue(any("missing section shard" in error for error in errors), errors)

    def test_source_metadata_is_required_current_and_unambiguous(self):
        for sweep in (national, admin):
            cases = ["pin", "date", "duplicate", "missing"]
            if sweep is admin:
                cases.append("inactive")
            for case in cases:
                with self.subTest(sweep=sweep.__name__, case=case):
                    with self.source_fixture(sweep, "其他目录/规范") as (authority, record, row, path):
                        row.update(id="fixture", official_url=f"{national.GITHUB_MIRROR_BLOB_BASE}/其他目录/规范/全文.md")
                        if case == "pin":
                            if sweep is national:
                                authority["pinned_mirror_commit"] = "0" * 40
                            else:
                                authority["mirror"]["commit"] = "0" * 40
                        elif case == "date":
                            authority["as_of_date" if sweep is national else "as_of"] = "1900-01-01"
                        elif case == "duplicate":
                            authority["statutes" if sweep is national else "instruments"].append(dict(record))
                        elif case == "inactive":
                            record["status"] = "repealed"
                        else:
                            authority["statutes" if sweep is national else "instruments"].clear()
                        if path is not None:
                            path.write_text(json.dumps(authority), encoding="utf-8")
                        errors = sweep._check_finding_sources([row])
                        self.assertTrue(any("source" in error for error in errors), errors)

    def test_unavailable_or_invalid_source_metadata_fails_closed(self):
        for sweep in (national, admin):
            for case in ("missing", "invalid"):
                with self.subTest(sweep=sweep.__name__, case=case):
                    with self.source_fixture(sweep, "其他目录/规范") as (_, _, row, path):
                        if path is not None:
                            if case == "missing":
                                path.unlink()
                            else:
                                path.write_text("{", encoding="utf-8")
                            errors = sweep._check_finding_sources([row])
                        else:
                            error = OSError("missing lock") if case == "missing" else ValueError("invalid lock")
                            with patch.object(admin.arc, "verify_committed_artifacts", side_effect=error):
                                errors = sweep._check_finding_sources([row])
                        self.assertTrue(any("Cannot validate" in error for error in errors), errors)
