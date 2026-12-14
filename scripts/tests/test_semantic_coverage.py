"""Source links, distinct-law coverage and public reporting across topic PRs."""

import contextlib
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

import build_site
import semantic_coverage as sc
import sync_registry


class CoverageTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.first = {
            "law_id": "cn_05_001", "article": "17_1",
            "module": "CnLaw.Semantics.Economic.Proof", "theorem": "Rules.double",
        }
        self.second = {**self.first, "article": "17", "theorem": "Rules.extra"}
        self.shard = self.root / "data/semantic_coverage/first.json"
        self.shard.parent.mkdir(parents=True)
        self.write_records(self.first)
        index = self.root / "reports/national_300_skeleton_index.json"
        index.parent.mkdir()
        statutes = []
        for i, (dept, zh) in enumerate([("Economic", "经济法"), ("Social", "社会法")], 5):
            law = f"cn_0{i}_001"
            statutes.append({
                "law_id": law, "short_title": zh, "department": zh, "department_en": dept,
                "article_count": 2, "module": f"CnLawNational.S.{dept}.S001",
            })
            directory = self.root / "CnLawNational/S" / dept
            (directory / "S001").mkdir(parents=True)
            (directory / "S001.lean").write_text(f"import CnLawNational.S.{dept}.S001.Part001\n")
            (directory / "S001/Part001.lean").write_text(
                f'def s_17 : Sec := ⟨"{law}#art17", "{law}", 17, .inForce, []⟩\n'
                f'def s_17_1 : Sec := ⟨"{law}#art17_1", "{law}", 17, .inForce, []⟩\n'
                f'def s_18 : Sec := ⟨"{law}#art18", "{law}", 18, .repealed, []⟩\n',
                encoding="utf-8",
            )
        index.write_text(json.dumps({"statutes": statutes, "totals": {"live_statutes": 2}}))
        # No AxiomAudit.lean or CnLaw.lean yet. A topic must work before post-merge sync.
        proof = self.root / "CnLaw/Semantics/Economic/Proof.lean"
        proof.parent.mkdir(parents=True)
        proof.write_text(
            "namespace Rules\n"
            "theorem double (x : Nat) : x + x = 2 * x := by omega\n"
            "theorem extra (x : Nat) : x + 1 > x := by omega\n"
            "private theorem hidden : True := True.intro\n"
            "-- theorem fake : False := by contradiction\n"
            "end Rules\n",
            encoding="utf-8",
        )

    def write_records(self, *rows):
        self.shard.write_text(json.dumps(rows), encoding="utf-8")

    def test_article_evidence_requires_active_import_and_declaration(self):
        module = self.root / "CnLawNational/S/Economic/S001.lean"
        folder = module.with_suffix("")
        part = folder / "Part001.lean"
        source = part.read_text(encoding="utf-8")
        active = module.read_text(encoding="utf-8")
        for filename, imports, content in (
            ("Part001.lean", active, "def marker : Char := '\"'\n" + f'def note := r#"\n{source}"#\n'),
            ("Part001.lean", active, 'def note := s!"{r#"\n' + source + '"#}"\n'),
            ("PartBackup.lean", active.replace("Part001", "PartBackup"), source),
            ("Part000.lean", active.replace("Part001", "Part000"), source),
            ("Part001.lean", active, '-- ' + source.replace("\n", "\n-- ")),
            ("Part001.lean", f'def note := "\n{active}"\n', source),
            ("Part001.lean", f'r#"\n{active}"#\n', source),
            ("PartBackup.lean", active, source),
            ("Part002.lean", active, source),
            ("Part001.lean", f"/-\n{active}-/\n", source),
            ("Part001.lean", active, f"/- /- nested -/\n{source}-/\n"),
            ("Part001.lean", active, f'r#"\n{source}"#\n'),
        ):
            with self.subTest(filename=filename, imports=imports, content=content):
                module.write_text(imports, encoding="utf-8")
                part.write_text("", encoding="utf-8")
                candidate = folder / filename
                candidate.write_text(content, encoding="utf-8")
                try:
                    with self.assertRaisesRegex(ValueError, "unknown live article"):
                        sc.collect_coverage(self.root)
                finally:
                    candidate.unlink()

    def test_distinct_laws_and_article_insertions(self):
        self.write_records(self.first, self.second)
        result = sc.collect_coverage(self.root)
        self.assertEqual((result["covered"], result["uncovered"], result["total"]), (1, 1, 2))
        self.assertEqual(result["by_department"], {"经济法": 1, "社会法": 0})
        self.assertEqual(result["law_ids"], ["cn_05_001"])
        self.write_records(self.first, {**self.second, "law_id": "cn_06_001"})
        self.assertEqual(sc.collect_coverage(self.root)["covered"], 2)

    def test_invalid_references(self):
        for change in (
            {"law_id": "cn_05_999"}, {"article": "17_2"}, {"article": "18"},
            {"article": 17}, {"article": ""}, {"article": " 17"}, {"extra": "value"},
            {"module": "CnLaw.Generated.Audit"}, {"module": "CnLaw.Semantics.Wrong"},
            {"theorem": "Rules.hidden"}, {"theorem": "Rules.fake"}, {"theorem": "double"},
        ):
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, "first.json row 1"):
                self.write_records({**self.first, **change})
                sc.collect_coverage(self.root)

    def test_no_reusing_one_witness_across_shards(self):
        other = self.shard.with_name("second.json")
        for law in ("cn_05_001", "cn_06_001"):
            other.write_text(json.dumps([{**self.first, "law_id": law}]))
            with self.subTest(law=law), self.assertRaisesRegex(ValueError, "duplicate theorem"):
                sc.collect_coverage(self.root)

    def test_missing_and_empty_data(self):
        self.write_records()
        with self.assertRaisesRegex(ValueError, "non-empty JSON array"):
            sc.collect_coverage(self.root)
        self.shard.unlink()
        with self.assertRaisesRegex(ValueError, "No evidence"):
            sc.collect_coverage(self.root)

    def test_cli_filters_keep_national_totals(self):
        result = sc.collect_coverage(self.root)
        out = io.StringIO()
        with patch.object(sc, "collect_coverage", return_value=result), \
                patch.object(sys, "argv", ["cli", "--json", "--uncovered", "--department", "Social"]), \
                contextlib.redirect_stdout(out):
            sc.main()
        data = json.loads(out.getvalue())
        self.assertEqual(data["total"], 2)
        self.assertEqual([r["law_id"] for r in data["statutes"]], ["cn_06_001"])

    def test_article_report_counts_keys_not_witnesses(self):
        self.write_records(self.first, {**self.second, "article": "17_1"})
        report = sc.article_report("cn_05_001", ["17", "17_1"], root=self.root)
        self.assertEqual(report["national_registered_articles"], 1)
        self.assertEqual(report["registered_in_selection"], 1)
        plain, inserted = report["articles"]
        self.assertEqual(plain, {"article": "17", "witnesses": []})
        self.assertEqual(inserted["article"], "17_1")
        self.assertEqual([w["theorem"] for w in inserted["witnesses"]], ["Rules.double", "Rules.extra"])
        self.assertEqual(inserted["witnesses"][0]["path"], "CnLaw/Semantics/Economic/Proof.lean")
        self.write_records(self.first, self.second)
        single = sc.article_report("cn_05_001", ["17", "17"], root=self.root)
        self.assertEqual((single["national_registered_laws"], single["national_registered_articles"]), (1, 2))
        self.assertEqual([r["article"] for r in single["articles"]], ["17"])
        self.write_records(self.first, {**self.second, "law_id": "cn_06_001", "article": "17_1"})
        other = sc.article_report("cn_06_001", root=self.root)
        self.assertEqual(other["national_registered_articles"], 2)
        self.assertEqual(other["articles"][1]["witnesses"][0]["theorem"], "Rules.extra")

    def test_unregistered_law_preserves_real_keys_without_implying_availability(self):
        path = self.root / "CnLawNational/S/Social/S001/Part001.lean"
        with path.open("a", encoding="utf-8") as handle:
            for key in ("art100", "art17_10", "art17_2", "art9"):
                handle.write(f'def s_{key} : Sec := ⟨"cn_06_001#{key}", "cn_06_001", 0, .inForce, []⟩\n')
        report = sc.article_report("cn_06_001", root=self.root)
        self.assertEqual([r["article"] for r in report["articles"]], ["9", "17", "17_1", "17_2", "17_10", "100"])
        self.assertEqual(report["registered_in_selection"], 0)
        self.assertIn("Claim status unknown", report["note"])
        path.write_text('def s_body : Sec := ⟨"cn_06_001#body", "cn_06_001", 0, .inForce, []⟩\n', encoding="utf-8")
        self.assertEqual(sc.article_report("cn_06_001", root=self.root)["articles"],
                         [{"article": "body", "witnesses": []}])

    def test_article_report_rejects_unknown_repealed_and_reversed_endpoints(self):
        for law, bounds in (("cn_00_000", None), ("cn_05_001", ["17", "18"]),
                            ("cn_05_001", ["17_1", "17"]), ("cn_05_001", ["17_2", "17_2"])):
            with self.subTest(law=law, bounds=bounds), self.assertRaises(ValueError):
                sc.article_report(law, bounds, root=self.root)

    def test_article_cli_lists_the_whole_property_services_chapter(self):
        args = ["cli", "--law-id", "cn_03_001", "--articles", "937", "950"]
        out = io.StringIO()
        with patch.object(sys, "argv", args + ["--json"]), contextlib.redirect_stdout(out):
            sc.main()
        report = json.loads(out.getvalue())
        self.assertEqual([r["article"] for r in report["articles"]], list(map(str, range(937, 951))))
        registered = {r["article"] for r in report["articles"] if r["witnesses"]}
        self.assertTrue({"944", "946", "949"} <= registered)
        self.assertEqual(report["registered_in_selection"], len(registered))
        for options in (["--articles", "937", "950"], args[1:] + ["--uncovered"],
                        args[1:] + ["--department", "Social"]):
            with patch.object(sys, "argv", ["cli", *options]), contextlib.redirect_stderr(io.StringIO()), \
                    self.assertRaises(SystemExit):
                sc.main()

    def test_dashboard_totals_and_source_links(self):
        data = build_site._load_dashboard_data(ROOT)
        metrics = data["metrics"]
        coverage = metrics["semantic_coverage"]
        registered = coverage["covered"]
        # Changing only corpus size or theorem inventory cannot move the coverage bar.
        changed = dict(metrics, distinct_national_laws=1, numbered_articles=1, audited_theorems=1)
        self.assertEqual(sync_registry._public_ledger_metrics(changed)["deep_laws"], registered)
        for lang in ("zh", "en"):
            page = build_site.render_dashboard_page(lang, data=data)
            self.assertIn(f"{registered} / {coverage['total']}", page)
            self.assertIn(f"{registered / coverage['total']:.1%}", page)
            self.assertIn(sync_registry.semantic_detail(data["pub"], lang=lang), page)
            layers = page.split('<section id="two-layers">')[1].split("</table>")[0]
            for key in ("corpora_count", "resolved_refs", "audited_theorems"):
                self.assertIn(f"{metrics[key]:,}", layers)
            drawer = page.split('<details class="evidence-drawer">')[1].split("</details>")[0]
            self.assertEqual(drawer.count(".lean#L"), registered)
            self.assertEqual(drawer.count('target="_blank" rel="noopener"'), registered)
            self.assertEqual(drawer.count('<span lang="zh">'), registered)
            if lang == "en":
                self.assertIn("Chinese short titles", drawer)
            self.assertIn('/reports/national_300_skeleton_index.json" target="_blank" rel="noopener"', page)
            src = "CnLaw/Semantics/Economic/FinancialRegulation/CommercialBankFines.lean"
            number = next(i for i, line in enumerate((ROOT / src).read_text(encoding="utf-8").splitlines(), 1)
                          if "theorem ceiling_drop_iff " in line)
            self.assertIn(f"/{src}#L{number}", page)


if __name__ == "__main__":
    unittest.main()
