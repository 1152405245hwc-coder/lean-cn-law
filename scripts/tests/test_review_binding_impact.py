"""Controlled fixtures using the project codecs. No compilation or network."""

from copy import deepcopy
from contextlib import redirect_stderr, redirect_stdout
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import review_binding_impact as impact
import review_bindings
import review_impact


def declaration(*deps, type_="type-summary", value="value-summary"):
    return {"type": type_, "value": value, "deps": list(deps)}


def question(*theorems, primary=None, other=()):
    return {"theorems": list(theorems),
            "primary": primary if primary is not None else {"theorem": "", "support": []},
            "other": list(other)}


def source(**changes):
    result = {"registration": "registered", "law": "fixture_law", "title": None,
              "edition": "fixture-v1", "article": 1, "suffix": 0,
              "paragraph": "1", "quotation": "夹具原文甲；不是法律结论。"}
    result.update(changes)
    return result


def binding(name="B", models=("M",), **changes):
    result = {"module": "Fixture", "declaration": name, "kind": "value", **source(),
              "reading": "declared", "models": list(models), "modelTypes": ["SharedType"],
              "supporting": [],
              "readingDetail": {"methods": ["fixture-method"], "conclusion": "解释甲",
                                "scopeNote": "仅为测试材料", "assumptions": [],
                                "externalFacts": [], "supports": []}}
    result.update(changes)
    return result


def declaration_only(name, kind):
    row = {"module": "Fixture", "declaration": name, "kind": kind}
    if kind == "edition_family":
        item = {"law": "fixture_law", "edition": "fixture-v1", "title": "夹具名称"}
        return dict(row, names=[item, dict(item, edition="fixture-v2"), deepcopy(item)])
    item = source(article="91.03", title="")
    return dict(row, sources=[item, source(article=2, title=""), deepcopy(item)])


def fixture(graph, rows, questions=None, head="fixture-head"):
    return ({"head": head, "edition": "fixture-edition", "declarations": graph,
             "questions": questions if questions is not None else {"q": question("Q")}}, rows)


def standard():
    return fixture({"Q": declaration("B", "M"), "B": declaration(), "M": declaration()},
                   [binding()])


class BindingImpactTests(unittest.TestCase):
    def report(self, before, after):
        result = impact.compare(before, after)
        # Audit graph evidence independently of the change detector.
        changes = {item["binding"]: item for item in result["changes"]}
        for side, decoded in (("before", before), ("after", after)):
            snapshot, rows = decoded
            graph = snapshot["declarations"]
            rows = {row["declaration"]: row for row in rows}

            def valid_path(path):
                self.assertTrue(path)
                self.assertIsNotNone(graph)
                self.assertTrue(all(name in graph for name in path))
                for left, right in zip(path, path[1:]):
                    self.assertIn(right, graph[left]["deps"])

            for entry in result["affected"]:
                if not entry[side]:
                    continue
                q = snapshot["questions"][entry["question"]]
                roots = set(q["theorems"])
                for item in [q["primary"], *q["other"]]:
                    roots.update(item["support"])
                    if item["theorem"]:
                        roots.add(item["theorem"])
                for evidence in entry[side]:
                    valid_path(evidence["path"])
                    self.assertIn(evidence["path"][0], roots)
                    self.assertEqual(evidence["path"][-1], evidence["anchor"])
                    row = rows[evidence["binding"]]
                    if evidence["relation"] == "binding_dependency":
                        self.assertEqual(evidence["anchor"], row["declaration"])
                    else:
                        self.assertEqual(evidence["relation"], "model_candidate")
                        self.assertIn(evidence["anchor"], row["models"])
                    definitions = {d["declaration"]: d
                                   for d in changes[evidence["binding"]]["definitions"]}
                    for name in evidence["definitions"]:
                        self.assertTrue(any(p["anchor"] == evidence["anchor"]
                                            and p["relation"] == evidence["relation"]
                                            for p in definitions[name][side + "_paths"]))
                    for via in evidence["via_definitions"]:
                        valid_path(via["path"])
                        self.assertIn(via["path"][0], roots)
                        self.assertEqual(via["path"][-1], via["declaration"])
                        self.assertTrue(any(p["direction"] == "to_anchor"
                                            and p["anchor"] == evidence["anchor"]
                                            for p in definitions[via["declaration"]][side + "_paths"]))
            for change in changes.values():
                for definition in change["definitions"]:
                    for evidence in definition[side + "_paths"]:
                        valid_path(evidence["path"])
                        endpoints = ([evidence["anchor"], definition["declaration"]]
                                     if evidence["direction"] == "from_anchor" else
                                     [definition["declaration"], evidence["anchor"]])
                        self.assertEqual([evidence["path"][0], evidence["path"][-1]], endpoints)
        return result

    def test_identical_input_is_not_a_legal_clearance(self):
        before = standard()
        result = self.report(before, deepcopy(before))
        self.assertEqual(result["changes"], [])
        self.assertEqual(result["affected"], [])
        self.assertEqual(result["assessment"], "no_observed_change")
        self.assertTrue(result["coverage_complete"])
        self.assertEqual(result["coverage"]["before"]["independent_verification"], "not_provided")

    def test_metadata_fields_preserve_new_and_old_evidence(self):
        changes = {"module": "Fixture2", "kind": "scope", "registration": "pending",
                   "law": "fixture_law_2", "title": "待登记夹具", "edition": "fixture-v2",
                   "article": 2, "suffix": 1, "paragraph": "2", "quotation": "原文乙",
                   "reading": "incomplete", "models": ["M", "M2"],
                   "modelTypes": ["DifferentType"], "supporting": [source(article=3)]}
        for field, value in changes.items():
            with self.subTest(field=field):
                before = standard()
                after = deepcopy(before)
                after[1][0][field] = value
                result = self.report(before, after)
                change = result["changes"][0]
                self.assertEqual(change["fields"], [field])
                self.assertIn(impact.FIELD_REASONS[field], change["reasons"])
                self.assertEqual(change["before"][field], before[1][0][field])
                self.assertEqual(change["after"][field], value)
                self.assertEqual([q["question"] for q in result["affected"]], ["q"])

    def test_reading_detail_changes_even_when_both_declared(self):
        before = standard()
        after = deepcopy(before)
        after[1][0]["readingDetail"]["conclusion"] = "解释乙"
        result = self.report(before, after)
        change = result["changes"][0]
        self.assertEqual(change["reasons"], ["reading_detail_changed"])
        self.assertEqual(change["before"]["reading"], "declared")
        self.assertEqual(change["after"]["reading"], "declared")
        self.assertEqual(change["before"]["readingDetail"]["conclusion"], "解释甲")
        self.assertEqual(change["after"]["readingDetail"]["conclusion"], "解释乙")
        self.assertEqual(result["assessment"], "review_required")

    def test_reading_detail_is_opaque_and_preserves_arrays(self):
        before = standard()
        before[1][0]["readingDetail"] = {"unknown-nested-field": {"items": ["a", "b"]}}
        after = deepcopy(before)
        after[1][0]["readingDetail"]["unknown-nested-field"]["items"].reverse()
        result = self.report(before, after)
        self.assertEqual(result["changes"][0]["fields"], ["readingDetail"])
        self.assertEqual(result["changes"][0]["after"]["readingDetail"], after[1][0]["readingDetail"])

    def test_reading_detail_object_key_order_does_not_change_content(self):
        before = standard()
        before[1][0]["readingDetail"] = {"z": {"b": 2, "a": 1}, "a": [1, 2]}
        after = deepcopy(before)
        after[1][0]["readingDetail"] = {"a": [1, 2], "z": {"a": 1, "b": 2}}
        self.assertEqual(self.report(before, after)["changes"], [])

    def test_reading_detail_uses_json_types_not_python_numeric_equality(self):
        for old, new in ((True, 1), (False, 0), (1, 1.0)):
            with self.subTest(old=old, new=new):
                before = standard()
                before[1][0]["readingDetail"] = {"externalFacts": [{"value": old}]}
                after = deepcopy(before)
                after[1][0]["readingDetail"]["externalFacts"][0]["value"] = new
                result = self.report(before, after)
                self.assertEqual(result["changes"][0]["reasons"], ["reading_detail_changed"])

    def test_support_roles_remain_associated_with_their_sources(self):
        before = standard()
        sources = [source(quotation="来源甲"), source(quotation="来源乙")]
        before[1][0]["supporting"] = sources
        before[1][0]["readingDetail"]["supports"] = [
            {"source": sources[0], "role": "support", "scopeNote": "范围甲"},
            {"source": sources[1], "role": "limit", "scopeNote": "范围乙"},
        ]
        after = deepcopy(before)
        after[1][0]["readingDetail"]["supports"][0]["role"] = "limit"
        after[1][0]["readingDetail"]["supports"][1]["role"] = "support"
        result = self.report(before, after)
        change = result["changes"][0]
        self.assertEqual(change["fields"], ["readingDetail"])
        self.assertEqual(change["after"]["readingDetail"], after[1][0]["readingDetail"])
        self.assertEqual(len(change["after"]["supporting"]), 2)

    def test_status_only_and_new_detail_are_explicit(self):
        before = standard()
        del before[1][0]["readingDetail"]
        after = deepcopy(before)
        after[1][0]["readingDetail"] = {"conclusion": "新可见解释"}
        result = self.report(before, after)
        self.assertEqual(result["coverage"]["before"]["reading_status_only"], ["B"])
        self.assertIsNone(result["changes"][0]["before"]["readingDetail"])
        self.assertIn("reading_detail_changed", result["changes"][0]["reasons"])
        self.assertFalse(result["coverage_complete"])

    def test_status_only_change_is_not_independent_verification(self):
        before = standard()
        before[1][0]["readingDetail"] = None
        after = deepcopy(before)
        after[1][0]["reading"] = "missing"
        result = self.report(before, after)
        self.assertEqual(result["changes"][0]["reasons"], ["reading_status_changed"])
        self.assertEqual(result["coverage"]["after"]["reading_status_only"], ["B"])
        self.assertEqual(result["coverage"]["after"]["independent_verification"], "not_provided")

    def test_incomplete_reading_with_visible_detail_is_still_a_coverage_limit(self):
        before = standard()
        before[1][0]["reading"] = "incomplete"
        result = self.report(before, deepcopy(before))
        self.assertEqual(result["coverage"]["before"]["reading_states"]["incomplete"], 1)
        self.assertFalse(result["coverage_complete"])
        self.assertEqual(result["assessment"], "incomplete")

    def test_multiple_sources_with_same_locator_are_not_collapsed(self):
        before = standard()
        before[1][0]["supporting"] = [source(quotation="甲"), source(quotation="乙")]
        after = deepcopy(before)
        after[1][0]["supporting"][1]["quotation"] = "丙"
        result = self.report(before, after)
        change = result["changes"][0]
        self.assertEqual(change["reasons"], ["supporting_sources_changed"])
        self.assertEqual({s["quotation"] for s in change["before"]["supporting"]}, {"甲", "乙"})
        self.assertEqual({s["quotation"] for s in change["after"]["supporting"]}, {"甲", "丙"})

    def test_quotation_whitespace_is_not_normalized(self):
        before = standard()
        after = deepcopy(before)
        after[1][0]["quotation"] += " "
        self.assertIn("source_quotation_changed", self.report(before, after)["changes"][0]["reasons"])

    def test_status_only_supporting_multiplicity_changes(self):
        repeated, other = source(article=2), source(article=3)
        for old_count, new_count in ((1, 2), (2, 1)):
            with self.subTest(old_count=old_count, new_count=new_count):
                before = standard()
                before[1][0]["readingDetail"] = None
                before[1][0]["supporting"] = [other] + [repeated] * old_count
                after = deepcopy(before)
                after[1][0]["supporting"] = [repeated] * new_count + [other]
                result = self.report(before, after)
                self.assertEqual(len(result["changes"]), 1)
                change = result["changes"][0]
                self.assertEqual(change["fields"], ["supporting"])
                self.assertEqual(change["reasons"], ["supporting_sources_changed"])
                self.assertEqual(result["assessment"], "review_required")
                self.assertEqual([q["question"] for q in result["affected"]], ["q"])
                self.assertFalse(result["coverage_complete"])
                for side, count in (("before", old_count), ("after", new_count)):
                    self.assertEqual(result["coverage"][side]["reading_status_only"], ["B"])
                    self.assertEqual(change[side]["reading"], "declared")
                    self.assertIsNone(change[side]["readingDetail"])
                    self.assertEqual(change[side]["supporting"],
                                     sorted([other] + [repeated] * count, key=impact.canonical))
                    for evidence in result["affected"][0][side]:
                        self.assertEqual(evidence["reasons"], ["supporting_sources_changed"])

    def test_model_set_duplicates_supporting_order_and_unknown_fields_are_ignored(self):
        before = standard()
        before[1][0]["readingDetail"] = None
        before[1][0]["supporting"] = [source(article=2), source(article=2), source(article=3)]
        before[1][0]["modelTypes"] = ["Z", "A"]
        before[1][0]["enumerationMappings"] = {"untrusted-extra": 1}
        after = deepcopy(before)
        after[1][0]["supporting"].reverse()
        after[1][0]["models"] = ["M", "M"]
        after[1][0]["modelTypes"] = ["A", "Z", "A"]
        after[1][0]["enumerationMappings"] = {"untrusted-extra": 2}
        after[1][0]["enumerationProjections"] = ["do not infer"]
        self.assertEqual(self.report(before, after)["changes"], [])

    def test_cli_recursion_error_reports_error_without_stdout(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "fixture.json"
            path.write_text("{}", encoding="utf-8")
            with (mock.patch.object(impact, "decode", return_value=standard()),
                  mock.patch.object(impact, "compare", return_value={})):
                for stage in ("decode", "compare", "canonical"):
                    with self.subTest(stage=stage), mock.patch.object(
                            impact, stage, side_effect=RecursionError("maximum recursion depth exceeded")):
                        out, err = io.StringIO(), io.StringIO()
                        with redirect_stdout(out), redirect_stderr(err):
                            self.assertEqual(impact.main([str(path), str(path)]), 2)
                        self.assertEqual(out.getvalue(), "")
                        self.assertEqual(err.getvalue(),
                                         "review_binding_impact: maximum recursion depth exceeded\n")

    def test_declaration_only_metadata_order_multiplicity_and_content(self):
        for kind, field, reason in (
                ("edition_family", "names", "edition_family_names_changed"),
                ("historical_projection", "sources", "historical_projection_sources_changed")):
            for operation in ("add", "remove", "reorder", "content", "empty"):
                with self.subTest(kind=kind, operation=operation):
                    row = declaration_only("Extra", kind)
                    before = fixture({"Q": declaration("Extra"), "Extra": declaration()}, [row])
                    after = deepcopy(before)
                    items = after[1][0][field]
                    if operation == "add":
                        items.append(deepcopy(items[0]))
                    elif operation == "remove":
                        items.pop()
                    elif operation == "reorder":
                        items[0], items[1] = items[1], items[0]
                    elif operation == "content":
                        if field == "names":
                            items[0]["title"] = "changed"
                        else:
                            items[0]["article"] = 91
                    else:
                        items.clear()
                    saved = deepcopy((before, after))
                    result = self.report(before, after)
                    self.assertEqual((before, after), saved)
                    self.assertEqual(len(result["changes"]), 1)
                    change = result["changes"][0]
                    self.assertEqual(change["fields"], [field])
                    self.assertEqual(change["reasons"], [reason])
                    self.assertEqual(change["before"], row)
                    self.assertEqual(change["after"], after[1][0])
                    self.assertEqual(result["assessment"], "review_required")
                    self.assertFalse(result["coverage_complete"])
                    for side in ("before", "after"):
                        self.assertEqual(result["coverage"][side]["declaration_only_records"], {"Extra": kind})
                        self.assertEqual(result["coverage"][side]["reading_status_only"], [])
                        self.assertEqual(result["coverage"][side]["reading_states"],
                                         {"declared": 0, "incomplete": 0, "missing": 0})
                        match, = result["affected"][0][side]
                        self.assertEqual(match["relation"], "binding_dependency")
                        self.assertEqual(match["path"], ["Q", "Extra"])
                        self.assertEqual(match["reasons"], [reason])
                    change["before"][field].clear()
                    self.assertEqual((before, after), saved)

    def test_declaration_only_mixed_unchanged_is_not_model_coverage(self):
        before = standard()
        for name, kind in (("F", "edition_family"), ("H", "historical_projection")):
            before[0]["declarations"][name] = declaration()
            before[0]["declarations"]["Q"]["deps"].append(name)
            before[1].append(declaration_only(name, kind))
        after = deepcopy(before)
        after[1].reverse()
        result = self.report(before, after)
        self.assertEqual(result["changes"], [])
        self.assertEqual(result["affected"], [])
        self.assertEqual(result["assessment"], "incomplete")
        self.assertFalse(result["coverage_complete"])
        for side in ("before", "after"):
            coverage = result["coverage"][side]
            self.assertEqual(coverage["binding_count"], 3)
            self.assertEqual(coverage["matched_binding_count"], 3)
            self.assertEqual(coverage["unmatched_bindings"], [])
            self.assertEqual(coverage["declaration_only_records"],
                             {"F": "edition_family", "H": "historical_projection"})
            self.assertEqual(coverage["reading_states"], {"declared": 1, "incomplete": 0, "missing": 0})

    def test_declaration_only_no_fuzzy_or_supplemental_anchor(self):
        for kind, field in (("edition_family", "names"), ("historical_projection", "sources")):
            for graph in (None, {"Q": declaration("M"), "M": declaration(), "Extra": declaration("M")},
                          {"Q": declaration("M"), "M": declaration()}):
                with self.subTest(kind=kind, graph=graph):
                    row = declaration_only("Extra", kind)
                    row[field][0]["law"] = "M"
                    row[field][0]["title"] = "Q"
                    before = fixture(graph, [binding("B"), row])
                    after = deepcopy(before)
                    after[1][1][field].append(deepcopy(row[field][0]))
                    result = self.report(before, after)
                    self.assertEqual([c["binding"] for c in result["changes"]], ["Extra"])
                    self.assertEqual(result["unmatched_changes"], ["Extra"])
                    self.assertEqual(result["affected"], [])
                    self.assertEqual(result["assessment"], "incomplete")
                    for side in ("before", "after"):
                        coverage = result["coverage"][side]
                        if graph is None:
                            self.assertIsNone(coverage["unmatched_bindings"])
                        else:
                            self.assertIn("Extra", coverage["unmatched_bindings"])
                            self.assertEqual("Extra" in coverage["unresolved_bindings"], "Extra" not in graph)

    def test_declaration_only_add_remove_preserves_evidence_and_side(self):
        for kind in ("edition_family", "historical_projection"):
            for linked in (False, True):
                for operation in ("added", "removed"):
                    with self.subTest(kind=kind, linked=linked, operation=operation):
                        row = declaration_only("Extra", kind)
                        absent = fixture({"Q": declaration(*(["Extra"] if linked else [])),
                                          "Extra": declaration()}, [binding("B", [])])
                        present = deepcopy(absent)
                        present[1].append(row)
                        before, after = (absent, present) if operation == "added" else (present, absent)
                        result = self.report(before, after)
                        change, = result["changes"]
                        self.assertEqual(change["binding"], "Extra")
                        self.assertEqual(change["change"], operation)
                        self.assertEqual(change["reasons"], ["binding_" + operation])
                        present_side, absent_side = ("after", "before") if operation == "added" else ("before", "after")
                        self.assertEqual(change[present_side], row)
                        self.assertIsNone(change[absent_side])
                        self.assertEqual(change["binding_not_observed_sides"], [absent_side])
                        if linked:
                            self.assertEqual(result["affected"][0][absent_side], [])
                            self.assertEqual(result["affected"][0][present_side][0]["path"], ["Q", "Extra"])
                        else:
                            self.assertEqual(result["affected"], [])
                            self.assertEqual(result["unmatched_changes"], ["Extra"])
                            self.assertEqual(result["assessment"], "incomplete")

    def test_declaration_only_kind_switch_keeps_actual_side_anchors(self):
        kinds = ("value", "edition_family", "historical_projection")
        for old_kind in kinds:
            for new_kind in kinds:
                if old_kind == new_kind:
                    continue
                with self.subTest(old_kind=old_kind, new_kind=new_kind):
                    old, new = [binding("Extra", readingDetail=None) if kind == "value"
                                else declaration_only("Extra", kind) for kind in (old_kind, new_kind)]
                    graph = {"Q": declaration("M"), "R": declaration("Extra"),
                             "Extra": declaration(), "M": declaration()}
                    questions = {"model-q": question("Q"), "record-q": question("R")}
                    result = self.report(fixture(graph, [old], questions), fixture(graph, [new], questions))
                    change, = result["changes"]
                    self.assertIn("binding_kind_changed", change["reasons"])
                    self.assertEqual(change["change"], "changed")
                    self.assertEqual(change["before"], old)
                    self.assertEqual(change["after"], new)
                    self.assertEqual(set(change["fields"]), {"kind"} | (old.keys() ^ new.keys()))
                    affected = {entry["question"]: entry for entry in result["affected"]}
                    for side, kind in (("before", old_kind), ("after", new_kind)):
                        self.assertEqual(affected["record-q"][side][0]["path"], ["R", "Extra"])
                        if "value" in (old_kind, new_kind):
                            matches = affected["model-q"][side]
                            if kind == "value":
                                self.assertEqual(matches[0]["relation"], "model_candidate")
                            else:
                                self.assertEqual(matches, [])
                        else:
                            self.assertNotIn("model-q", affected)

    def test_declaration_only_definition_changes_keep_real_downstream_paths(self):
        for kind in ("edition_family", "historical_projection"):
            for changed in ("Extra", "Helper", "Branch"):
                with self.subTest(kind=kind, changed=changed):
                    before = fixture({"Q": declaration("Extra", "Branch"), "Branch": declaration("Extra"),
                                      "Extra": declaration("Helper"), "Helper": declaration(),
                                      "Unrelated": declaration()}, [declaration_only("Extra", kind)],
                                     {"q": question("Q"), "other": question("Unrelated")})
                    after = deepcopy(before)
                    after[0]["declarations"][changed]["value"] = "changed"
                    result = self.report(before, after)
                    self.assertEqual([entry["question"] for entry in result["affected"]], ["q"])
                    change, = result["changes"]
                    self.assertEqual(change["fields"], [])
                    evidence, = change["definitions"]
                    self.assertEqual(evidence["declaration"], changed)
                    expected = {"Extra": ["Extra"], "Helper": ["Extra", "Helper"],
                                "Branch": ["Branch", "Extra"]}[changed]
                    for side in ("before", "after"):
                        path, = evidence[side + "_paths"]
                        self.assertEqual(path["path"], expected)
                        self.assertEqual(path["relation"], "binding_dependency")
                        match, = result["affected"][0][side]
                        self.assertEqual(match["path"], ["Q", "Extra"])
                        self.assertEqual(match["via_definitions"],
                                         [{"declaration": "Branch", "path": ["Q", "Branch"]}]
                                         if changed == "Branch" else [])

    def test_declaration_only_changes_through_actual_model_dependency(self):
        for kind, field in (("edition_family", "names"), ("historical_projection", "sources")):
            with self.subTest(kind=kind):
                before = fixture({"Q": declaration("M"), "M": declaration("Extra"),
                                  "B": declaration("M"), "Extra": declaration(),
                                  "Other": declaration()},
                                 [binding(), declaration_only("Extra", kind)],
                                 {"q": question("Q"), "other": question("Other")})
                after = deepcopy(before)
                after[1][1][field].pop()
                result = self.report(before, after)
                self.assertEqual([c["binding"] for c in result["changes"]], ["Extra"])
                self.assertEqual([q["question"] for q in result["affected"]], ["q"])
                for side in ("before", "after"):
                    match, = result["affected"][0][side]
                    self.assertEqual(match["path"], ["Q", "M", "Extra"])
                    self.assertEqual(match["relation"], "binding_dependency")
                # A changed declaration digest, unlike metadata alone, also affects
                # the ordinary model that actually depends on this declaration.
                after = deepcopy(before)
                after[0]["declarations"]["Extra"]["value"] = "changed"
                result = self.report(before, after)
                self.assertEqual([c["binding"] for c in result["changes"]], ["B", "Extra"])
                self.assertEqual([q["question"] for q in result["affected"]], ["q"])
                for side in ("before", "after"):
                    matches = {m["binding"]: m for m in result["affected"][0][side]}
                    self.assertEqual(matches["B"]["path"], ["Q", "M"])
                    self.assertEqual(matches["B"]["definitions"], ["Extra"])
                    self.assertEqual(matches["Extra"]["path"], ["Q", "M", "Extra"])

    def test_declaration_only_missing_declaration_preserves_old_path(self):
        for kind in ("edition_family", "historical_projection"):
            with self.subTest(kind=kind):
                before = fixture({"Q": declaration("Extra"), "Extra": declaration()},
                                 [declaration_only("Extra", kind)])
                after = deepcopy(before)
                del after[0]["declarations"]["Extra"]
                result = self.report(before, after)
                change, = result["changes"]
                evidence, = change["definitions"]
                self.assertEqual(evidence["change"], "removed")
                self.assertEqual(evidence["after_paths"], [])
                self.assertEqual(result["affected"][0]["before"][0]["path"], ["Q", "Extra"])
                self.assertEqual(result["affected"][0]["after"], [])
                self.assertEqual(result["coverage"]["after"]["unresolved_bindings"], {"Extra": ["Extra"]})
                self.assertFalse(result["coverage_complete"])

    def test_declaration_only_cli_consumes_mixed_decoded_records(self):
        before = standard()
        before[1][0]["readingDetail"] = None
        before[1][0]["supporting"] = [source(article=2)]
        before[1].extend([declaration_only("F", "edition_family"), declaration_only("H", "historical_projection")])
        after = deepcopy(before)
        after[1][0]["supporting"].append(deepcopy(after[1][0]["supporting"][0]))
        after[1][1]["names"].pop()
        items = after[1][2]["sources"]
        items[0], items[1] = items[1], items[0]
        # The preceding PR owns the new envelope/decoder. Exercise C's decoded-input seam.
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "fixture.json"
            path.write_text("{}", encoding="utf-8")
            out, err = io.StringIO(), io.StringIO()
            with (mock.patch.object(impact, "decode", side_effect=[before, after]),
                  redirect_stdout(out), redirect_stderr(err)):
                self.assertEqual(impact.main([str(path), str(path)]), 0)
            self.assertEqual(err.getvalue(), "")
            result = json.loads(out.getvalue())
            self.assertEqual(result["unmatched_changes"], ["F", "H"])
            self.assertEqual({c["binding"]: c["reasons"] for c in result["changes"]}, {
                "B": ["supporting_sources_changed"], "F": ["edition_family_names_changed"],
                "H": ["historical_projection_sources_changed"],
            })
            self.assertEqual([q["question"] for q in result["affected"]], ["q"])
            self.assertFalse(result["coverage_complete"])
            self.assertEqual(result["assessment"], "review_required")
            self.assertEqual(out.getvalue(), impact.canonical(result) + "\n")

    def test_exact_constitution_names_are_a_controlled_fixture(self):
        theorem = "CnLaw.Semantics.Constitution.stateLegislativePower_iff"
        model = "CnLaw.Semantics.Constitution.exercisesStateLegislativePower"
        norm = "CnLaw.Semantics.Constitution.legislativePowerModelBinding"
        before = fixture({theorem: declaration(model), model: declaration()},
                         [binding(norm, [model])], {"fixture-constitution": question(theorem)})
        after = deepcopy(before)
        after[1][0]["readingDetail"]["conclusion"] = "夹具中的解释修订"
        result = self.report(before, after)
        match = result["affected"][0]["after"][0]
        self.assertEqual(match["path"], [theorem, model])
        self.assertEqual(match["binding"], norm)
        self.assertEqual(match["relation"], "model_candidate")
        self.assertEqual(match["reasons"], ["reading_detail_changed"])
        self.assertEqual(result["coverage"]["after"]["unresolved_bindings"], {norm: [norm]})

    def test_same_model_two_editions_are_two_candidates(self):
        before = fixture({"Q": declaration("M"), "M": declaration()},
                         [binding("B.old", edition="old"), binding("B.new", edition="new")])
        after = deepcopy(before)
        for row in after[1]:
            row["readingDetail"]["conclusion"] = "解释变更"
        result = self.report(before, after)
        matches = result["affected"][0]["after"]
        self.assertEqual([match["binding"] for match in matches], ["B.new", "B.old"])
        self.assertTrue(all(match["relation"] == "model_candidate" for match in matches))
        self.assertEqual([change["after"]["edition"] for change in result["changes"]], ["new", "old"])

    def test_direct_binding_and_model_candidate_remain_distinct(self):
        before = standard()
        after = deepcopy(before)
        after[1][0]["quotation"] = "改"
        matches = self.report(before, after)["affected"][0]["after"]
        self.assertEqual({m["relation"] for m in matches}, {"binding_dependency", "model_candidate"})
        self.assertEqual({tuple(m["path"]) for m in matches}, {("Q", "B"), ("Q", "M")})

    def test_model_types_cannot_create_an_association(self):
        graph = {"Q": declaration("M2"), "M2": declaration("T"), "T": declaration(),
                 "M1": declaration("T"), "B": declaration("T")}
        before = fixture(graph, [binding(models=["M1"], modelTypes=["T"])])
        after = deepcopy(before)
        after[1][0]["readingDetail"]["conclusion"] = "改"
        result = self.report(before, after)
        self.assertEqual(result["affected"], [])
        self.assertEqual(result["unmatched_changes"], ["B"])
        self.assertEqual(result["assessment"], "incomplete")

    def test_shared_helper_change_does_not_expand_model_identity(self):
        graph = {"Q": declaration("M2"), "M2": declaration("T"), "T": declaration(),
                 "M1": declaration("T"), "B": declaration()}
        before = fixture(graph, [binding(models=["M1"])])
        after = deepcopy(before)
        after[0]["declarations"]["T"]["value"] = "changed"
        result = self.report(before, after)
        self.assertEqual(result["affected"], [])
        self.assertEqual(result["unmatched_changes"], ["B"])
        self.assertIn("model_dependency_changed", result["changes"][0]["reasons"])

    def test_same_name_model_type_value_and_dependency_changes(self):
        for field, value in (("type", "new-proposition"), ("value", None), ("deps", ["Helper"])):
            with self.subTest(field=field):
                before = standard()
                before[0]["declarations"]["Helper"] = declaration()
                after = deepcopy(before)
                after[0]["declarations"]["M"][field] = value
                result = self.report(before, after)
                change = result["changes"][0]
                self.assertEqual(change["fields"], [])
                self.assertEqual(change["definitions"][0]["fields"], [field])
                self.assertIn("model_definition_changed", change["reasons"])
                self.assertTrue(all(m["anchor"] == "M" for m in result["affected"][0]["after"]))

    def test_binding_definition_changes_without_row_metadata_changes(self):
        before = standard()
        after = deepcopy(before)
        after[0]["declarations"]["B"]["type"] = "changed-proposition-summary"
        result = self.report(before, after)
        self.assertEqual(result["changes"][0]["reasons"], ["binding_definition_changed"])
        self.assertEqual(result["affected"][0]["after"][0]["path"], ["Q", "B"])

    def test_same_name_root_proposition_change_is_retained_only_for_its_paths(self):
        before = standard()
        before[0]["declarations"]["Unrelated"] = declaration()
        before[0]["questions"]["other-q"] = question("Unrelated")
        after = deepcopy(before)
        after[0]["declarations"]["Q"]["type"] = "changed-proposition-summary"
        result = self.report(before, after)
        self.assertEqual([entry["question"] for entry in result["affected"]], ["q"])
        self.assertEqual(result["changes"][0]["reasons"], ["dependent_declaration_changed"])
        match = result["affected"][0]["after"][0]
        self.assertEqual(match["via_definitions"], [{"declaration": "Q", "path": ["Q"]}])

    def test_changed_alternative_path_is_not_hidden_by_shortest_anchor_path(self):
        before = fixture({"Q": declaration("A", "Z"), "A": declaration("M"),
                          "Z": declaration("M"), "M": declaration()}, [binding()])
        after = deepcopy(before)
        after[0]["declarations"]["Z"]["value"] = "changed"
        result = self.report(before, after)
        match = result["affected"][0]["after"][0]
        self.assertEqual(match["path"], ["Q", "A", "M"])
        self.assertEqual(match["via_definitions"], [{"declaration": "Z", "path": ["Q", "Z"]}])
        paths = result["changes"][0]["definitions"][0]["after_paths"]
        self.assertEqual(paths[0]["path"], ["Z", "M"])
        self.assertEqual(paths[0]["direction"], "to_anchor")

    def test_upstream_change_does_not_include_other_questions_using_same_model(self):
        before = fixture({"Q": declaration("M"), "Other": declaration("M"), "M": declaration()},
                         [binding()], {"q": question("Q"), "other": question("Other")})
        after = deepcopy(before)
        after[0]["declarations"]["Q"]["value"] = "new"
        result = self.report(before, after)
        self.assertEqual([entry["question"] for entry in result["affected"]], ["q"])

    def test_transitive_model_definition_change_has_two_real_segments(self):
        before = fixture({"Q": declaration("M"), "M": declaration("H"),
                          "H": declaration("D"), "D": declaration()}, [binding()])
        after = deepcopy(before)
        after[0]["declarations"]["D"]["value"] = "new-body-summary"
        result = self.report(before, after)
        self.assertEqual(result["affected"][0]["after"][0]["path"], ["Q", "M"])
        self.assertEqual(result["affected"][0]["after"][0]["definitions"], ["D"])
        self.assertEqual(result["changes"][0]["definitions"][0]["after_paths"][0]["path"], ["M", "H", "D"])

    def test_binding_dependency_change_is_in_scope(self):
        before = fixture({"Q": declaration("B"), "B": declaration("Helper"),
                          "Helper": declaration()}, [binding(models=[])])
        after = deepcopy(before)
        after[0]["declarations"]["Helper"]["value"] = "new"
        result = self.report(before, after)
        self.assertEqual(result["changes"][0]["reasons"], ["binding_dependency_changed"])
        self.assertEqual(result["affected"][0]["after"][0]["definitions"], ["Helper"])

    def test_only_the_changed_model_branch_is_attributed(self):
        before = fixture({"Q": declaration("M2"), "M1": declaration(), "M2": declaration()},
                         [binding(models=["M1", "M2"])])
        after = deepcopy(before)
        after[0]["declarations"]["M1"]["value"] = "new"
        result = self.report(before, after)
        self.assertEqual(result["affected"], [])
        self.assertEqual(result["unmatched_changes"], ["B"])

    def test_cycles_and_shortest_deterministic_path(self):
        before = fixture({"Q": declaration("Z", "A"), "A": declaration("M"),
                          "Z": declaration("M"), "M": declaration("A")}, [binding()])
        after = deepcopy(before)
        after[0]["declarations"]["M"]["value"] = "new"
        result = self.report(before, after)
        self.assertEqual(result["affected"][0]["after"][0]["path"], ["Q", "A", "M"])

    def test_long_chain_uses_no_python_recursion(self):
        graph = {f"D{i}": declaration(f"D{i + 1}") for i in range(1500)}
        graph["D1500"] = declaration()
        before = fixture(graph, [binding(models=["D1500"])], {"q": question("D0")})
        after = deepcopy(before)
        after[1][0]["quotation"] = "改"
        self.assertEqual(len(self.report(before, after)["affected"][0]["after"][0]["path"]), 1501)

    def test_graph_edges_from_two_sides_are_never_combined(self):
        before = fixture({"Q": declaration("X"), "X": declaration(), "M": declaration()}, [binding()])
        after = deepcopy(before)
        after[0]["declarations"]["Q"]["deps"] = []
        after[0]["declarations"]["X"]["deps"] = ["M"]
        after[1][0]["quotation"] = "改"
        result = self.report(before, after)
        self.assertEqual(result["affected"], [])
        self.assertEqual(result["unmatched_changes"], ["B"])

    def test_model_membership_is_not_borrowed_from_the_other_side(self):
        before = fixture({"Q": declaration("M2"), "M1": declaration(), "M2": declaration()},
                         [binding(models=["M1"])])
        after = deepcopy(before)
        after[0]["declarations"]["Q"]["deps"] = ["M1"]
        after[1][0]["models"] = ["M2"]
        result = self.report(before, after)
        self.assertEqual(result["affected"], [])
        self.assertIn("models_changed", result["changes"][0]["reasons"])

    def test_roots_include_primary_other_and_support_without_theorem(self):
        q = question("A", primary={"theorem": "", "support": ["M"]},
                     other=[{"theorem": "B", "support": ["C"]}])
        graph = {name: declaration() for name in ("A", "B", "C", "M")}
        before = fixture(graph, [binding(models=["M", "C"])], {"q": q})
        after = deepcopy(before)
        after[1][0]["quotation"] = "改"
        matches = self.report(before, after)["affected"][0]["after"]
        self.assertEqual({tuple(m["path"]) for m in matches}, {("B",), ("C",), ("M",)})

    def test_new_and_removed_question_ids_keep_their_own_side(self):
        before = standard()
        after = deepcopy(before)
        after[0]["questions"] = {"new-q": question("Q")}
        after[1][0]["quotation"] = "改"
        result = self.report(before, after)
        entries = {item["question"]: item for item in result["affected"]}
        self.assertEqual(entries["q"]["after"], [])
        self.assertEqual(entries["new-q"]["before"], [])

    def test_binding_added_and_removed_do_not_prove_historical_norm_absence(self):
        present = standard()
        absent = (deepcopy(present[0]), [])
        for before, after, kind, side in ((absent, present, "added", "before"),
                                          (present, absent, "removed", "after")):
            with self.subTest(kind=kind):
                result = self.report(before, after)
                change = result["changes"][0]
                self.assertEqual(change["change"], kind)
                self.assertEqual(change["binding_not_observed_sides"], [side])
                self.assertEqual(result["coverage"][side]["binding_evidence"], "not_observed")
                self.assertEqual(result["affected"][0][side], [])
                self.assertFalse(result["coverage_complete"])

    def test_removed_declaration_has_old_evidence_and_unresolved_new_reference(self):
        before = fixture({"Q": declaration("M"), "M": declaration()}, [binding()])
        after = deepcopy(before)
        del after[0]["declarations"]["M"]
        result = self.report(before, after)
        self.assertEqual(result["changes"][0]["definitions"][0]["change"], "removed")
        self.assertEqual(result["affected"][0]["before"][0]["path"], ["Q", "M"])
        self.assertEqual(result["affected"][0]["after"], [])
        self.assertEqual(result["coverage"]["after"]["unresolved"], {"q": ["M"]})

    def test_unrelated_declaration_diff_is_not_repeated(self):
        before = standard()
        before[0]["declarations"]["Other"] = declaration()
        after = deepcopy(before)
        after[0]["declarations"]["Other"]["value"] = "changed"
        self.assertEqual(self.report(before, after)["changes"], [])

    def test_uncompiled_is_unknown_not_empty_or_removed(self):
        before = standard()
        before[0]["declarations"] = None
        after = standard()
        after[1][0]["quotation"] = "改"
        result = self.report(before, after)
        self.assertEqual(result["uncompiled_sides"], ["before"])
        self.assertEqual(result["definition_comparison"], "unavailable")
        self.assertEqual(result["changes"][0]["definitions"], [])
        self.assertIsNone(result["changes"][0]["matched_question_counts"]["before"])
        self.assertIsNone(result["coverage"]["before"]["unmatched_questions"])
        self.assertIsNone(result["coverage"]["before"]["unresolved"])
        self.assertEqual(result["affected"][0]["before"], [])
        self.assertTrue(result["affected"][0]["after"])

    def test_both_uncompiled_keep_unmatched_reading_change(self):
        before = fixture(None, [binding()])
        after = deepcopy(before)
        after[1][0]["readingDetail"]["scopeNote"] = "新范围"
        result = self.report(before, after)
        self.assertEqual(result["assessment"], "incomplete")
        self.assertEqual(result["affected"], [])
        self.assertEqual(result["unmatched_changes"], ["B"])
        self.assertEqual(result["uncompiled_sides"], ["before", "after"])

    def test_compiled_empty_graph_is_unresolved_not_uncompiled(self):
        before = fixture({}, [binding()])
        result = self.report(before, deepcopy(before))
        self.assertEqual(result["uncompiled_sides"], [])
        self.assertEqual(result["coverage"]["before"]["unresolved"], {"q": ["Q"]})
        self.assertEqual(result["coverage"]["before"]["matched_question_count"], 0)
        self.assertEqual(result["assessment"], "incomplete")

    def test_unlinked_unresolved_and_unmatched_questions_are_separate(self):
        before = fixture({"Known": declaration("MissingDep")}, [binding()], {
            "unlinked": question(), "root-missing": question("MissingRoot"),
            "unmatched": question("Known"),
        })
        result = self.report(before, deepcopy(before))
        coverage = result["coverage"]["before"]
        self.assertEqual(coverage["unlinked"], ["unlinked"])
        self.assertEqual(coverage["unresolved"], {"root-missing": ["MissingRoot"], "unmatched": ["MissingDep"]})
        self.assertEqual(coverage["unmatched_questions"], ["root-missing", "unmatched"])

    def test_text_similarity_does_not_create_paths(self):
        before = fixture({"Q": declaration()}, [binding()], {
            "q": {**question("Q"), "law": "fixture_law", "article": 1,
                  "quotation": binding()["quotation"], "text": "B M"},
        })
        after = deepcopy(before)
        after[1][0]["quotation"] = "改"
        result = self.report(before, after)
        self.assertEqual(result["affected"], [])
        self.assertEqual(result["unmatched_changes"], ["B"])

    def test_synthetic_155_234_bindings_27_modules_726_disjoint_questions(self):
        graph = {f"R{i}": declaration() for i in range(726)}
        questions = {f"synthetic-{i:04}": question(f"R{i}") for i in range(726)}
        rows = [binding(f"B{i}", [f"M{i}"], module=f"Module{i % 27}") for i in range(234)]
        before = fixture(graph, deepcopy(rows[:155]), deepcopy(questions))
        after = fixture(deepcopy(graph), deepcopy(rows), deepcopy(questions))
        after[1][0]["readingDetail"]["conclusion"] = "变化仍须保留"
        result = self.report(before, after)
        self.assertEqual(len(result["changes"]), 80)
        self.assertEqual(len(result["unmatched_changes"]), 80)
        self.assertEqual(result["affected"], [])
        self.assertEqual(result["assessment"], "incomplete")
        for side, count in (("before", 155), ("after", 234)):
            coverage = result["coverage"][side]
            self.assertEqual(coverage["binding_count"], count)
            self.assertEqual(coverage["module_count"], 27)
            self.assertEqual(coverage["matched_question_count"], 0)
            self.assertEqual(len(coverage["unmatched_questions"]), 726)
            self.assertEqual(len(coverage["unmatched_bindings"]), count)

    def test_supplemental_binding_changes_do_not_spread_without_question_path(self):
        for deps in ((), ("M",)):
            for changed in ("A", "Support"):
                with self.subTest(question_deps=deps, changed=changed):
                    before = fixture({
                        "Q": declaration(*deps), "A": declaration("M", "Support"),
                        "Support": declaration("M"), "B": declaration("M"),
                        "M": declaration(),
                    }, [binding("A"), binding("B")])
                    after = deepcopy(before)
                    after[0]["declarations"][changed]["value"] = "changed"
                    result = self.report(before, after)
                    self.assertEqual([c["binding"] for c in result["changes"]], ["A"])
                    self.assertEqual(result["unmatched_changes"], ["A"])
                    self.assertEqual(result["affected"], [])
                    change = result["changes"][0]
                    self.assertEqual(change["reasons"], [
                        "binding_definition_changed" if changed == "A"
                        else "binding_dependency_changed"
                    ])
                    definition = change["definitions"][0]
                    self.assertEqual(definition["declaration"], changed)
                    for side in ("before", "after"):
                        paths = definition[side + "_paths"]
                        self.assertEqual(len(paths), 1)
                        self.assertEqual(paths[0]["direction"], "from_anchor")
                        self.assertEqual(paths[0]["anchor"], "A")

    def test_identical_binding_and_model_anchor_is_attributed_once(self):
        for change_kind in ("metadata", "definition"):
            with self.subTest(change_kind=change_kind):
                before = fixture({"Q": declaration("M"), "M": declaration()},
                                 [binding("M", ["M"])])
                after = deepcopy(before)
                if change_kind == "metadata":
                    after[1][0]["quotation"] = "changed"
                else:
                    after[0]["declarations"]["M"]["value"] = "changed"
                result = self.report(before, after)
                self.assertEqual(len(result["changes"]), 1)
                self.assertEqual(len(result["affected"]), 1)
                for side in ("before", "after"):
                    matches = result["affected"][0][side]
                    self.assertEqual(len(matches), 1)
                    self.assertEqual(matches[0]["relation"], "binding_dependency")
                    self.assertEqual(matches[0]["path"], ["Q", "M"])
                    if change_kind == "definition":
                        paths = result["changes"][0]["definitions"][0][side + "_paths"]
                        self.assertEqual(len(paths), 1)
                        self.assertEqual(paths[0]["relation"], "binding_dependency")

    def test_shared_anchor_is_walked_once_per_side_not_per_binding(self):
        before = fixture({"Q": declaration("M"), "M": declaration()},
                         [binding(f"B{i}") for i in range(60)])
        with mock.patch.object(impact, "_walk", wraps=impact._walk) as walk:
            impact.compare(before, deepcopy(before))
        model_starts = [call for call in walk.call_args_list if call.args[1] == ["M"]]
        self.assertEqual(len(model_starts), 2)

    def test_snapshot_head_and_edition_are_context_not_fuzzy_binding_changes(self):
        before = standard()
        after = deepcopy(before)
        after[0]["head"] = "new-head"
        after[0]["edition"] = "new-snapshot-edition"
        result = self.report(before, after)
        self.assertEqual(result["changes"], [])
        self.assertEqual(result["after"]["head"], "new-head")

    def test_duplicate_binding_declarations_are_rejected(self):
        before = standard()
        before[1].append(deepcopy(before[1][0]))
        with self.assertRaisesRegex(ValueError, "duplicate binding declaration"):
            impact.compare(before, standard())

    def test_compare_is_pure_and_order_deterministic(self):
        before = standard()
        after = deepcopy(before)
        after[1][0]["readingDetail"]["conclusion"] = "改"
        saved = deepcopy((before, after))
        first = self.report(before, after)
        self.assertEqual((before, after), saved)
        reordered = deepcopy(after)
        reordered[0]["declarations"] = dict(reversed(list(reordered[0]["declarations"].items())))
        reordered[0]["declarations"]["Q"]["deps"].reverse()
        reordered[1][0]["readingDetail"] = dict(reversed(list(reordered[1][0]["readingDetail"].items())))
        self.assertEqual(impact.canonical(first), impact.canonical(self.report(before, reordered)))
        first["changes"][0]["after"]["readingDetail"]["conclusion"] = "修改报告副本"
        self.assertEqual((before, after), saved)

    def test_cli_uses_real_evidence_envelope_and_rejects_modified_file(self):
        row = dict(id="q", edition="fixture-v1", aliases=[], other=[], theorems=["Q"],
                   evidence=dict(files=[], sources=[["test", "q"]], theorems=["Q"]))
        snapshot = review_impact.snapshot({"edition": "fixture-v1", "groups": [[row]]}, "old")
        snapshot["declarations"] = {
            "Q": declaration("M", type_="a" * 64, value=None),
            "M": declaration(type_="b" * 64, value="c" * 64),
            "B": declaration("M", type_="d" * 64, value="e" * 64),
        }
        before = (snapshot, [binding()])
        after = deepcopy(before)
        after[0]["head"] = "new"
        after[1][0]["readingDetail"]["conclusion"] = "解释乙"
        with tempfile.TemporaryDirectory() as directory:
            paths = [Path(directory) / name for name in ("before.json", "after.json")]
            for path, pair in zip(paths, (before, after)):
                path.write_text(review_bindings.encode(*pair), encoding="utf-8")
            args = list(map(str, paths))
            out, err = io.StringIO(), io.StringIO()
            with redirect_stdout(out), redirect_stderr(err):
                self.assertEqual(impact.main(args), 0)
            self.assertEqual(err.getvalue(), "")
            self.assertEqual(out.getvalue(), impact.canonical(impact.compare(before, after)) + "\n")
            self.assertEqual(json.loads(out.getvalue())["affected"][0]["question"], "q")
            paths[1].write_text(paths[1].read_text(encoding="utf-8").replace("解释乙", "改"), encoding="utf-8")
            out = io.StringIO()
            with redirect_stdout(out), redirect_stderr(err):
                self.assertEqual(impact.main(args), 2)
            self.assertEqual(out.getvalue(), "")
            self.assertIn("checksum", err.getvalue())


if __name__ == "__main__":
    unittest.main()
