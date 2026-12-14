"""Review point records validate independently of the whole-question exchange."""
from contextlib import redirect_stderr, redirect_stdout
from copy import deepcopy
from io import StringIO
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import review_points as rp


class ReviewPointsTests(unittest.TestCase):
    def setUp(self):
        self.question = dict(id="test", key="v1", edition="e1", dep="demo", title="Example",
                             quote="甲😀乙甲", aliases=["alias"], headline="范围")
        self.data = dict(edition="e1", groups=[[self.question], [], [], []])
        self.point = dict(id="scope", prompt="审查适用范围",
                          anchors=[dict(field="quote", start=2, quote="乙甲")])
        self.other = dict(id="effect", prompt="审查效果",
                          anchors=[dict(field="headline", start=0, quote="范围")])
        self.binding = dict(id="test", key="v1", edition="e1", demo=False)
        self.manifest = dict(self.binding, schema=rp.POINTS_SCHEMA, points=[self.point, self.other])
        self.human = dict(self.binding, schema=rp.RECORD_SCHEMA, point_id="scope",
                          point_key=rp.point_key(self.point), actor="reviewer", kind="human",
                          round=1, revision=1, assessment="yes", reason="见原文", sources=["第一条"])
        self.model = dict(self.human, kind="model", model="model-a", snapshot=None, prompt_version="p1")

    def validate(self, *records, **kwargs):
        return rp.validate(self.data, self.manifest, map(json.dumps, records), **kwargs)

    def test_interleaved_revisions_and_partial_point_coverage(self):
        summary = self.validate(self.human, self.model, dict(self.human, revision=2),
                                dict(self.human, round=2), dict(self.human, actor="another"),
                                dict(self.model, revision=2, snapshot="2026-01-01"))
        self.assertEqual(summary, dict(id="test", demo=False, points=2, covered=1,
                                       model=2, human=4, chains=4))
        second = dict(self.human, point_id=self.other["id"], point_key=rp.point_key(self.other),
                      assessment="unknown", sources=[])
        self.assertEqual(self.validate(self.human, second)["covered"], 2)

    def test_point_key_covers_all_point_fields(self):
        self.assertEqual(len(rp.point_key(self.point)), 64)
        self.assertEqual(rp.point_key(self.point), rp.point_key(dict(reversed(list(self.point.items())))))
        for change in (dict(id="changed"), dict(prompt="其他"), dict(anchors=self.other["anchors"])):
            self.assertNotEqual(rp.point_key(self.point), rp.point_key(dict(self.point, **change)))

    def test_unicode_anchor_requires_exact_code_point_slice(self):
        for change in (dict(start=3), dict(start=True), dict(start=-1), dict(start=2.0),
                       dict(quote="乙"), dict(quote="乙甲 "), dict(quote=""), dict(quote=" "),
                       dict(field="title"), dict(field="example"), dict(field=[])):
            with self.subTest(change=change):
                manifest = deepcopy(self.manifest)
                manifest["points"][0]["anchors"][0].update(change)
                # The shorter exact quote is a different point version.
                with self.assertRaises(ValueError):
                    rp.validate(self.data, manifest, [json.dumps(self.human)])

    def test_pair_anchors_preserve_each_side_in_the_point_key(self):
        self.question["sides"] = [{"quote": "甲😀乙"}, {"quote": "甲😀乙"}]
        left, right = (dict(field=f"sides[{i}].quote", start=2, quote="乙") for i in range(2))
        point = dict(self.point, anchors=[left])
        self.manifest["points"][0] = point
        record = dict(self.human, point_key=rp.point_key(point), assessment="separate")
        self.assertEqual(self.validate(record)["covered"], 1)
        with self.assertRaisesRegex(ValueError, "invalid assessment"):
            self.validate(dict(record, assessment="yes"))

        point["anchors"] = [right]
        with self.assertRaisesRegex(ValueError, "point id and point key"):
            self.validate(record)
        right_key = rp.point_key(point)
        self.assertNotEqual(right_key, record["point_key"])
        self.assertEqual(self.validate(dict(record, point_key=right_key))["covered"], 1)

        point["anchors"] = [left, right]
        self.assertEqual(self.validate(dict(record, point_key=rp.point_key(point)))["covered"], 1)

    def test_pair_anchors_check_side_presence_and_exact_text(self):
        self.question["sides"] = [{"quote": "甲😀乙"}, {"quote": "乙甲😀"}]
        anchor = dict(field="sides[1].quote", start=0, quote="乙")
        self.point["anchors"] = [anchor]
        record = dict(self.human, point_key=rp.point_key(self.point), assessment="exception")
        self.validate(record)

        anchor["start"] = 2
        with self.assertRaisesRegex(ValueError, "anchor does not match"):
            self.validate(record)
        anchor["start"] = 0

        for field in ("sides[-1].quote", "sides[2].quote", "sides[01].quote", "sides[0].label",
                      "sides.0.quote", "other[0].quote"):
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "invalid anchor field"):
                anchor["field"] = field
                self.validate(record)
        anchor["field"] = "sides[1].quote"

        self.question["sides"].pop()
        with self.assertRaisesRegex(ValueError, "anchor side is unavailable"):
            self.validate(record)
        del self.question["sides"]
        with self.assertRaisesRegex(ValueError, "anchor side is unavailable"):
            self.validate(record)

    def test_incomplete_or_duplicate_points_and_anchors(self):
        anchor = self.point["anchors"][0]
        for points in ([], [self.point, self.point], [dict(self.point, anchors=[])],
                       [dict(self.point, anchors=[anchor, anchor])], [dict(self.point, prompt=" ")],
                       [dict(self.point, id="含空格")], [dict(self.point, id="q" * 65)],
                       [dict(self.point, extra=True)]):
            with self.subTest(points=points), self.assertRaises(ValueError):
                rp.validate(self.data, dict(self.manifest, points=points), [json.dumps(self.human)])

    def test_question_must_be_current_available_and_canonical(self):
        for change in (dict(id="alias"), dict(key="stale"), dict(edition="old"), dict(demo=0),
                       dict(points="wrong"), dict(schema="other"), dict(extra=True)):
            with self.subTest(change=change), self.assertRaises(ValueError):
                rp.validate(self.data, dict(self.manifest, **change), [json.dumps(self.human)])
        self.data["groups"][1].append(self.question.copy())
        with self.assertRaisesRegex(ValueError, "ambiguous"):
            self.validate(self.human)
        self.data["groups"][1].clear()
        self.question["status"] = "confirmed"
        with self.assertRaisesRegex(ValueError, "unavailable"):
            self.validate(self.human)

    def test_reject_stale_cross_point_records_and_invalid_values(self):
        for change in (dict(point_id="effect"), dict(point_key="wrong"), dict(point_id=[]),
                       dict(key="old"), dict(edition="old"), dict(id="alias"), dict(demo=True), dict(demo=0),
                       dict(schema="other"), dict(assessment="conflict"), dict(assessment=[]),
                       dict(reason=" "), dict(reason="\ud800"), dict(sources="\u4e00"),
                       dict(sources=[1]), dict(sources=[" "]), dict(sources=[]), dict(sources=["\ud800"]),
                       dict(actor="a b"), dict(kind={}), dict(round=0), dict(round=True), dict(round=1.0),
                       dict(revision=True), dict(finished=True)):
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, "records line 1"):
                self.validate(dict(self.human, **change))
        self.question["sides"] = [{"quote": "甲"}, {"quote": "乙"}]
        with self.assertRaisesRegex(ValueError, "invalid assessment"):
            self.validate(self.human)
        self.validate(dict(self.human, assessment="conflict"))

    def test_revision_must_start_at_one_and_be_contiguous(self):
        for records in ((dict(self.human, revision=2),), (self.human, self.human),
                        (self.human, dict(self.human, revision=3)),
                        (self.human, dict(self.human, actor="another", revision=2)),
                        (self.human, dict(self.human, round=2, revision=2)),
                        (self.human, dict(self.model, revision=2))):
            with self.subTest(records=records), self.assertRaisesRegex(ValueError, "expected revision"):
                self.validate(*records)

    def test_model_metadata_is_required_and_human_metadata_is_rejected(self):
        for field in rp.MODEL_FIELDS:
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "record fields"):
                self.validate({key: value for key, value in self.model.items() if key != field})
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "record fields"):
                self.validate(dict(self.human, **{field: "metadata"}))
        for change in (dict(model=" "), dict(snapshot=1), dict(snapshot=" "), dict(snapshot="\ud800"),
                       dict(prompt_version=None)):
            with self.subTest(change=change), self.assertRaises(ValueError):
                self.validate(dict(self.model, **change))

    def test_strict_json_rejects_empty_lines_duplicates_and_nonstandard_constants(self):
        with self.assertRaisesRegex(ValueError, "empty"):
            self.validate()
        for line in ("", " ", "[]", "null", "{", '{"item":{"id":"a","id":"b"}}', '{"value":NaN}', "[" * 2000 + "]" * 2000):
            with self.subTest(line=line), self.assertRaisesRegex(ValueError, "records line 2"):
                rp.validate(self.data, self.manifest, [json.dumps(self.human), line])

    def test_cli_validates_demo_only_when_enabled_and_creates_no_files(self):
        with tempfile.TemporaryDirectory() as folder, patch.object(rp.build_review, "collect", return_value=self.data):
            points, records = (Path(folder) / name for name in ("points.json", "records.jsonl"))
            manifest = dict(self.manifest, demo=True)
            record = dict(self.human, demo=True)
            points.write_text(json.dumps(manifest), encoding="utf-8")
            records.write_text(json.dumps(record) + "\n", encoding="utf-8")
            args = [str(points), str(records)]

            with redirect_stderr(StringIO()) as errors, self.assertRaises(SystemExit) as exc:
                rp.main(args)
            self.assertEqual(exc.exception.code, 2)
            self.assertIn("demo requires --allow-demo", errors.getvalue())
            with redirect_stdout(StringIO()) as output:
                rp.main([str(points), "--allow-demo", str(records)])
            self.assertIn("(demo) | 1/2 points with records", output.getvalue())

            records.write_text(json.dumps(record) + "\n" + json.dumps(self.model) + "\n", encoding="utf-8")
            with redirect_stderr(StringIO()) as errors, self.assertRaises(SystemExit):
                rp.main([*args, "--allow-demo"])
            self.assertIn("records line 2", errors.getvalue())

            points.write_text('{"points":[{"prompt":"a","prompt":"b"}]}', encoding="utf-8")
            with redirect_stderr(StringIO()) as errors, self.assertRaises(SystemExit):
                rp.main([*args, "--allow-demo"])
            self.assertIn("point list: duplicate JSON field", errors.getvalue())
            self.assertCountEqual(Path(folder).iterdir(), [points, records])


    def test_cli_lists_current_point_keys_without_records(self):
        with tempfile.TemporaryDirectory() as folder, patch.object(rp.build_review, "collect", return_value=self.data):
            points = Path(folder) / "points.json"
            args = [str(points), "--list-keys"]
            expected = {point["id"]: rp.point_key(point) for point in self.manifest["points"]}
            for demo in (False, True):
                points.write_text(json.dumps(dict(self.manifest, demo=demo)), encoding="utf-8")
                with redirect_stdout(StringIO()) as output:
                    rp.main([*args, "--allow-demo"] if demo else args)
                self.assertEqual(json.loads(output.getvalue()), expected)

            for invalid_args, message in (
                (args, "demo requires --allow-demo"),
                ([*args, str(Path(folder) / "records.jsonl")], "does not accept a records path"),
                ([str(points)], "records path is required"),
            ):
                with redirect_stderr(StringIO()) as errors, self.assertRaises(SystemExit) as exc:
                    rp.main(invalid_args)
                self.assertEqual(exc.exception.code, 2)
                self.assertIn(message, errors.getvalue())

            for manifest, message in (
                (dict(self.manifest, key="stale"), "stale question version"),
                (dict(self.manifest, points=[dict(self.point, anchors=[])]), "expected at least one anchor"),
            ):
                points.write_text(json.dumps(manifest), encoding="utf-8")
                with redirect_stdout(StringIO()) as output, redirect_stderr(StringIO()) as errors:
                    with self.assertRaises(SystemExit):
                        rp.main(args)
                self.assertEqual(output.getvalue(), "")
                self.assertIn(message, errors.getvalue())
            self.assertEqual(list(Path(folder).iterdir()), [points])


if __name__ == "__main__":
    unittest.main()
