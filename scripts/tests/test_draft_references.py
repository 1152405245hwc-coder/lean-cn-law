"""Offline integrity checks for the law and administrative regulation citation scan."""

from collections import Counter
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import draft_references as ref


class ReverseIndexTests(unittest.TestCase):
    def test_replay(self):
        rows = [json.loads(line) for line in ref.OUT.read_bytes().splitlines()]
        payload, summary = ref.serialize(rows)
        self.assertEqual(payload, ref.OUT.read_bytes())
        self.assertEqual(summary, ref.SUMMARY.read_bytes())
        self.assertEqual(Counter(r["basis"] for r in rows), {"article": 885, "range": 4, "title": 2248})
        self.assertEqual(json.loads(summary)["source_catalog"], {"law": 300, "regulation": 584})
        self.assertEqual(json.loads(summary)["outside_catalog"], 1006)
        self.assertEqual(json.loads(summary)["heading_only"], ["法律/海上交通安全法/第113条.md"])
        rows[0]["target_in_catalog"] = not rows[0]["target_in_catalog"]
        with self.assertRaises(ValueError):
            ref.serialize(rows)

    def test_aliases_and_known_external_mentions(self):
        rows = ref.incoming("《中华人民共和国劳动合同法》")
        self.assertEqual(rows, ref.incoming("劳动合同法"))
        self.assertTrue(rows)
        self.assertTrue(all(r["target_in_catalog"] and ref.PINNED_COMMIT in r["source_url"] for r in rows))
        self.assertTrue(any(not r["target_in_catalog"] for r in ref.incoming("人民日报")))
        self.assertTrue(any(r["target_article"] == "7" and "第二章第七条" in r["excerpt"]
                            for r in ref.incoming("中国人民解放军军官军衔条例")))

    def test_article_identity_and_intervening_insertions(self):
        self.assertEqual(ref.article_id("第一〇二条之一"), "102-1")
        source = "第三编第二章第一节第一条第三款第（一）项以及第二条至第四条"
        self.assertEqual(list(ref.locators(source, 0, ["1", "2", "2-1", "3", "4"])),
                         [("1", "article"), ("2", "article"), ("2-1", "range"), ("3", "range"), ("4", "article")])
        self.assertEqual(list(ref.locators("第七条—第八条", 0)),
                         [("7", "article"), (None, "unresolved_range"), ("8", "article")])
