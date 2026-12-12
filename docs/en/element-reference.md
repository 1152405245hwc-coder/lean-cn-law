# M3.3 paragraph-level reference set

[中文](../element-reference.md) · [Texts and labels](../../results/element_reference/source.jsonl) · [Generator](../../scripts/element_reference.py) · [Offline tests](../../scripts/tests/test_element_reference.py)

The main sample covers one paragraph from each of 1,800 distinct articles across 15 laws. The Layer 3 corpus supplies source texts and locations. **The six semantic fields are independent AI and rule annotations. Legal experts have yet to validate them paragraph by paragraph.** Sampling and annotation used source texts, catalogs, structural anchors and the kernel enumeration. The annotator had no access to the predictions under evaluation.

## Sampling and editions

1. Check local file digests against the [corpus manifest](../../corpus/manifest.json). Check the mirror inventory and statute digests against the [national skeleton index](../../reports/national_300_skeleton_index.json) dated 2026-12-12, pinned to [this lexifina/china-law revision](https://github.com/lexifina/china-law/tree/8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f).
2. Match titles after removing book or excerpt qualifiers, effective dates, article numbers and paragraph positions. Require identical parsed texts and exclude paragraphs with enumerated items and unnumbered bodies. This yields 3,733 paragraphs in 2,482 articles. The offline tests also check every main-sample paragraph against an in-force entry in `CnLaw/Generated`. The match establishes provenance and location. The extent of formalized semantics varies.
3. Before annotation, hash the UTF-8 string `element-v1/{law_id}/{article}/{para}` using SHA-256. Keep the paragraph with the lowest digest per article. Rank articles by the same formula with paragraph number 0. Reserve each law's first article in that ranking, then fill the remaining slots in global order. The resulting `core` sample includes 892 Civil Code articles.
4. The `supplement` contains 130 paragraphs outside the main sampling frame, spanning all nine departments. In each department, take up to three distinct articles each for monetary or proportional language, time limits, provisos, conditions and general text, in that order. The sampling cues use text patterns, digest ranking and a final Chinese period. The Constitution supplies 10 rows and each other department supplies 15. Score this targeted sample separately.

## Field definitions

Each row identifies a unique `(law_id, article, para)`. Inserted articles use forms such as `17-1`. Paragraphs start at 1. The mirror citation uses `title`, `effective_date`, `mirror_path` and `line`. Core rows add `corpus_id`, `corpus_path` and `corpus_line`. The `text` value preserves the parsed paragraph. Each `fields` value is a deduplicated array. All values except modalities are contiguous source spans. **An empty array records absence under the field definition. Omitted keys indicate abstention and are excluded from scoring.**

| Field | Scope | Core labeled / positive | Supplement labeled / positive |
|---|---|---:|---:|
| `who` | Explicit actors matched by role and predicate, including actors in conditions. Joint actors retain their original wording. | 968 / 968 | 36 / 36 |
| `kind` | One or more [kernel NKind](../../CnLaw/Kernel/Norm.lean) modalities | 1,800 / 1,800 | 130 / 130 |
| `cond` | Preconditions or triggering events, retaining grammatical endings such as 的 and 时 | 1,068 / 854 | 69 / 62 |
| `exc` | Provisos, exclusions and reservations for special provisions, including introductory words where recognized | 1,785 / 222 | 126 / 28 |
| `when` | Explicit quantified limits, periods and sentences, including recognized starting points and boundaries | 1,302 / 102 | 109 / 32 |
| `amt` | Monetary amounts, multiples, fractions and proportions including voting shares, with each range kept together | 1,790 / 48 | 130 / 31 |

The generator marks rule-derived modalities with `kind_origin=rule`. For 482 core paragraphs and 37 supplemental paragraphs without decisive markers, an AI annotator read each source and recorded its modalities in `READINGS`. These rows carry `kind_origin=ai_source_reading`. The generator checks the combined digest of those texts. The other five fields use rules throughout. Comparison uses paragraph-level sets. It does not infer actors from adjacent paragraphs or pair elements across individual rules.

The actor field has no labeled negatives. Negatives dominate the amount and time fields. Rules may miss implicit actors, nested clauses, nonnumeric time limits and ambiguous expressions. Some contrasts may be classified as exceptions. Span boundaries also affect exact matching. Report both labeled and positive counts and inspect disagreements against the source. Neither split estimates accuracy across all national paragraphs.

## Reproduction

Run from the repository root with the local path to the pinned mirror.

```sh
python scripts/element_reference.py --mirror /path/to/china-law --check
python -m unittest scripts.tests.test_element_reference
```

Omit `--check` to regenerate the JSONL. The offline tests check local texts, skeleton anchors, annotations and boundary cases without a mirror. Version any change to the annotation policy and review the sources independently before comparing with predictions.
