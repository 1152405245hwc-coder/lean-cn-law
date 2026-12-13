# Cross-Edition Article Alignment for Judicial Interpretations

[Alignment report](../../reports/edition_links.md) · [Machine alignments](../../results/edition_links/alignments.jsonl) · [Citation index](judicial-links.md) · [Draft pre-flight](draft-stress.md) · [中文](../edition-links.md)

When a national statute is amended and its articles are renumbered, earlier judicial interpretations often continue printing the pre-amendment article numbers. Matching solely on printed numbers can attach an interpretation to an unrelated article in the current law. This tool looks up the historical statute text in force on the interpretation's edition date and searches for a unique verbatim match in the current pinned statute, keeping printed numbers and suggested modern locations clearly separated for reviewers.

## Why historical text matching matters

Consider [Article 351 of the 2022 *Civil Procedure Interpretation*](https://ipc.court.gov.cn/zh-cn/news/view-6228.html), which governs judicial confirmation of mediation agreements and cites Article 201 of the *Civil Procedure Law*. Comparing [Item 15 of the 2021 amending decision](https://nx.jcy.gov.cn/hyxy/ajjj/202112/t20211227_606906.html) with the [2023 amended text](https://ipc.court.gov.cn/zh-cn/news/view-6231.html) shows that the historical Article 201 corresponds verbatim to current Article 205, whereas current Article 201 now addresses civil capacity proceedings. Relying on raw article numbers alone would pair that interpretation with the wrong legal issue.

The [alignment report](../../reports/edition_links.md) tracks changes per citation location: a candidate keeps a match ("retained") if it includes both the old and new numbers, drops a spurious number match ("removed") if it covers only the old number, and gains a verbatim match ("added") if it covers only the new number. Original citations and candidate records remain intact, and downstream draft tools display printed numbers alongside suggested text locations.

## Method and conservative safeguards

1. **Select predated explicit references**: Take explicit references from the pinned tree marked active in the mirror whose event date predates the current statute edition label. Other trees, title-only mentions, table entries, and range-expanded citations stay in the base citation index. Note that an individual sentence in an interpretation may predate the document's latest revision date.
2. **Reconstruct historical validity windows**: Use full-text backfills with explicit start and end dates; for pinyin-named directories predating the [repository layout migration](https://github.com/lexifina/china-law/commit/2b03041460d20bbafdfcc1c49c8e31916047fcc1), pair the path map with consecutive ordinary `In-force` events so each window runs through the day before the next event. Only a uniquely determined narrowest window is accepted, and Git commit timestamps are never treated as effective dates. Recorded files reflect the listed commits; later errata, transition rules, partial repeals, and applicability across editions still require human review.
3. **Exact SHA-256 text fingerprinting**: Preserve insertion suffixes (such as `-1`), strip article headings and whitespace while keeping punctuation intact, and skip deletion placeholders or texts shorter than eight characters. A location is suggested only when a unique SHA-256 match exists within the current pinned edition of the same statute; ambiguous matches, altered texts, and missing historical windows are reported separately. Even verbatim identity supplies only a review signpost, not a doctrinal conclusion.
4. **Index layout**: Each JSONL group is keyed by statute, historical window, and original article number, with `citations` holding zero-based indices into [citations.jsonl](../../results/judicial_links/citations.jsonl). Rows with historical commits let you inspect the historical text at `commit:old_path/old_file` and the matched current text via `new_file` in the national skeleton's pinned directory.

## Reproduce

Run these commands from the repository root using the [full upstream mirror history](judicial-links.md). Whenever citation extraction changes, regenerate base citations first, then edition alignments and downstream draft outputs:

```sh
python scripts/judicial_links.py --mirror /path/to/china-law --check
python scripts/edition_links.py --mirror /path/to/china-law --check
python scripts/edition_links.py --check
```

The final command verifies internal consistency offline; replace `--check` with `--write` in the first two commands to regenerate committed artifacts.
