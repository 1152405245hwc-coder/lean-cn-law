# Linking SPC/SPP Judicial Interpretations to National Statute Articles

[Scan report & review table](../../reports/judicial_links.md) · [Machine index](../../results/judicial_links/) · [24 priority triage questions](judicial-triage.md) · [Cross-edition article alignments](edition-links.md) · [中文](../judicial-links.md)

Whenever automated screening flags a potential statutory gap or boundary conflict in a national law, the first question any legal reviewer asks is whether the Supreme People's Court (SPC) or Supreme People's Procuratorate (SPP) has already clarified the point in an active judicial interpretation. Scanning 727 SPC/SPP directories and 180 distinct historical directory editions from the pinned upstream mirror, this tool indexes article-level citations to national statutes and checks all 393 retained semantic-audit candidates. It finds same-article leads for 38 of them. The remaining 355 have no such match.

## Look up a candidate or statute

Run the following commands from the repository root. A candidate query prints the statute's edition label, both evidence tiers, and direct links to the pinned mirror files. A statute query accepts a Chinese full title, short title, or national ID (such as `cn_09_003`), returning pinned-tree citations while retaining repeal tags so transitional references are never silently lost:

```sh
python scripts/judicial_links.py --candidate 18e8d539d02d
python scripts/judicial_links.py --law cn_09_003
python scripts/judicial_links.py --check
```

For example, candidate `18e8d539d02d` concerns Article 201 of the *Civil Procedure Law*. Checking [cross-edition alignments](edition-links.md) shows that the historical Article 201 cited in Article 351 of the 2022 *Civil Procedure Interpretation* actually corresponds to Article 205 in the current law. Matching an article number is therefore only the starting point for legal review—never proof on its own that an interpretation resolves the underlying issue.

## How candidates are prioritized for review

Each candidate's `article_keys` records `[base_article, insertion_suffix]` pairs so inserted articles stay distinct from base articles—for instance, candidate `7787f7ed5987` stored only `37` in its numeric array, whereas its headline and verbatim quote identify *Criminal Law* Article 37-1 (`[37, 1]`). The parser follows both enumerated lists and alternatives ("or"). Whenever a candidate's edition date disagrees with the national skeleton, it is flagged `edition_mismatch` and held out of the priority tier pending manual verification.

All 393 retained candidates are sorted into three review buckets:

1. **`direct` (24 priority items)**: Explicit same-article references from interpretations marked active in the mirror whose event date is at least as recent as the statute's edition label. Valid article keys come from the [national skeleton](../../CnLawNational/S/), keeping inserted suffixes separate. Even within this tier, human reviewers must check exact paragraphs, actors, conditions, exceptions, effective status, and interpretive authority—see the [24 priority triage questions](judicial-triage.md) for a curated starting point.
2. **`other` (14 secondary items)**: Same-article matches that predate the current statute edition, have uncertain status, come from historical directory trees, carry explicit old-edition qualifiers, or arise from expanded article ranges. A candidate with links in both tiers is counted in `direct` first.
3. **`no_article_link` (355 items)**: No uniquely locatable same-article citation was detected. Implicit cross-references, multi-sentence citations, informal abbreviations, article splits/mergers, and renumbering can all escape surface matching; absence of a match neither rules out interpretive guidance nor proves a statutory defect.

## Conservative edge rules and reproduction

Two document families use intentionally conservative rules to avoid false links:

- **Undeclared short titles**: Two labor-dispute interpretations cite the full title of the *Labor Dispute Mediation and Arbitration Law* in their prefaces, then refer to "调解仲裁法" before article numbers in 14 body passages without defining the abbreviation. Those 14 passages are left for manual inspection rather than being linked automatically to either that statute or the *Arbitration Law*.
- **Criminal offence-name tables**: Supplements 1 through 7 on criminal offence names contain two-column tables headed "刑法条文" and "罪名" in their prefaces. Only when both the directory path and both column headers match does the scanner extract *Criminal Law* article numbers from row starts and Markdown headings (retaining insertion suffixes and skipping parenthesized amendment numbers). The 127 recovered entries are tagged `offence_table` and placed exclusively in secondary review; Supplement 8 cites articles directly in prose and follows standard extraction.

To run the full check against the pinned Git mirror (a `--no-checkout` clone works without touching any working tree), execute the commands below. Replace `--check` with `--write` after modifying the extractor:

```sh
git clone --no-checkout https://github.com/lexifina/china-law.git /path/to/china-law
python scripts/judicial_links.py --mirror /path/to/china-law --check
python -m unittest discover -s scripts/tests -p test_judicial_links.py
```

### Artifact schema

- `sources.jsonl`: Deduplicated by repository path and Git tree object, scanning every commit that modified a judicial-interpretation directory (preserving both the pinned tree and distinct historical trees; deleted directories produce no text and repeal-only notices are counted separately). Event dates come from the mirror's `In-force` field, tip-level corrections inherit the latest non-correction label, and conflicting dates route to review (cutoff label `2026-12-12`). Always verify active status and partial repeals against official gazettes.
- `citations.jsonl`: Scans articles, full texts, prefaces, and attachments (skipping `README`, tables of contents, and ordinary Markdown headings, with offence tables handled as above), recognizing bracketed titles and selected contextual bare titles followed by same-line article numbers. Lists are split, unambiguous ranges are expanded in skeleton order, paragraphs/items remain in the verbatim quote, and entries are deduplicated by source, file, line, quote, and target. `target_exists` checks numbering only; `retired_title` flags titles in the repository's repeal register (including transitional or historical citations).
- `candidates.jsonl`: Covers all [393 retained candidates](../../reports/national_300_semantic_audit/survived_candidates.jsonl). Entries in `direct` and `other` are zero-based indices into `citations.jsonl`; each citation's `source` is a zero-based index into `sources.jsonl`; source text line numbers start at 1.
- Offline `--check` replays retained quotes, article keys, candidate tiers, SHA-256 digests, and the Markdown report; use `--mirror` to re-verify source completeness and exact file positions. This index supports candidate triage and downstream draft-impact lookups, while interpretive authority and substantive doctrine require independent legal review.
