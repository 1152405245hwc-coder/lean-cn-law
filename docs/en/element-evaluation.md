# Evaluating legal elements from compiled Lean values

[中文](../element-evaluation.md) · [Results](../../reports/element_evaluation.md) · [Sampling and labels](element-reference.md) · [Differences](../../results/element_evaluation/differences.jsonl)

## Reading the results

Lean exports the compiled `items` of all 300 statutes. For each paragraph it emits modality, actor, conditions, exceptions, time, amounts and ratios, and the quotation. The evaluator reconciles the statute set, paragraphs, rules and counts by modality with the coverage report. With a mirror it also checks every one of the 48,546 quotations against its source paragraph, including list items and ignoring whitespace. This check establishes text provenance.

The [independent reference](element-reference.md) takes one paragraph from each of 1,800 distinct articles. A targeted supplement has 130 paragraphs across nine departments. We score the two sets separately. Each paragraph contributes a set of distinct whitespace-stripped values per field across its rules. We pool matches, extra values and missing values to compute precision, recall and F1. Omitted labels abstain. Missing predictions count as empty sets. Fragment recall allows a reference to occur inside a longer prediction, excluding partial matches within runs of digits. Presence compares only whether a field has a value in a paragraph. [Statistics](../../results/element_evaluation/summary.json) include department counts and both input hashes.

In the core set, 840 of the 854 paragraphs with a reference condition also had a predicted condition. Only 116 of 1,102 reference conditions matched verbatim. Check the source first. For [Civil Code Article 1083](https://www.dg.gov.cn/zmt/zwgk/zdly/mzxx/content/post_4073040.html), the reference captures the timing after divorce but misses the parties’ mutual willingness to resume the marriage. Either side may be incomplete, and span boundaries can differ. The actor field has only positive labels. These six fields leave out `what`, `scope`, `refs` and the pairing of elements within rules. The scores cannot establish nationwide semantic accuracy.

## Reproduction and independent review

From the repository root use the pinned Lean toolchain and the local [mirror version](element-reference.md).

```sh
lake build CnLawNational
python scripts/element_reference.py --mirror /path/to/china-law --check
python scripts/evaluate_elements.py --mirror /path/to/china-law --check
```

`verify_national.py` runs the offline check after the kernel audit. Substitute `--write` for `--check` to regenerate the outputs. Freeze any new reference before examining predictions.

```sh
python scripts/evaluate_elements.py --blind > blank.jsonl
python scripts/evaluate_elements.py --reviewed adjudicated.jsonl > reviewed.json
```

The first command exports the 1,800 core texts, locators, dates and blank fields. Reviewers can label the forms independently and adjudicate disagreements. Preserve the original text and locators. Give each row a traceable `review_id` and replace all six nulls with arrays of strings following the [label definitions](element-reference.md). Use `[]` for confirmed absence and keep unresolved fields null until adjudication. Scoring requires one complete row per paragraph and rejects missing or duplicate positions, text or date changes, incomplete labels and invalid modalities. External results go to stdout only. Maintainers verify reviewer independence and the provenance of adjudications.
