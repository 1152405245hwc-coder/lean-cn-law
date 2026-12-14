# Checking individual review points offline

[中文说明](../../review/README.md) · [Point list](../../../scripts/tests/fixtures/review_points/points.json) · [Records](../../../scripts/tests/fixtures/review_points/records.jsonl)

A single question may cover several propositions. The Article 97 demo asks whether a month-based model identifies an exact date and whether a deadline for signing a contract determines when double wages start. The reviewer can address either point independently. All judgments in this example are simulated.

From the repository root, validate the example and list the keys used to prepare records.

```sh
python scripts/review_points.py scripts/tests/fixtures/review_points/points.json scripts/tests/fixtures/review_points/records.jsonl --allow-demo
python scripts/review_points.py scripts/tests/fixtures/review_points/points.json --list-keys --allow-demo
```

Both points have records. Three model entries and two human entries form four revision chains. Only one point has human input, revised once. The validator reports coverage and revision counts. It does not vote, publish, or change the ledger. The existing five-field whole-question exchange and pilot page remain separate.

## Prepare a point list

The issuer copies `id`, `key` and `edition` from one currently available question exported by `review_exchange.py`. Use `review-points/1` with `demo` set to `false` for research. The recipient should keep a trusted copy of this list. Each point has a unique `id`, a `prompt` that works with the original question's answer choices and at least one entry in `anchors`.

- Select a top-level question field (`quote`, `headline`, `example`, `summary` or `objection`). Copy the exact excerpt into the anchor’s `quote` and set `start` to its zero-based Unicode code point offset in that field. In a browser, use `Array.from(text)` to count code points. For a pair, use `sides[0].quote` or `sides[1].quote` for the first or second quotation. Count offsets from the start of each quotation and identify the side even when the words match. Matching an excerpt establishes its location in the question only. Check statutory text and authority separately.
- Use `--list-keys` with your own point list to obtain the `point_key` for each ID. Each key is the full SHA-256 digest of the UTF-8 bytes of `build_review.canonical(point)`. A change to a prompt or selection requires a new review of that point. Export the question again if its version changes. Never relabel old records with new keys. If the question is no longer available, reproduce the demo at the original commit.

## Check the records

Use UTF-8 JSONL with one `review-point-record/1` object per line. Copy the four binding fields (`id`, `key`, `edition`, `demo`) and supply `point_id` and `point_key`. Point IDs and actor aliases use 1–64 ASCII letters, digits, dots, underscores or hyphens, starting with a letter or digit.

- Set `kind` to `human` or `model`. Only model records include `model`, `snapshot` (use `null` if unknown) and `prompt_version`. Identities and model metadata are self-reported. A digest cannot establish authorship, independence or truth.
- Use an `assessment` from the parent question's `choices` for the individual proposition. Give a public explanation or describe missing evidence in `reason`. List references in `sources`. If none are available, use `unknown` with an empty list. Keep private case details, credentials and private reasoning out of the files.
- Each point, `kind`, `actor` and positive integer `round` identifies a separate chain. Append every `revision` in sequence starting at 1. Chains can be interleaved.

Omit `--allow-demo` for research. Even with this flag, both files must agree on demo status. Stale versions, mismatched text, duplicate revisions and gaps cause a nonzero exit. Check the indicated point or record before retrying.
