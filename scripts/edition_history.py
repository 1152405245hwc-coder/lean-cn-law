"""Build edition windows and provision-to-provision changes from the checked corpus."""

import json
import re

from dated_references import day_key, END_REASON_BY_EVENT
from parsers import article_parts, child_paths


def lean_string(value):
    return json.dumps(value, ensure_ascii=False)


def lean_list(values):
    return "[" + ", ".join(values) + "]"


def _checked_history_rows(editions, archived, articles, events):
    meta = {entry["id"]: entry for entry in editions}
    if len(meta) != len(editions):
        raise ValueError("Corpus and historical edition IDs must be unique")
    starts = {key: day_key(entry["effective_date"]) for key, entry in meta.items()}
    inventory = {
        (corpus, *article_parts(a.article_no)): a
        for corpus, rows in articles.items() for a in rows
    }

    def render_position(position, allowed, location):
        if not isinstance(position, list) or len(position) != 4:
            raise ValueError(f"Invalid provision position in {location}: {position}")
        ident, base, suffix, path = position
        if not isinstance(ident, str) or not ident:
            raise ValueError(f"Invalid edition ID in {location}: {ident}")
        # Unnumbered bodies use (0, 0). Check types before Python equates False and 0.
        if (type(base) is not int or base < 0 or type(suffix) is not int or suffix < 0
                or (base == 0 and suffix != 0)):
            raise ValueError(f"Invalid article number in {location}: {position}")
        if not isinstance(path, list) or any(type(n) is not int or n <= 0 for n in path):
            raise ValueError(f"Invalid path in {location}: {path}")
        article = inventory.get((ident, base, suffix))
        if ident not in allowed or not article:
            raise ValueError(f"Unknown edition or article in {location}: {position}")
        paths = [[], *([p.para_no] for p in article.paragraphs), *child_paths(article)]
        if path not in paths:
            raise ValueError(f"Unknown path in {location}: {position}")
        return (f"⟨{lean_string(ident)}, {lean_string(meta[ident]['sha256'])}, "
                f"⟨{base}, {suffix}⟩, {path}⟩")

    def render_change_side(positions, allowed, event_id, change_index, side):
        location = f"{event_id} at changes[{change_index}].{side}"
        if not isinstance(positions, list):
            raise ValueError(f"Invalid provision positions in {location}: {positions}")
        seen = {}
        rendered = []
        for position_index, position in enumerate(positions):
            rendered.append(render_position(position, allowed, f"{location}[{position_index}]"))
            ident, base, suffix, path = position
            key = (ident, base, suffix, tuple(path))
            if key in seen:
                raise ValueError(
                    f"Duplicate provision position in {event_id} at "
                    f"changes[{change_index}].{side}[{position_index}] "
                    f"(already at {side}[{seen[key]}]): {position}"
                )
            seen[key] = position_index
        return list(seen), lean_list(rendered)

    old_ends = {}
    # Current editions already have a recorded commencement date, even when
    # their legislative history has not been ingested. Archived editions still
    # need an explicit event; do not guess an open-ended historical interval.
    archived_ids = {entry["id"] for entry in archived}
    histories = set(meta) - archived_ids
    seen_events = set()
    introduced = set()
    event_rows = []
    for event in events:
        ident = event["event_id"]
        kind = event["kind"]
        decided, effective = day_key(event["decided"]), day_key(event["effective"])
        old, new = event["old_editions"], event["new_editions"]
        sources = event.get("source_editions", [])
        if not isinstance(sources, list) or not all(isinstance(key, str) for key in sources):
            raise ValueError(f"Invalid source edition sets for {ident}")
        if (ident in seen_events or kind not in {"enactment", "amendment", "codification", "repeal", "expiry"}
                or decided > effective or not (old or new) or set(old) & set(new)):
            raise ValueError(f"Invalid legislative event {ident}")
        seen_events.add(ident)
        if ((kind == "amendment" and not (old and new)) or (kind == "enactment" and old)
                or (kind == "codification" and not ((old or sources) and new))
                or (kind != "codification" and sources)
                or set(sources) & (set(old) | set(new)) or len(set(sources)) != len(sources)
                or (kind in {"expiry", "repeal"} and new)
                or len(set(old)) != len(old) or len(set(new)) != len(new)):
            raise ValueError(f"Invalid old and new edition sets for {ident}")
        if any(key not in meta for key in old + new + sources):
            raise ValueError(f"Missing edition metadata for {ident}")
        if any(starts[key] > effective for key in sources):
            raise ValueError(f"Source edition not yet in force at {ident}")
        if any(starts[key] != effective for key in new):
            raise ValueError(f"New edition effective date disagrees with {ident}")
        if any(key in old_ends or starts[key] >= effective for key in old):
            raise ValueError(f"Invalid or duplicate end date for {ident}")
        if introduced.intersection(new):
            raise ValueError(f"An edition is introduced by multiple events: {ident}")
        introduced.update(new)
        histories.update(old + new)
        end_reason = END_REASON_BY_EVENT
        for key in old:
            if kind not in end_reason:
                raise ValueError("Enactment cannot terminate a previous edition")
            old_ends[key] = f"some ({effective}, .{end_reason[kind]})"
        if not isinstance(event.get("changes"), list):
            raise ValueError(f"Expected an array in {ident} at changes")
        changes = []
        seen_links = {}
        for change_index, change in enumerate(event["changes"]):
            if not isinstance(change, dict):
                raise ValueError(f"Invalid change in {ident} at changes[{change_index}]")
            before_keys, before = render_change_side(change.get("from"), old + sources, ident, change_index, "from")
            after_keys, after = render_change_side(change.get("to"), new, ident, change_index, "to")
            if not (before_keys or after_keys):
                raise ValueError(f"Empty provision change in {ident} at changes[{change_index}]")
            # Event.successors expands each change to all before/after pairs.
            # Reusing one endpoint is valid for splits/mergers; repeating a pair
            # is not. None also gives insertions and removals a unique link key.
            for source in before_keys or [None]:
                for target in after_keys or [None]:
                    link = (source, target)
                    if link in seen_links:
                        raise ValueError(
                            f"Duplicate provision link in {ident} at changes[{change_index}] "
                            f"(already at changes[{seen_links[link]}]): {source} -> {target}"
                        )
                    seen_links[link] = change_index
            changes.append(f"⟨{before}, {after}⟩")
        insertions = {target for source, target in seen_links if source is None}
        removals = {source for source, target in seen_links if target is None}
        for source, target in seen_links:
            if source is not None and target is not None and (source in removals or target in insertions):
                raise ValueError(f"Conflicting insertion or removal in {ident}: {source} -> {target}")
        authority = "none"
        if "authority_position" in event:
            authority = "some " + render_position(
                event["authority_position"], meta, f"{ident} at authority_position"
            )
        source_field = f"    sourceEditions := {lean_list(map(lean_string, sources))},\n" if sources else ""
        event_rows.append(
            f"  {{ id := {lean_string(ident)}, kind := .{kind}, decided := {decided}, "
            f"effective := {effective},\n    source := {lean_string(event['source_url'])}, "
            f"authority := {authority},\n    oldEditions := {lean_list(map(lean_string, old))}, "
            f"newEditions := {lean_list(map(lean_string, new))},\n"
            f"{source_field}    changes := {lean_list(changes)} }}"
        )

    version_rows = []
    version_keys = []
    for key in sorted(meta):
        entry = meta[key]
        law = entry.get("historical_edition_of", key)
        if law not in meta:
            raise ValueError(f"Unknown instrument for edition {key}: {law}")
        if key not in histories:
            continue
        version_keys.append(key)
        version_rows.append(
            f"  ⟨{lean_string(law)}, {lean_string(key)}, {lean_string(entry['sha256'])}, "
            f"{starts[key]}, {old_ends.get(key, 'none')}⟩"
        )
    return version_rows, event_rows, version_keys


def validate_history(editions, archived, articles, events):
    """Apply the generator's edition, event and provision integrity checks."""
    _checked_history_rows(editions, archived, articles, events)


def edition_decl(prefix, key):
    name = prefix + "_" + key
    if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", name):
        return name
    if "«" in name or "»" in name or "\n" in name:
        raise ValueError(f"Invalid generated edition declaration {name!r}")
    return f"«{name}»"


def _render_edition_aliases(editions, events):
    """Expose identities explicitly participating in checked edition events.
    Existing corpus windows remain available for all registered corpora, but an
    excerpt's corpus ID/title alone does not establish a legal-instrument name.
    Source labels are retained verbatim, not promoted to formal name aliases.
    """
    meta = {r["id"]: r for r in editions}
    participants = {key for event in events
                    for field in ("old_editions", "new_editions", "source_editions")
                    for key in event.get(field, [])}
    known_keys = {(meta[key].get("historical_edition_of", key),
                   meta[key].get("amended_date") or meta[key].get("enacted_date"))
                  for key in participants}
    rows = []
    for key in sorted(participants):
        entry = meta[key]
        law = entry.get("historical_edition_of", key)
        edition = entry.get("amended_date") or entry.get("enacted_date")
        if not edition:
            continue
        ref = edition_decl("editionRef", key)
        rows.append(f"def {ref} : Reference := ⟨{lean_string(law)}, {lean_string(edition)}⟩")
        # The source inventory can identify the original enactment without a
        # separately pinned original text or force interval. Do not duplicate
        # an original key already supplied by an archived event participant.
        enacted = entry.get("enacted_date")
        if key == law and enacted and (law, enacted) not in known_keys:
            enacted_ref = edition_decl("originalEditionRef", key)
            rows.append(f"def {enacted_ref} : Reference := ⟨{lean_string(law)}, {lean_string(enacted)}⟩")
        if entry.get("title_zh"):
            label = edition_decl("editionLabel", key)
            rows.append(f"def {label} : String := {lean_string(entry['title_zh'])}")
        rows.append("")
    return rows


def _render_reviewed_changes(editions, articles, events):
    """Bind existing checked event groups to their actual source quotations.

    Whole articles and paragraphs are supported. Deeper paths remain in the
    original event registry but are not promoted to reviewed text anchors.
    """
    meta = {entry["id"]: entry for entry in editions}
    inventory = {(corpus, *article_parts(a.article_no)): a
                 for corpus, rows in articles.items() for a in rows}

    def endpoint(position):
        ident, base, suffix, path = position
        entry = meta[ident]
        edition = entry.get("amended_date") or entry.get("enacted_date")
        article = inventory[(ident, base, suffix)]
        if not edition or len(path) > 1:
            return None
        if path:
            para = next(p for p in article.paragraphs if p.para_no == path[0])
            quote = "\n".join([para.text, *para.items])
        else:
            quote = article.full_text
        if not quote.strip():
            return None
        ref = edition_decl("editionRef", ident)
        pos = f"⟨{lean_string(ident)}, {lean_string(entry['sha256'])}, ⟨{base}, {suffix}⟩, {path}⟩"
        label = str(path[0]) if path else "0"
        source = f"LawSource.SourceText.inEdition {ref} ⟨{base}, {suffix}⟩ {lean_string(label)} {lean_string(quote)}"
        return f"⟨{pos}, {source}⟩"

    rows = []
    names = []
    for ei, event in enumerate(events):
        for ci, change in enumerate(event["changes"]):
            before = [endpoint(p) for p in change["from"]]
            after = [endpoint(p) for p in change["to"]]
            if None in before or None in after:
                continue
            name = f"reviewedChange_{event['event_id']}_{ci}"
            if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", name):
                if "«" in name or "»" in name or "\n" in name:
                    raise ValueError(f"Invalid generated change name {name!r}")
                name = f"«{name}»"
            names.append(name)
            rows.extend([
                f"def {name} : LegalModel.ReviewedProvisionChange :=",
                f"  {{ event := events[{ei}]'(by decide),",
                f"    change := (events[{ei}]'(by decide)).changes[{ci}]'(by decide),",
                f"    before := {lean_list(before)},",
                f"    after := {lean_list(after)},",
                "    recorded := by decide, beforeMatches := by decide,",
                "    afterMatches := by decide, addressesMatch := by decide, hasEndpoint := by decide }",
                "",
            ])
    rows.extend(["def reviewedChanges : List LegalModel.ReviewedProvisionChange :=",
                 "  " + lean_list(names), "",
                 "def reviewedChangesFrom (source : TextPosition) : List LegalModel.ReviewedProvisionChange :=",
                 "  reviewedChanges.filter (fun group => group.change.before.contains source)", "",
                 "def reviewedChangesTo (target : TextPosition) : List LegalModel.ReviewedProvisionChange :=",
                 "  reviewedChanges.filter (fun group => group.change.after.contains target)", ""])
    return rows


def render_history(editions, archived, articles, events, modules):
    version_rows, event_rows, version_keys = _checked_history_rows(editions, archived, articles, events)
    imports = [f"import CnLaw.Generated.{modules[c['id']]}" for c in archived]
    return "\n".join([
        "-- Generated from corpus/manifest.json and corpus/edition_events.json.",
        "import CnLaw.Kernel.Edition", "import CnLaw.Generated.ValidityEvents", *imports, "", "namespace CnLaw.Generated.EditionHistory",
        "open CnLaw.Edition", "",
        *(f"def {edition_decl('editionVersion', key)} : Version := {row.strip()}"
          for key, row in zip(version_keys, version_rows)),
        "", "def versions : List Version := [",
        ",\n".join("  " + edition_decl("editionVersion", key) for key in version_keys)
          + "] ++ CnLaw.Generated.ValidityEvents.nationalVersions", "", "def events : List Event := [",
        ",\n".join(event_rows) + "]", "", *_render_edition_aliases(editions, events),
        *_render_reviewed_changes(editions, articles, events),
        "def archivedStatutes : List Statute :=",
        "  " + lean_list(f"CnLaw.Generated.{modules[c['id']]}.statute" for c in archived),
        "", "end CnLaw.Generated.EditionHistory", "",
    ])
