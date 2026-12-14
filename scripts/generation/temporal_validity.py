"""Generate the reviewed effect anchors from existing corpus/catalog metadata.

Registration is explicit, never discovered by scanning natural-language keywords.
Dates are read from the owning corpus/catalog, not authored a second time.
"""
from datetime import date
import csv
import hashlib
import json
import re
from dated_references import day_key, repeal_path, repeal_authority_evidence
from parsers import article_parts, parse_article_identity


def render_validity_events(root, editions, parsed, historical_refs, authority_digests):
    def lit(s):
        return json.dumps(s, ensure_ascii=False)

    def require_quote_date(quote, effective):
        # Independent literal check for registered explicit Gregorian dates only.
        # Other expressions require a separately reviewed evidence path.
        d = date.fromisoformat(effective)
        dates = re.findall(r"([0-9]{4})年([0-9]{1,2})月([0-9]{1,2})日", quote)
        if len(dates) != 1 or date(*map(int, dates[0])) != d:
            raise ValueError(f"Explicit commencement quotation does not match metadata: {quote!r}")

    rows = {}
    by_id = {r['id']: r for r in editions}
    statutes = {cid: {a.article_no: a for a in arts} for cid, arts in parsed.items()}

    def paragraph(cid, article, para):
        matching = [p.text for a in parsed[cid] if article_parts(a.article_no) == (article, 0)
                    for p in a.paragraphs if p.para_no == para]
        if len(matching) != 1:
            raise ValueError(f"Unknown or ambiguous validity authority: {cid}/{article}/{para}")
        return matching[0]

    def add(cid, edition, article, para, quote, only, effect):
        key = (cid, edition, article, para)
        entry = rows.setdefault(key, (quote, only, []))
        if entry[:2] != (quote, only) or effect in entry[2]:
            raise ValueError(f"Conflicting or duplicate validity anchor: {key}")
        entry[2].append(effect)

    for row in editions:
        for anchor in row.get('commencement_provisions', []):
            article, para = anchor['article'], anchor['paragraph']
            quote = paragraph(row['id'], article, para)
            require_quote_date(quote, row['effective_date'])
            add(row['id'], row['amended_date'] or row['enacted_date'], article, para, quote,
                anchor['effect_only'], f'⟨.corpus {lit(row["id"])}, {day_key(row["effective_date"])}, .commencement⟩')
        for repeal in row.get('repealed_paragraphs', []):
            evidence = repeal.get('authority_evidence')
            if not evidence:
                continue
            authority = by_id[repeal['authority_id']]
            article, para = repeal['authority_article'], evidence['paragraph']
            quote = paragraph(authority['id'], article, para)
            if evidence.get('timing') != 'simultaneous_commencement' or repeal['effective_date'] != authority['effective_date']:
                raise ValueError(f"Simultaneous repeal must coincide with authority commencement: {authority['id']}/{article}/{para}")

            target = {**repeal, 'law_id': row['id']}
            witnesses = [ref for ref in historical_refs
                         if (ref.target_law_id, ref.target_article, ref.target_para) ==
                            (row['id'], repeal['article'], repeal['paragraph'])
                         and repeal_authority_evidence(ref, target, statutes, authority_digests) is not None]
            if len(witnesses) != 1:
                raise ValueError(f"Unverified partial repeal authority/target: {authority['id']}/{article}/{para}")
            key = (authority['id'], authority['amended_date'] or authority['enacted_date'], article, para)
            path = list(repeal_path(repeal))
            base, suffix = article_parts(repeal['article'])
            effect = f'⟨.provision {lit(row["id"])} ⟨{base}, {suffix}⟩ {path}, {day_key(repeal["effective_date"])}, .ending .repealed⟩'
            add(*key, quote, rows[key][1] if key in rows else False, effect)

    catalog_dir = root / 'corpus/catalog'
    catalog = json.loads((catalog_dir / 'sources.json').read_text(encoding='utf-8'))
    with (catalog_dir / 'npc_20260312.csv').open(encoding='utf-8', newline='') as f:
        official = {(r['department'], int(r['serial'])): r for r in csv.DictReader(f)}
    index = json.loads((root / 'reports/national_300_skeleton_index.json').read_text(encoding='utf-8'))
    national = {r['law_id']: r for r in index['statutes']}
    mirror = json.loads((catalog_dir / 'mirror_8cfb75c.json').read_text(encoding='utf-8'))
    mirrors = {r['path']: r for r in mirror['instruments']}
    versions = {}
    fragments = {}
    for anchor in catalog.get('commencement_provisions', []):
        cid = anchor['law_id']; row = national[cid]
        npc = official[(row['department'], row['serial'])]
        effective = row['effective_date']
        locked = mirrors[row['mirror_path']]
        if (npc['title'] != row['title_zh'] or npc['effective'] != effective or npc['repeal']
                or locked['sha256'] != row['sha256'] or not anchor['official_source']
                or len(anchor['mirror_blob']) != 40):
            raise ValueError(f"Unresolved national date/source claim: {cid}")
        day_key(anchor['edition']); require_quote_date(anchor['quotation'], effective)
        promulgation_dates = re.findall(r"([0-9]{4})年([0-9]{1,2})月([0-9]{1,2})日", anchor['edition_evidence'])
        if [date(*map(int, parts)).isoformat() for parts in promulgation_dates] != [anchor['edition'], effective]:
            raise ValueError(f'Edition/commencement differs from reviewed promulgation evidence: {cid}')

        if article_parts(parse_article_identity(anchor['mirror_heading'])) != (anchor['article'], 0):
            raise ValueError(f'Pinned article heading disagrees with registered position: {cid}')
        body = ('# ' + anchor['mirror_heading'] + '\n\n' + anchor['quotation'] + '\n').encode('utf-8')
        blob = hashlib.sha1(b'blob ' + str(len(body)).encode('ascii') + b'\0' + body).hexdigest()
        if blob != anchor['mirror_blob']:
            raise ValueError(f'Pinned provision blob differs: {cid}')
        # The retained mirror witness is an exact single-paragraph article;
        # do not infer structure for the rest of the national statute.
        if anchor['paragraph'] != 1:
            raise ValueError(f'Only full single-paragraph national fragments are registered: {cid}')
        fragment = fragments.setdefault(cid, (row, anchor['edition'], {}))
        if fragment[1] != anchor['edition'] or anchor['article'] in fragment[2]:
            raise ValueError(f'Conflicting or duplicate national source fragment: {cid}')
        fragment[2][anchor['article']] = anchor['article']

        if anchor['article'] <= 0 or anchor['article'] > row['article_count'] or anchor['paragraph'] <= 0:
            raise ValueError(f"Invalid national commencement position: {cid}")
        version = f'⟨{lit(cid)}, {lit(cid)}, {lit(row["sha256"])}, {day_key(effective)}, none⟩'
        if cid in versions and versions[cid] != version:
            raise ValueError(f'Conflicting national version: {cid}')
        versions[cid] = version
        add(cid, anchor['edition'], anchor['article'], anchor['paragraph'], anchor['quotation'],
            anchor['effect_only'], f'⟨.corpus {lit(cid)}, {day_key(effective)}, .commencement⟩')

    lines = ['-- Generated from existing manifest/catalog effect anchors; do not edit.',
        'import CnLaw.Kernel.Edition', 'import CnLaw.Kernel.LegalModel', '',
        'namespace CnLaw.Generated.ValidityEvents', 'open CnLaw.LawSource CnLaw.TemporalValidity CnLaw.LegalModel', '',
        'def nationalVersions : List CnLaw.Edition.Version := [', ',\n'.join('  '+v for v in versions.values()), ']', '']
    lines.extend(['-- Only the explicitly pinned national article fragments, not the whole statutes.',
                  'def checkedNationalFragments : List CnLaw.Statute := ['])
    for cid, (row, edition, articles) in fragments.items():
        sections = [f'⟨{lit(cid+"#art"+str(a))}, {lit(cid)}, {a}, .inForce, [("1", .inForce)], [], {lit(row["mirror_path"] + "/" + f"第{a:03d}条.md")}, 3, 0, []⟩' for a in sorted(articles)]
        lines.append(f'  {{ id := {lit(cid)}, titleZh := {lit(row["title_zh"])}, titleEn := {lit(row["title_zh"])}, level := .nationalLaw, enactedDate := {lit(edition)}, effectiveDate := {lit(row["effective_date"])}, chinaLawPath := {lit(row["mirror_path"])}, expectedStartArticle := {min(articles)}, sections := [{", ".join(sections)}] }},')
    lines.extend([']', ''])
    refs = {}
    for cid, edition, _, _ in sorted(rows):
        key = (cid, edition)
        if key not in refs:
            ref = f'edition_{cid}_{edition.replace("-", "_")}'
            if not ref.isidentifier() or ref in refs.values():
                raise ValueError(f'Invalid edition reference: {ref}')
            refs[key] = ref
            lines.extend([f'def {ref} : CnLaw.Edition.Reference := ⟨{lit(cid)}, {lit(edition)}⟩', ''])
    lines.extend(['def knownEditions : List CnLaw.Edition.Reference := [', ',\n'.join('  '+r for r in refs.values()), ']', ''])
    names = []
    for (cid, edition, article, para), (quote, only, effects) in sorted(rows.items()):
        name = f'review_{cid}_{edition.replace("-", "_")}_{article}_{para}'
        if not name.isidentifier() or name in names:
            raise ValueError(f'Invalid or duplicate Lean validity identifier: {name}')
        names.append(name)
        source = f'(SourceText.inEdition {refs[(cid, edition)]} ⟨{article}, 0⟩ {lit(str(para))} {lit(quote)})'
        lines.extend([f'def {name} : ReviewedValidity :=',
            f'  ⟨{source}, ⟨[{", ".join(effects)}]⟩, {str(only).lower()}⟩', ''])
    lines.extend(['def reviewed : List ReviewedValidity := [', ',\n'.join('  '+n for n in names), ']', ''])
    return '\n'.join(lines + ['end CnLaw.Generated.ValidityEvents', ''])
