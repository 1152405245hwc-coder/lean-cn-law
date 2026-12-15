#!/usr/bin/env python3
"""Offline, read-only binding impact hints; Python 3.11+, standard library.

compare() consumes two (impact, bindings) tuples from review_bindings.decode.
It uses only the supplied evidence files, without running a compiler.

Bindings are aligned by exact declaration.  Models and modelTypes are sets;
supporting is a sorted multiset of whole common-field objects.  readingDetail
is opaque JSON: object keys are canonicalized, array order and values preserved.
For model bindings, absent/None readingDetail means only the reading status is known.
Only declaration/models are graph anchors; modelTypes never supplies an edge.
Edition families and historical projections retain their ordered names/sources
(including duplicates). They have only a declaration anchor, not model or
reading evidence; even an exact declaration path does not prove model coverage.

Output is a review report, not a stable cross-tool protocol.  Each affected
entry refers to changes by binding declaration.  Its path is question -> anchor.
Definition paths marked from_anchor run anchor -> definition.  Paths marked
to_anchor run definition -> anchor and require a matching question -> definition
path in the affected entry's via_definitions.  All segments are from one side.
Missing nodes are coverage gaps, never resolved endpoints.  Snapshot absence
does not establish that a declaration or Norm was historically added/removed.
"""

from __future__ import annotations

import argparse
from collections import defaultdict, deque
import json
from pathlib import Path
import sys


from build_review import canonical
from review_bindings import SOURCE_FIELDS, decode
from review_impact import roots as question_roots

DECLARATION_ONLY_FIELDS = {
    "edition_family": ("names", ("law", "edition", "title")),
    "historical_projection": ("sources", SOURCE_FIELDS),
}
FIELD_REASONS = {
    "module": "binding_module_changed",
    "kind": "binding_kind_changed",
    "registration": "source_registration_changed",
    "law": "source_identity_changed",
    "title": "source_title_changed",
    "edition": "source_edition_changed",
    "article": "source_clause_changed",
    "suffix": "source_clause_changed",
    "paragraph": "source_clause_changed",
    "quotation": "source_quotation_changed",
    "reading": "reading_status_changed",
    "readingDetail": "reading_detail_changed",
    "models": "models_changed",
    "modelTypes": "model_types_changed",
    "supporting": "supporting_sources_changed",
    "names": "edition_family_names_changed",
    "sources": "historical_projection_sources_changed",
}
LIMITS = {
    "purpose": "仅提示人工复核，不作法律结论，不修改正式复核状态。",
    "model_candidate": "model_candidate 仅为共同模型的候选依赖，不确定适用法源版本；同一模型的多条绑定分别保留。",
    "reading": "reading 仅为可见状态；readingDetail 为输入提供的解释内容。declared 与内容完整均不表示已独立通过。",
    "verification": "没有历史 Norm 或独立核验证据；法源、解释和适用版本仍待人工核验。",
    "absence": "新增/移除只指本次产物中的可观察存在性；缺行或缺声明不证明历史不存在、法源废止或模型已删除。",
    "coverage": "未编译、未解析、无 Norm 或无精确关联时不能据零命中判断无影响；未匹配变更仍保留。coverage_complete 仅指给定图和可见字段的覆盖，不是独立核验结论。",
    "definitions": "定义比较使用输入中的 type/value 摘要及 deps，不重建定义正文。modelTypes 不作归题锚点。",
    "declaration_only": "edition_family 和 historical_projection 仅按声明依赖归题；names/sources 保留顺序和次数，不提供模型或解释覆盖证据。字段增删仅表示记录形状变化。",
}


def _bindings(rows):
    result = {}
    for row in rows:
        name = row["declaration"]
        if name in result:
            raise ValueError(f"duplicate binding declaration: {name}")
        projected = {key: row[key] for key in ("module", "declaration", "kind")}
        if row["kind"] in DECLARATION_ONLY_FIELDS:
            field, keys = DECLARATION_ONLY_FIELDS[row["kind"]]
            projected[field] = [{key: item[key] for key in keys} for item in row[field]]
        else:
            projected.update({key: row[key] for key in (*SOURCE_FIELDS, "reading")})
            for key in ("models", "modelTypes"):
                projected[key] = sorted(set(row[key]))
            sources = [canonical({key: source[key] for key in SOURCE_FIELDS})
                       for source in row["supporting"]]
            projected["supporting"] = [json.loads(source) for source in sorted(sources)]
            projected["readingDetail"] = row.get("readingDetail")
        # Detach nested evidence; readingDetail remains opaque.
        result[name] = json.loads(canonical(projected))
    return result


def _walk(graph, starts):
    """One sorted BFS; parents include missing endpoints but never cross them."""
    parents = {name: None for name in sorted(set(starts))}
    queue = deque(parents)
    missing = set()
    while queue:
        name = queue.popleft()
        if name not in graph:
            missing.add(name)
            continue
        for dependency in sorted(set(graph[name]["deps"])):
            if dependency not in parents:
                parents[dependency] = name
                queue.append(dependency)
    return parents, missing


def _path(parents, target):
    result = []
    while target is not None:
        result.append(target)
        target = parents[target]
    return result[::-1]


def _node(node):
    if node is None:
        return None
    return {"type": node["type"], "value": node["value"],
            "deps": sorted(set(node["deps"]))}


def _definitions(before, after):
    if before is None or after is None:
        return {}
    result = {}
    for name in sorted(before.keys() | after.keys()):
        old, new = _node(before.get(name)), _node(after.get(name))
        if old != new:
            fields = [key for key in ("type", "value", "deps")
                      if old is None or new is None or old[key] != new[key]]
            result[name] = {
                "declaration": name,
                "change": "added" if old is None else "removed" if new is None else "changed",
                "fields": fields, "before": old, "after": new,
            }
    return result


def _anchors(row):
    return [(row["declaration"], "binding_dependency"),
            *((model, "model_candidate") for model in row.get("models", ())
              if model != row["declaration"])]


def _side(snapshot, bindings, definition_names):
    """Index only exact anchors, retaining paths rather than entire closures.

    BFS runs once per distinct anchor and once per question.  It visits each
    reachable node/edge once, handles cycles, and never enumerates all paths.
    Shared model anchors reuse their analysis; each BFS parent map is discarded.
    A reverse traversal, only when definitions changed, also covers changed
    propositions on question -> anchor paths, without returning unrelated diffs.
    """
    graph = snapshot["declarations"]
    questions = snapshot["questions"]
    roots = {number: question_roots(question) for number, question in questions.items()}
    owners = defaultdict(list)
    for name, row in sorted(bindings.items()):
        for anchor, relation in _anchors(row):
            owners[anchor].append((name, relation))
    coverage = {
        "compiled": graph is not None,
        "question_count": len(questions),
        "binding_count": len(bindings),
        "module_count": len({row["module"] for row in bindings.values()}),
        "binding_evidence": "observed" if bindings else "not_observed",
        "unlinked": sorted(number for number, names in roots.items() if not names),
        "declaration_only_records": {name: row["kind"] for name, row in sorted(bindings.items())
                                     if row["kind"] in DECLARATION_ONLY_FIELDS},
        "reading_status_only": sorted(name for name, row in bindings.items()
                                      if "readingDetail" in row and row["readingDetail"] is None),
        "reading_states": {state: sum(row.get("reading") == state for row in bindings.values())
                           for state in ("declared", "incomplete", "missing")},
        "historical_norm": "not_provided", "independent_verification": "not_provided",
        "matched_question_count": None, "matched_binding_count": None,
        "unmatched_questions": None, "unmatched_bindings": None,
        "unresolved": None, "unresolved_bindings": None,
    }
    associations = defaultdict(list)
    analysis = {}
    if graph is None:
        return coverage, associations, analysis

    reverse = {}
    if definition_names:
        reverse = {name: {"deps": []} for name in graph}
        for name, node in graph.items():
            for dependency in node["deps"]:
                if dependency in reverse:
                    reverse[dependency]["deps"].append(name)
    for anchor in sorted(owners):
        parents, missing = _walk(graph, [anchor])
        downstream = {name: _path(parents, name)
                      for name in sorted(definition_names & parents.keys() & graph.keys())}
        upstream = {}
        if definition_names and anchor in graph:
            ancestors, _ = _walk(reverse, [anchor])
            upstream = {name: _path(ancestors, name)[::-1]
                        for name in sorted((definition_names & ancestors.keys()) - downstream.keys())}
        analysis[anchor] = {
            "missing": sorted(missing),
            "from_anchor": downstream, "to_anchor": upstream,
        }
    unresolved = {}
    matched_questions = set()
    reached_upstream = defaultdict(set)
    for number in sorted(questions):
        parents, missing = _walk(graph, roots[number])
        if missing:
            unresolved[number] = sorted(missing)
        for anchor in sorted(owners.keys() & parents.keys() & graph.keys()):
            path = _path(parents, anchor)
            via = {name: _path(parents, name)
                   for name in sorted(analysis[anchor]["to_anchor"].keys() & parents.keys())}
            reached_upstream[anchor].update(via)
            for binding, relation in owners[anchor]:
                associations[binding].append((number, {
                    "anchor": anchor, "relation": relation, "path": path, "via": via,
                }))
            matched_questions.add(number)
    # A supplemental binding can also depend on a shared model. Only keep
    # reverse paths supported by an actual question on this side.
    for anchor, entry in analysis.items():
        entry["to_anchor"] = {
            name: path for name, path in entry["to_anchor"].items()
            if name in reached_upstream[anchor]
        }
    coverage.update({
        "matched_question_count": len(matched_questions),
        "matched_binding_count": len(associations),
        "unmatched_questions": sorted(number for number in questions
                                      if roots[number] and number not in matched_questions),
        "unmatched_bindings": sorted(bindings.keys() - associations.keys()),
        "unresolved": unresolved,
        "unresolved_bindings": {
            name: sorted({missing for anchor, _ in _anchors(row)
                          for missing in analysis[anchor]["missing"]})
            for name, row in sorted(bindings.items())
            if any(analysis[anchor]["missing"] for anchor, _ in _anchors(row))
        },
    })
    return coverage, associations, analysis


def _definition_reason(evidence):
    if evidence["direction"] == "to_anchor":
        return "dependent_declaration_changed"
    if evidence["relation"] == "binding_dependency":
        return ("binding_definition_changed" if len(evidence["path"]) == 1
                else "binding_dependency_changed")
    return ("model_definition_changed" if len(evidence["path"]) == 1
            else "model_dependency_changed")


def compare(before, after):
    """Return deterministic, auditable review hints without mutating inputs."""
    snapshots = {"before": before[0], "after": after[0]}
    bindings = {"before": _bindings(before[1]), "after": _bindings(after[1])}
    definition_changes = _definitions(before[0]["declarations"], after[0]["declarations"])
    sides = {side: _side(snapshots[side], bindings[side], set(definition_changes))
             for side in ("before", "after")}
    affected = {}
    changes = []
    unmatched = []
    for name in sorted(bindings["before"].keys() | bindings["after"].keys()):
        old, new = bindings["before"].get(name), bindings["after"].get(name)
        fields = ([] if old is None or new is None else
                  sorted(key for key in FIELD_REASONS.keys() & (old.keys() | new.keys())
                         if key not in old or key not in new
                         or canonical(old[key]) != canonical(new[key])))
        metadata_reasons = ({"binding_added"} if old is None else
                            {"binding_removed"} if new is None else
                            {FIELD_REASONS[key] for key in fields})
        definitions = {}
        by_anchor = {side: defaultdict(dict) for side in sides}
        for side in sides:
            row = bindings[side].get(name)
            if row is None:
                continue
            for anchor, relation in _anchors(row):
                if anchor not in sides[side][2]:
                    continue
                for direction in ("from_anchor", "to_anchor"):
                    for declaration, path in sides[side][2][anchor][direction].items():
                        evidence = {"anchor": anchor, "relation": relation,
                                    "direction": direction, "path": path}
                        entry = definitions.setdefault(declaration, {
                            **definition_changes[declaration], "before_paths": [], "after_paths": [],
                        })
                        entry[side + "_paths"].append(evidence)
                        by_anchor[side][anchor, relation][declaration] = _definition_reason(evidence)
        if not metadata_reasons and not definitions:
            continue
        reasons = metadata_reasons | {reason for side in by_anchor.values()
                                      for values in side.values() for reason in values.values()}
        counts = {}
        for side in sides:
            matched = set()
            for number, match in sides[side][1].get(name, []):
                relevant = {
                    declaration: reason
                    for declaration, reason in by_anchor[side].get((match["anchor"], match["relation"]), {}).items()
                    if reason != "dependent_declaration_changed" or declaration in match["via"]
                }
                match_reasons = metadata_reasons | set(relevant.values())
                if not match_reasons:
                    continue
                affected.setdefault(number, {"question": number, "before": [], "after": []})[side].append({
                    "binding": name, **{key: match[key] for key in ("anchor", "relation", "path")},
                    "reasons": sorted(match_reasons),
                    "definitions": sorted(relevant),
                    "via_definitions": [{"declaration": declaration, "path": match["via"][declaration]}
                                        for declaration in sorted(relevant)
                                        if relevant[declaration] == "dependent_declaration_changed"],
                })
                matched.add(number)
            counts[side] = len(matched) if sides[side][0]["compiled"] else None
        changes.append({
            "binding": name,
            "change": "added" if old is None else "removed" if new is None else "changed",
            "fields": fields, "reasons": sorted(reasons), "before": old, "after": new,
            "definitions": [definitions[key] for key in sorted(definitions)],
            "binding_not_observed_sides": [side for side in sides if name not in bindings[side]],
            "matched_question_counts": counts,
        })
        if not any(count for count in counts.values() if count is not None):
            unmatched.append(name)

    coverage = {side: sides[side][0] for side in sides}
    complete = all(value["compiled"] and value["binding_evidence"] == "observed"
                   and not value["reading_states"]["incomplete"] and not value["reading_states"]["missing"]
                   and not any(value[key] for key in (
                       "unlinked", "unmatched_questions", "unmatched_bindings", "unresolved",
                       "unresolved_bindings", "reading_status_only", "declaration_only_records",
                   )) for value in coverage.values())
    return {
        "before": {key: before[0][key] for key in ("head", "edition")},
        "after": {key: after[0][key] for key in ("head", "edition")},
        "assessment": ("review_required" if affected else "incomplete"
                       if not complete or changes else "no_observed_change"),
        "coverage_complete": complete,
        "definition_comparison": ("available" if all(value["compiled"] for value in coverage.values())
                                  else "unavailable"),
        "uncompiled_sides": [side for side in sides if not coverage[side]["compiled"]],
        "changes": changes,
        "affected": [affected[key] for key in sorted(affected)],
        "unmatched_changes": unmatched,
        "coverage": coverage,
        "limits": dict(LIMITS),
    }


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    parser.add_argument("before", help="earlier binding snapshot")
    parser.add_argument("after", help="later binding snapshot")
    args = parser.parse_args(argv)
    try:
        before = decode(Path(args.before).read_text(encoding="utf-8"))
        after = decode(Path(args.after).read_text(encoding="utf-8"))
        output = canonical(compare(before, after))
    except (OSError, ValueError, RecursionError) as error:
        print(f"review_binding_impact: {error}", file=sys.stderr)
        return 2
    print(output)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
