"""Build pure Lean arithmetic checks using only parsed values and fixed operators."""

from __future__ import annotations

from verify import lean_cmd, run_cmd, verify_axiom_output_allowlist


OPS = {"ge": "≥", "gt": ">", "le": "≤", "lt": "<"}


def membership(row: dict, x: str) -> str:
    stop = "" if row["stop"] is None else f" ∧ {x} < {row['stop']}"
    return f"({row['first']} ≤ {x}{stop})"


def value(row: dict, x: str) -> str:
    return f"((({row['slope']} : Int) * {x} + ({row['offset']})) / {row['divisor']})"


def schedule_claims(schedule: dict):
    """Show all claimed drops and rule out differences before the first differing input."""
    for side in ("before", "after"):
        rows = schedule[side]["tiers"]
        for i, gap in enumerate(schedule[side]["partition_errors"]):
            claims = [("" if n in gap["tiers"] else "¬ ") + membership(row, "x")
                      for n, row in enumerate(rows)]
            yield f"{side}_partition_{i}", f"∀ x : Int, {membership(gap, 'x')} → " + " ∧ ".join(claims), "intro x h; omega"
        if not schedule[side]["partition_errors"]:
            drops = {(d["left_tier"], d["right_tier"]): d for d in schedule[side]["drops"]}
            ordered = sorted(enumerate(rows), key=lambda pair: pair[1]["first"])
            for i, row in ordered:
                delta = drops.get((i, i))
                if ((delta and delta["x"] == row["first"]) or
                        (row["stop"] is not None and row["stop"] == row["first"] + 1)):
                    continue
                prior = f"x < {delta['x']} → " if delta else ""
                claim = (f"∀ x : Int, {membership(row, 'x')} → {membership(row, '(x + 1)')} → "
                         f"{prior}{value(row, 'x')} ≤ {value(row, '(x + 1)')}")
                yield f"{side}_interior_{i}", claim, "intros; omega"
            for (i, left), (j, right) in zip(ordered, ordered[1:]):
                if (i, j) not in drops:
                    x = right["first"]
                    a, b = f"({x-1} : Int)", f"({x} : Int)"
                    claim = (f"{membership(left, a)} ∧ {membership(right, b)} ∧ "
                             f"{value(left, a)} ≤ {value(right, b)}")
                    yield f"{side}_boundary_{i}_{j}", claim, "decide"
        for i, drop in enumerate(schedule[side]["drops"] or []):
            a, b = rows[drop["left_tier"]], rows[drop["right_tier"]]
            x = drop["x"]
            u, v = f"({x} : Int)", f"({x + 1} : Int)"
            claim = (f"{membership(a, u)} ∧ {membership(b, v)} ∧ "
                     f"{value(a, u)} = {drop['at_x']} ∧ {value(b, v)} = {drop['at_next']} ∧ "
                     f"{value(b, v)} < {value(a, u)}")
            yield f"{side}_drop_{i}", claim, "decide"
    if schedule["comparison"] == "invalid_partition":
        return
    delta = schedule.get("first_difference")
    if delta:
        left = schedule["before"]["tiers"][delta["before_tier"]]
        right = schedule["after"]["tiers"][delta["after_tier"]]
        x = f"({delta['x']} : Int)"
        claim = (f"{membership(left, x)} ∧ {membership(right, x)} ∧ "
                 f"{value(left, x)} = {delta['before']} ∧ {value(right, x)} = {delta['after']} ∧ "
                 f"{value(left, x)} ≠ {value(right, x)}")
        yield "schedule_difference", claim, "decide"
    for i, left in enumerate(schedule["before"]["tiers"]):
        for j, right in enumerate(schedule["after"]["tiers"]):
            stops = [n for n in (left["stop"], right["stop"], delta["x"] if delta else None)
                     if n is not None]
            if stops and max(left["first"], right["first"]) >= min(stops):
                continue
            earlier = f"x < {delta['x']} → " if delta else ""
            claim = (f"∀ x : Int, {membership(left, 'x')} → {membership(right, 'x')} → "
                     f"{earlier}{value(left, 'x')} = {value(right, 'x')}")
            yield f"schedule_equal_{i}_{j}", claim, "intros; first | omega | grind"


def claims(data: dict):
    for i, row in enumerate(data["comparisons"]):
        old = f"x {OPS[row['before']['op']]} {row['before']['value']}"
        new = f"x {OPS[row['after']['op']]} {row['after']['value']}"
        at = f"({row['first']} : Nat)"
        old_result = "" if row["old_result"] else "¬ "
        new_result = "" if row["new_result"] else "¬ "
        claim = (f"{old_result}({old.replace('x', at)}) ∧ {new_result}({new.replace('x', at)}) ∧ "
                 f"(∀ x : Nat, ¬ ({old} ↔ {new}) ↔ {row['first']} ≤ x ∧ x < {row['stop']})")
        yield f"comparison_{i}", claim, "refine ⟨by decide, by decide, ?_⟩; intro x; omega"
    for i, row in enumerate(data["empty_intervals"]):
        statement = (f"∀ x : Nat, ¬ (x {OPS[row['low']['op']]} {row['low']['value']} ∧ "
                     f"x {OPS[row['high']['op']]} {row['high']['value']})")
        yield f"empty_interval_{i}", statement, "intro x; omega"
    if "schedule" in data:
        yield from schedule_claims(data["schedule"])


def render(data: dict) -> tuple[str, set[str]]:
    lines = ["import Init", "", "namespace DraftPreflight", ""]
    names = set()
    for name, claim, proof in claims(data):
        lines.extend([f"theorem {name} :", f"    {claim} := by", f"  {proof}", f"#print axioms {name}", ""])
        names.add("DraftPreflight." + name)
    lines.extend(["end DraftPreflight", ""])
    return "\n".join(lines), names


def replay(source: str, names: set[str]) -> None:
    output = run_cmd(lean_cmd("lean --stdin"), input_text=source, display_output=False)
    if names:
        verify_axiom_output_allowlist(output, names)
    elif output.strip():
        raise ValueError("unexpected certificate output")
