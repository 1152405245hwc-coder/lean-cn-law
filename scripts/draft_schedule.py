"""Exact piecewise schedules for the draft preflight CLI.

Rows are half-open over nonnegative integer x. The supplied output is the
quantity expected to be monotone, for instance income net of tax in fen.
"""

from __future__ import annotations

from dataclasses import asdict, dataclass

from national_z3_sweep import require_z3


@dataclass(frozen=True)
class Tier:
    first: int
    stop: int | None
    slope: int
    offset: int
    divisor: int

    @classmethod
    def parse(cls, obj: dict) -> Tier:
        if not isinstance(obj, dict) or set(obj) != {"first", "stop", "slope", "offset", "divisor"}:
            raise ValueError("each tier needs first, stop, slope, offset and divisor")
        if not all(type(v) is int or (k == "stop" and v is None) for k, v in obj.items()):
            raise ValueError("tier fields must be integers (null only for an unbounded stop)")
        row = cls(**obj)
        if row.first < 0 or row.divisor <= 0 or (row.stop is not None and row.stop <= row.first):
            raise ValueError("invalid half-open interval or divisor")
        return row

    def output(self, x: int) -> int:
        return (self.slope * x + self.offset) // self.divisor

    def expression(self, x):
        return (self.slope * x + self.offset) / self.divisor  # Z3 integer division


def least(x, condition) -> int | None:
    """Find and independently refute the existence of a smaller witness."""
    z3 = require_z3()
    solver = z3.Optimize()
    solver.add(x >= 0, condition)
    solver.minimize(x)
    status = solver.check()
    if status == z3.unsat:
        return None
    if status != z3.sat:
        raise RuntimeError(f"Z3 optimization: {status}")
    answer = solver.model().eval(x).as_long()
    check = z3.Solver()
    check.add(x >= 0, x < answer, condition)
    if check.check() != z3.unsat:
        raise RuntimeError("could not verify minimum")
    return answer


def partition(rows: list[Tier]) -> list[dict]:
    """All segments with no active tier or multiple active tiers, including the tail."""
    events = sorted({0, *(r.first for r in rows), *(r.stop for r in rows if r.stop is not None)})
    errors = []
    for a, b in zip(events, [*events[1:], None], strict=True):
        active = [i for i, r in enumerate(rows) if r.first <= a and (r.stop is None or a < r.stop)]
        if len(active) != 1:
            errors.append({"kind": "overlap" if active else "gap", "first": a, "stop": b, "tiers": active})
    return errors


def analyze_schedule(obj: dict) -> dict:
    if not isinstance(obj, dict) or set(obj) != {"unit", "before", "after"}:
        raise ValueError("schedule needs unit, before, after")
    if not isinstance(obj["unit"], str) or not obj["unit"].strip():
        raise ValueError("missing schedule unit")
    z3 = require_z3()
    x = z3.Int("schedule_input")
    result = {"unit": obj["unit"]}
    tables = {}
    for side in ("before", "after"):
        if not isinstance(obj[side], list) or not obj[side]:
            raise ValueError(f"expected nonempty tier list for {side}")
        rows = [Tier.parse(tier) for tier in obj[side]]
        gaps = partition(rows)
        data = {"tiers": [asdict(t) for t in rows], "partition_errors": gaps, "drops": None}
        result[side] = data
        if gaps:
            continue
        data["drops"] = []
        ordered = sorted(enumerate(rows), key=lambda pair: pair[1].first)
        tables[side] = ordered
        for i, row in ordered:
            if row.slope >= 0:
                continue
            conditions = [row.first <= x, row.expression(x + 1) < row.expression(x)]
            if row.stop is not None:
                conditions.append(x + 1 < row.stop)
            witness = least(x, z3.And(*conditions))
            if witness is not None:
                data["drops"].append(drop(i, row, i, row, witness))
        for (i, left), (j, right) in zip(ordered, ordered[1:]):
            witness = least(x, z3.And(x == right.first - 1, right.expression(x + 1) < left.expression(x)))
            if witness is not None:
                data["drops"].append(drop(i, left, j, right, witness))
        data["drops"].sort(key=lambda d: d["x"])
    result["comparison"] = "invalid_partition"
    if len(tables) == 2:
        result["comparison"] = "equal"
        for i, left in tables["before"]:
            for j, right in tables["after"]:
                start = max(left.first, right.first)
                ends = [n for n in (left.stop, right.stop) if n is not None]
                if ends and min(ends) <= start:
                    continue
                conditions = [start <= x, left.expression(x) != right.expression(x)]
                if ends:
                    conditions.append(x < min(ends))
                witness = least(x, z3.And(*conditions))
                if witness is not None:
                    before, after = left.output(witness), right.output(witness)
                    if before == after:
                        raise RuntimeError("invalid difference witness")
                    result["comparison"] = "different"
                    result["first_difference"] = {"x": witness, "before": before, "after": after,
                                                  "before_tier": i, "after_tier": j}
                    return result
    return result


def drop(i: int, left: Tier, j: int, right: Tier, x: int) -> dict:
    a, b = left.output(x), right.output(x + 1)
    if b >= a:
        raise RuntimeError("invalid cliff witness")
    return {"x": x, "at_x": a, "at_next": b, "left_tier": i, "right_tier": j,
            "kind": "inside_tier" if i == j else "at_boundary"}
