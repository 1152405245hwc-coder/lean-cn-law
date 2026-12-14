"""Local LLM synthesis of inverse laws for trusted Nat models, with Lean repair.

The only model outputs entering Lean are validated natural number literals.
No theorem, tactic, module name or search program comes from a completion.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import hashlib
import http.client
import json
from pathlib import Path
import re
import subprocess
import sys

from semantic_mutation_check import mask_lean_source, parse_declarations
from verify import verify_axiom_output_allowlist


ROOT = Path(__file__).resolve().parents[1]
PROMPT_VERSION = "inverse-v1"
OUTPUT_TOKENS = 128
MAX_BYTES = 32768


@dataclass(frozen=True)
class Problem:
    name: str
    module: str
    function: str
    samples: tuple[int, ...]
    window: tuple[int, int] | None = None

    @property
    def header(self) -> str:
        return "import CnLaw.Semantics." + self.module + "\n" + self.scope

    @property
    def scope(self) -> str:
        return "open CnLaw.Semantics." + self.function.rsplit(".", 1)[0] + "\n"

    @property
    def fn(self) -> str:
        return self.function.rsplit(".", 1)[1]

    @property
    def path(self) -> Path:
        return (ROOT / "CnLaw" / "Semantics" / self.module.replace(".", "/")).with_suffix(".lean")

    def definition(self) -> str:
        source = self.path.read_text(encoding="utf-8")
        masked = mask_lean_source(source)
        matches = [d for d in parse_declarations(source, masked) if d.kind == "def" and d.name == self.fn]
        if len(matches) != 1:
            raise Failure("ambiguous definition")
        d = matches[0]
        return " ".join(masked[d.start_offset:d.end_offset].split())[:400]


# Output windows are questions. Neither the input cutoffs nor the coefficients
# are stored here. Keep the evaluation cohort separate from prompt development.
SMALL = (0, 1, 2, 3, 4, 5, 9, 10, 11, 16, 23, 60, 101)
DEV = (
    Problem("leave", "Social.LaborContract.AnnualLeaveTransfer", "AnnualLeaveTransfer.bandDays",
            (0, 60, 100, 130, 180, 230, 250, 300), (10, 10)),
    Problem("subsidy", "Social.Employment.Subsidy", "EmploymentSubsidy.ceiling", SMALL),
    Problem("wage", "Social.LaborContract.Basic", "LaborContract.ceilEightyPercentFen", SMALL),
)
EVAL = (
    Problem("injury", "CivilCommercial.Tort.PersonalInjuryYears",
            "CivilProcedureAndCompensation.personalInjuryYears", (0, 59, 62, 70, 72, 76, 90), (6, 12)),
    Problem("term", "Criminal.Sentencing.FixedTermCombination", "CriminalLaw.art69CapMonths",
            (0, 360, 400, 410, 430, 480, 600), (300, 300)),
    Problem("consumer", "CivilCommercial.ConsumerProtection.Fraud", "ConsumerFraud.additionalFen",
            (0, 10000, 16000, 17000, 19000, 21000, 30000), (50001, 60000)),
    Problem("reserve", "CivilCommercial.Company.ReservesWaterfall",
            "CompanyLaw.ReservesWaterfall.tenPctCeilFen", SMALL),
    Problem("arbitration", "Procedural.LaborArbitration.Finality",
            "LaborArbitrationFinality.thresholdFen", SMALL),
)


def strict_json(raw):
    def unique(pairs):
        if len(pairs) != len(dict(pairs)):
            raise ValueError("duplicate key")
        return dict(pairs)
    return json.loads(raw, object_pairs_hook=unique)


def validate(p: Problem, obj) -> dict:
    keys = {"lower", "upper"} if p.window else {"a", "b", "c"}
    if type(obj) is not dict or obj.keys() != keys:
        raise ValueError("expected exactly " + ", ".join(sorted(keys)))
    for key, value in obj.items():
        if key == "upper" and value is None:
            continue
        if type(value) is not int or not 0 <= value <= 1_000_000:
            raise ValueError("use natural numbers up to 1000000")
    if p.window:
        if obj["upper"] is not None and obj["upper"] < obj["lower"]:
            raise ValueError("upper must be >= lower")
        if obj["upper"] is None and obj["lower"] == 0:
            raise ValueError("an unrestricted interval is not allowed")
    elif not obj["a"] or obj["b"] >= obj["c"]:
        raise ValueError("require a > 0 and 0 <= b < c")
    return obj


def predicate(p: Problem, x: str, y: str, obj: dict) -> str:
    obj = validate(p, obj)
    if p.window:
        low, high = p.window
        lhs = f"{low} ≤ {p.fn} {x} ∧ {p.fn} {x} ≤ {high}"
        rhs = f"{obj['lower']} ≤ {x}"
        if obj["upper"] is not None:
            rhs += f" ∧ {x} ≤ {obj['upper']}"
    else:
        lhs = f"{y} ≤ {p.fn} {x}"
        rhs = f"{obj['c']} * {y} ≤ {obj['a']} * {x} + {obj['b']}"
    return f"({lhs}) ↔ ({rhs})"


class Failure(Exception):
    """Infrastructure or contract failure. Never treat it as a counterexample."""


def lean(source: str) -> tuple[int, str]:
    try:
        proc = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT, input=source,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              text=True, encoding="utf-8", timeout=60)
    except (subprocess.TimeoutExpired, OSError) as exc:
        raise Failure("Lean unavailable or timed out") from exc
    return proc.returncode, proc.stdout.strip()


def audit(log: str, name: str) -> None:
    try:
        verify_axiom_output_allowlist(log, {name})
    except RuntimeError as exc:
        raise Failure("missing or invalid kernel audit") from exc


def recheck(p: Problem, name: str, check: str) -> None:
    """A stale import alone must never certify either a law or a witness."""
    original = p.path.read_text(encoding="utf-8")
    rc, log = lean(original + "\n" + p.scope + check)
    if rc:
        raise Failure("proof failed on current source")
    audit(log, name)


def sample(p: Problem) -> list:
    rc, out = lean(p.header + f"#eval ({list(p.samples)} : List Nat).map {p.fn}\n")
    if rc:
        raise Failure("build the target module first")
    values = strict_json(out)
    if (not isinstance(values, list) or len(values) != len(p.samples)
            or any(type(v) is not int or v < 0 for v in values)):
        raise Failure("invalid Lean observation")
    if p.window and len({p.window[0] <= v <= p.window[1] for v in values}) != 2:
        raise Failure("missing positive or negative control")
    return [list(pair) for pair in zip(p.samples, values)]


def refute(p: Problem, obj: dict) -> dict | None:
    # Search only after the proof attempt fails. For a fixed x the two
    # candidate bounds on y differ iff one rejects the other's endpoint.
    clause = predicate(p, "x", "y", obj)
    if p.window:
        lo, hi = p.window
        search = f"""#eval (let inside := fun x => decide ({lo} ≤ {p.fn} x ∧ {p.fn} x ≤ {hi})
       let wrong := fun x => !decide ({clause})
       let xs := List.range 40001
       let edge := xs.find? (fun x => wrong x &&
         (inside x != inside (x + 1) || inside x != inside (x - 1)))
       (edge.orElse (fun _ => xs.find? wrong)).toList.map (fun x => [x, 0, {p.fn} x]))"""
    else:
        quotient = f"({obj['a']} * x + {obj['b']}) / {obj['c']}"
        search = f"""#eval ((List.range 257).find? (fun x => {p.fn} x != {quotient})).toList.map
  (fun x => [x, max ({p.fn} x) ({quotient}), {p.fn} x])"""
    rc, log = lean(p.header + search + "\n")
    if rc:
        raise Failure("witness search failed")
    rows = strict_json(log)
    if rows == []:
        return None
    if (type(rows) is not list or len(rows) != 1 or type(rows[0]) is not list or len(rows[0]) != 3
            or any(type(v) is not int or v < 0 for v in rows[0])):
        raise Failure("invalid witness data")
    x, y, value = rows[0]
    instance = predicate(p, str(x), str(y), obj)
    proof = f"theorem discrepancy : {p.fn} {x} = {value} ∧ ¬ ({instance}) := by decide"
    check = proof + "\n#print axioms discrepancy\n"
    rc, log = lean(p.header + check)
    if rc:
        raise Failure("witness did not check")
    audit(log, "discrepancy")
    recheck(p, "discrepancy", check)
    info = {"x": x, "f(x)": value}
    if p.window:
        info["should_be_inside"] = p.window[0] <= value <= p.window[1]
    else:
        info.update(y=y, should_hold=y <= value)
    return {"feedback": info, "certificate": proof}


def verify(p: Problem, obj: dict) -> dict:
    clause = predicate(p, "x", "y", obj)
    args = "x" if p.window else "x y"
    name = f"inverse_{p.name}"
    theorem = (f"theorem {name} ({args} : Nat) : {clause} := by\n"
               f"  unfold {p.fn}\n  (repeat' split) <;> omega")
    check = theorem + f"\n#print axioms {name}\n"
    source = p.header + check
    rc, log = lean(source)
    if rc == 0:
        audit(log, name)
        recheck(p, name, check)
        return {"status": "proved", "lean": source, "audit": log}
    if rc != 1 or "omega could not prove the goal" not in log:
        raise Failure("unexpected Lean diagnostic")
    counter = refute(p, obj)
    if counter is None:
        return {"status": "unresolved", "feedback": "proof failed without a checked counterexample"}
    return {"status": "refuted", **counter}


def instruction(p: Problem) -> str:
    if p.window:
        lo, hi = p.window
        return (f"Infer the exact INCLUSIVE interval of natural INPUT x where {lo} <= f(x) <= {hi}. "
                'Reply {"lower": integer, "upper": integer or null}. Use null for no upper limit. '
                "Include every matching input and no other input. Inputs start at 0.")
    return ('Infer a,b,c with f(x) = floor((a*x+b)/c) for every natural x. '
            'Reply {"a": integer, "b": integer, "c": integer}. a>0, 0<=b<c. '
            'For a ceiling with denominator c use b=c-1.')


def constraints(p: Problem, examples: list, trace: list) -> str:
    """Turn observations into necessary bounds without choosing a completion."""
    lo, hi = p.window
    known = {x: lo <= v <= hi for x, v in examples}
    for step in trace:
        if step["status"] == "refuted":
            info = step["feedback"]
            known[info["x"]] = info["should_be_inside"]
    yes = [x for x, inside in known.items() if inside]
    if not yes:
        return ""
    before = [x for x in known if not known[x] and x < min(yes)]
    after = [x for x in known if not known[x] and x > max(yes)]
    upper = f" <= {min(after)-1}" if after else " (or null)"
    return (f"\nMandatory bounds: {max(before, default=-1)+1} <= lower <= {min(yes)}, "
            f"{max(yes)} <= upper{upper}.")


def messages(p: Problem, examples: list, trace: list) -> list:
    if len(trace) >= 4:
        # Budgeted recovery after repeated invalid or stuck proposals. Keep
        # constraints but drop the chain of copied answers from the prompt.
        if p.window:
            guide = ('Example: if x < 90 then 2 else 8, requested output 8, '
                     'answer {"lower":90,"upper":null}. No finite upper bound means null. '
                     'Do not use the largest sample as upper.')
            guide += constraints(p, examples, trace)
        else:
            guide = ('Examples: (x+6)/7 gives {"a":1,"b":6,"c":7}. '
                     '8*x gives {"a":8,"b":0,"c":1}. '
                     '(3*x+1)/4 gives {"a":3,"b":1,"c":4}.')
        if len(trace) > 4:
            guide += "\nLast failure: " + json.dumps(trace[-1]["feedback"])
            if p.window:
                guide += ("\nCheck the upper INPUT, not the output value. It must be >= lower. "
                          "If the final else branch qualifies, use JSON null, as in the example.")
        return [{"role": "system", "content": "Translate arithmetic into JSON. Return only the object."},
                {"role": "user", "content": instruction(p) + "\n" + guide +
                 "\nNow solve this definition, replacing the argument with x: " + p.definition()}]
    history = [{k: step[k] for k in ("candidate", "feedback") if k in step} for step in trace]
    hint = "\nExamples [x, f(x)]: " + json.dumps(examples)
    if any(step["status"] == "refuted" for step in trace):
        hint = ("\nRepair using the exact function definition below. The variable name means x. "
                "Nat division rounds down.\n" + p.definition() + "\n")
        if p.window:
            hint += ("Read the function branch by branch. Find the first and last INPUT where the requested OUTPUT holds. "
                     "A strict x < N ends at N-1, and its else branch starts at N. "
                     "If all sufficiently large inputs qualify use null for upper.")
            hint += constraints(p, examples, trace)
        else:
            hint += ("Translate the numerator multiplier into a, the additive constant into b "
                     "(zero when absent) and the divisor into c (one when absent).")
    return [
        {"role": "system", "content": "You synthesize exact arithmetic laws. Reply with one JSON object only. "
         "Correct all previous mistakes using the Lean counterexamples. Do not repeat a rejected answer."},
        {"role": "user", "content": instruction(p)
         + "\nRejected proposals and feedback: " + json.dumps(history, sort_keys=True) + hint},
    ]


class LocalModel:
    """Only loopback, no proxies, redirects, keys, tools or filesystem access."""

    def __init__(self, port: int, model: str):
        self.port = port
        self.model = model

    def __call__(self, prompt: list) -> str:
        body = json.dumps(dict(model=self.model, messages=prompt, temperature=0,
                               response_format={"type": "json_object"}, max_tokens=OUTPUT_TOKENS))
        conn = http.client.HTTPConnection("127.0.0.1", self.port, timeout=45)
        try:
            conn.request("POST", "/v1/chat/completions", body, {"Content-Type": "application/json"})
            response = conn.getresponse()
            if response.status != 200:
                raise Failure(f"model HTTP {response.status}")
            raw = response.read(MAX_BYTES + 1)
            if len(raw) > MAX_BYTES:
                raise Failure("oversized response")
            data = strict_json(raw)
            choice, = data["choices"]
            text = choice["message"]["content"]
            if choice["finish_reason"] != "stop" or not isinstance(text, str):
                raise Failure("incomplete response")
            return text
        except (OSError, http.client.HTTPException, ValueError, TypeError, KeyError, RecursionError) as exc:
            raise Failure("invalid or unavailable model endpoint") from exc
        finally:
            conn.close()


def solve(p: Problem, model, rounds: int) -> dict:
    trace = []
    row = {"case": p.name, "attempts": trace, "status": "exhausted"}
    try:
        examples = sample(p)
        row["samples"] = examples
        for _ in range(rounds):
            prompt = messages(p, examples, trace)
            step = {"prompt_sha256": hashlib.sha256(json.dumps(prompt).encode()).hexdigest()}
            trace.append(step)
            raw = model(prompt)
            try:
                obj = validate(p, strict_json(raw))
            except (ValueError, RecursionError):
                step.update(status="invalid", feedback="invalid proposal, follow the schema exactly")
                continue
            step["candidate"] = obj
            previous = next((s for s in trace[:-1] if s.get("candidate") == obj), None)
            if previous:
                step.update(status="duplicate", feedback=previous["feedback"])
                continue
            step.update(verify(p, obj))
            if step["status"] == "proved":
                row["status"] = "proved"
                break
    except (OSError, Failure, ValueError, RecursionError) as exc:
        row.update(status="inconclusive", error=str(exc)[:180])
    return row


def summarize(rows):
    proved = [r for r in rows if r["status"] == "proved"]
    return {
        "tasks": len(rows),
        "attempts": sum(len(r["attempts"]) for r in rows),
        "first_pass": sum(len(r["attempts"]) == 1 for r in proved),
        "proved": len(proved),
        "repaired_after_refutation": sum(
            any(s["status"] == "refuted" for s in r["attempts"]) for r in proved),
        "inconclusive": sum(r["status"] == "inconclusive" for r in rows),
        "exhausted": sum(r["status"] == "exhausted" for r in rows),
    }


def replay(p: Problem, saved: dict, rounds: int) -> dict:
    """Rebuild everything from typed proposals. Never run saved Lean or diagnostics."""
    steps = saved["attempts"]
    if not isinstance(steps, list) or not 1 <= len(steps) <= rounds:
        raise ValueError("invalid replay length")
    pending = iter(steps)

    def respond(_prompt):
        step = next(pending, None)
        if not isinstance(step, dict):
            raise Failure("missing proposal")
        return json.dumps(step.get("candidate"))

    actual = solve(p, respond, rounds)
    if (actual["status"] == "inconclusive"
            or json.dumps(actual, sort_keys=True) != json.dumps(saved, sort_keys=True)):
        raise ValueError(f"replay mismatch for {p.name}")
    return actual


def version():
    pin = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    value = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=ROOT,
                                    encoding="utf-8", timeout=30).strip()
    if not value.startswith(f"Lean (version {pin},"):
        raise Failure("unexpected Lean version")
    return pin


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--list", action="store_true")
    mode.add_argument("--live", action="store_true", help="call a local chat completions server")
    mode.add_argument("--replay", type=Path, help="reverify a JSON report without a model")
    parser.add_argument("--suite", choices=("dev", "eval"))
    parser.add_argument("--rounds", type=int, choices=range(1, 7))
    parser.add_argument("--port", type=int)
    parser.add_argument("--model")
    args = parser.parse_args(argv)
    if args.list:
        for suite, problems in (("dev", DEV), ("eval", EVAL)):
            for p in problems:
                print(suite, p.name, "CnLaw.Semantics." + p.module, p.fn)
        return 0
    try:
        saved = None
        if args.replay:
            if any(x is not None for x in (args.model, args.port, args.suite, args.rounds)):
                parser.error("replay derives its settings from the report")
            with args.replay.open("rb") as stream:
                raw = stream.read(500001)
            if len(raw) > 500000:
                raise ValueError("oversized report")
            saved = strict_json(raw)
            suite, rounds, model = saved["suite"], saved["rounds"], saved["model"]
        else:
            if not args.port or not 1 <= args.port <= 65535:
                parser.error("specify a valid --port")
            suite, rounds, model = args.suite or "dev", args.rounds or 4, args.model
        if (suite not in ("dev", "eval") or type(rounds) is not int or not 1 <= rounds <= 6
                or not isinstance(model, str) or not re.fullmatch(r"[a-zA-Z0-9_.:/-]{1,128}", model)):
            raise ValueError("invalid suite, rounds or model identifier")
        problems = DEV if suite == "dev" else EVAL
        meta = dict(schema=PROMPT_VERSION, model=model, suite=suite, rounds=rounds, lean=version(),
                    output_token_limit=OUTPUT_TOKENS,
                    modules={p.name: hashlib.sha256(p.path.read_bytes()).hexdigest() for p in problems})
        if saved is not None:
            if any(saved[k] != value for k, value in meta.items()) or len(saved["cases"]) != len(problems):
                raise ValueError("report identity mismatch")
            rows = [replay(p, r, rounds) for p, r in zip(problems, saved["cases"])]
        else:
            client = LocalModel(args.port, model)
            rows = [solve(p, client, rounds) for p in problems]
        result = dict(**meta, summary=summarize(rows), cases=rows)
        if saved is not None and json.dumps(result, sort_keys=True) != json.dumps(saved, sort_keys=True):
            raise ValueError("report differs from recomputed result")
    except (OSError, ValueError, TypeError, KeyError, RecursionError, subprocess.SubprocessError, Failure) as exc:
        parser.error(str(exc)[:240])
    sys.stdout.buffer.write((json.dumps(result, ensure_ascii=False, indent=2) + "\n").encode())
    return int(any(row["status"] != "proved" for row in rows))


if __name__ == "__main__":
    raise SystemExit(main())
