#!/usr/bin/env python3
"""Automatic audit of a verifier-confirmed counterexample (prereg.md). A copy of ../cited-open-conjectures/audit.py (its third amendment), using this folder's drive.py. Two separate GPT-6.2 Astra calls, neither shown the run's transcripts or its verifier's certificate:

  checker      statement + construction -> an independent Python check, run on sandbox.yml (up to three attempts, each shown the last output)
  hypotheses   source paper + statement + construction -> every hypothesis or convention of the statement as its authors meant it that the witness might violate

It decides nothing; the hand check does. The cited sweep calibrated it on its first eight claims. One change from that copy, made before any run here: the hypothesis prompt describes the paper as the paper that poses the statement, not as a recent paper citing it from earlier work, because these statements are posed in the paper itself. The checker prompt is unchanged.

  python3 -I audit.py RUN...        writes audit/<run>.md (cached per call)
  python3 -I audit.py all           every targets/*/SUCCESS.md without an audit
  python3 -I audit.py report        writes audit.md
"""
import json
import re
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import drive  # noqa: E402  (remote(): sandbox.yml dispatch with the shared slot limit; auto.ask(): Astra, cached)

auto = drive.auto
OUT = HERE / "audit"


def construction(run):
    s = (HERE / "targets" / run / "SUCCESS.md").read_text()
    m = re.search(r"CONSTRUCTION:\s*(.*?)\n\s*VERIFIER:", s, re.S)
    return (m.group(1) if m else s.split("VERIFIER:")[0]).strip()


def checker(run, d):
    statement, cons = (HERE / "targets" / run / "statement.md").read_text(), construction(run)
    last = ""
    for attempt in range(3):
        prompt = ("You audit a claimed counterexample to a mathematical statement. Write ONE self-contained Python program that rebuilds the object from the construction below, from scratch, "
                  "and decides by exact computation (integers, fractions, sympy; no floating point in the deciding step) whether it violates the statement exactly as quoted, using the statement's own definitions. "
                  "Check every hypothesis of the statement on the object, not only the conclusion. Print the quantities you compute, then a last line that is exactly one of: VERDICT: REFUTES, VERDICT: DOES-NOT-REFUTE, VERDICT: UNDECIDED (with a reason). "
                  "Reply with only the program in one ```python fenced block.\n\n" + auto.SANDBOX + "\n\n===== STATEMENT =====\n" + statement + "\n\n===== CLAIMED CONSTRUCTION =====\n" + cons
                  + (f"\n\n===== YOUR PREVIOUS PROGRAM'S OUTPUT (fix it) =====\n{last[-6000:]}" if last else ""))
        ans = auto.ask(prompt, d / f"checker{attempt}.md", "xhigh") or ""
        m = re.search(r"```python\n(.*?)```", ans, re.S)
        if not m:
            last = "No ```python block in the reply."
            continue
        code = m.group(1)
        (d / f"checker{attempt}.py").write_text(code)
        outf = d / f"checker{attempt}.out.txt"
        if not outf.exists():
            outf.write_text(drive.remote(code, f"audit-{run}-{attempt}"))
        last = outf.read_text()
        v = re.findall(r"VERDICT:\s*(REFUTES|DOES-NOT-REFUTE|UNDECIDED)", last)
        if v and v[-1] != "UNDECIDED":
            return v[-1], attempt
    v = re.findall(r"VERDICT:\s*(REFUTES|DOES-NOT-REFUTE|UNDECIDED)", last)
    return (v[-1] if v else "NO-VERDICT"), 2


def hypotheses(run, d):
    base = HERE / "targets" / run.rsplit("-", 1)[0]
    paper = (base / "paper.txt").read_text(errors="replace")[:350000]
    ans = auto.ask("A search found the object below and claims it refutes the statement below, which the paper below (full text) poses. Your job is only to find reasons it might NOT refute the statement its authors meant. "
                   "List every hypothesis, standing assumption or convention of the statement or of its field that the object might violate or exploit: connectedness, simplicity, genericity, a fixed number of variables, finiteness, normalizations, the range of parameters, degenerate or trivial cases (empty, disconnected, zero, ties), and anything the paper assumes elsewhere (in its definitions section, its own proofs, or theorems it relies on) but the statement omits. "
                   "For each, say whether the object violates it. Output only JSON: {\"risks\": [{\"hypothesis\": \"...\", \"where\": \"where it is assumed\", \"violated\": \"yes|no|unclear\", \"why\": \"...\"}], \"degenerate\": true|false, \"verdict\": \"clean|suspect\", \"summary\": \"one sentence\"}"
                   "\n\n===== STATEMENT =====\n" + (HERE / "targets" / run / "statement.md").read_text() + "\n\n===== CLAIMED CONSTRUCTION =====\n" + construction(run) + "\n\n===== PAPER =====\n" + paper,
                   d / "hypotheses.md", "xhigh") or ""
    return auto.first_json(ans, "{") or {}


def audit(run):
    d = OUT / run
    d.mkdir(parents=True, exist_ok=True)
    v, att = checker(run, d)
    h = hypotheses(run, d)
    lines = [f"# Audit of {run}", "", f"Independent check on sandbox.yml: **{v}** (attempt {att + 1}).", f"Hypothesis screen: **{h.get('verdict', '?')}**, degenerate: {h.get('degenerate', '?')}. {h.get('summary', '')}", ""]
    for r in h.get("risks", []):
        if r.get("violated") in ("yes", "unclear"):
            lines.append(f"- {r.get('violated')}: {r.get('hypothesis')} ({r.get('where')}): {r.get('why')}")
    (OUT / f"{run}.md").write_text("\n".join(lines) + "\n")
    return run, v, h.get("verdict", "?")


def main(argv):
    OUT.mkdir(exist_ok=True)
    if argv[0] == "report":
        rows = []
        for f in sorted(OUT.glob("*.md")):
            t = f.read_text()
            c = re.search(r"\*\*(\S+)\*\* \(attempt", t)
            h = re.search(r"screen: \*\*(\S+)\*\*", t)
            rows.append(f"| {f.stem} | {c.group(1) if c else '?'} | {h.group(1).rstrip(',') if h else '?'} |")
        (HERE / "audit.md").write_text("# Automatic audits\n\nMade by `audit.py` (prereg.md). The hand check decides; see [hand-checks.md](hand-checks.md).\n\n| Run | Independent check | Hypothesis screen |\n|---|---|---|\n" + "\n".join(rows) + "\n")
        print("\n".join(rows))
        return
    runs = argv if argv[0] != "all" else [p.parent.name for p in sorted((HERE / "targets").glob("*/SUCCESS.md")) if not (OUT / f"{p.parent.name}.md").exists()]
    with ThreadPoolExecutor(8) as ex:
        for r in ex.map(audit, runs):
            print(*r, flush=True)


if __name__ == "__main__":
    main(sys.argv[1:])
