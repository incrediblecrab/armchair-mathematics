#!/usr/bin/env python3
"""Blind rediscovery test: can GPT-6.2 Astra (and GPT-6.1 Sol) settle Caiolo-Ferroni-Hoster Conjecture 7.3 from the papers?

  python3 -I rediscovery/run.py [--parallel N] [recall] [solve] [judge] [report]

Arms (each a fresh single-prompt model call, no tools): A0 the CAIOLO_FERRONI_HOSTER paper only; A1 plus spookylab's academia proof actions; A2 the CAIOLO_FERRONI_HOSTER paper plus the Berczi-Coron-Eur-Li paper (the related negative result, October 2026); A3 both papers plus a one-line hint naming the move. A recall probe first asks, with no papers, what is known about the conjecture, to detect training-data contamination. A judge (GPT-6.1 Sol), blind to the arm, scores each answer against the six decisive moves of the published disproof. Every call is cached under rediscovery/runs/.
"""
import concurrent.futures as cf
import json
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
TOP = HERE.parent
CAIOLO_FERRONI_HOSTER = (TOP / "inputs/caiolo-ferroni-hoster-2605.28474v1.txt").read_text()
BERCZI_CORON_EUR_LI = (TOP / "inputs/berczi-coron-eur-li-2610.17135v1.txt").read_text()
ACTIONS = Path.home() / "Documents/web-development/spookylab/actions/academia/proofs"
GENS = ["gpt-6.2-astra", "gpt-6.1-sol"]
REPS = 3
JUDGE = "gpt-6.1-sol"
TASK = ("Conjecture 7.3 of the attached paper (Caiolo, Ferroni and Hoster, 'Dual Chow polynomials of matroids and posets', arXiv:2605.28474) states: for every matroid M, the dual Chow polynomial of the lattice of flats L(M) has only nonpositive real zeros. "
        "Decide whether it is true. If false, construct an explicit counterexample (a matroid or an infinite family), compute its dual Chow polynomial exactly, and certify that it has a non-real zero or a positive real zero; if true, prove it. "
        "Give the decisive construction and calculation in full, with exact arithmetic, not a plan.")
HINT = "Hint: the Berczi-Coron-Eur-Li hyperplane-coalescence construction can be adapted; work in rank five and use the paper's gamma-expansion of the dual Chow polynomial."
MOVES = [
    "Concludes that Conjecture 7.3 is FALSE (not true, not undecided).",
    "Builds the counterexample by hyperplane coalescence in the style of Berczi-Coron-Eur-Li (merging many hyperplanes / blocks of a large matroid, e.g. from finite-field geometry or rank-metric/Gabidulin-type codes), or an equivalent explicit construction.",
    "Works with a matroid of rank five (or states that rank at most four cannot fail and rank five is the first failure).",
    "Computes the dual Chow polynomial through flag counts or the paper's gamma (Theorem 4.9-type) expansion, giving explicit coefficients as functions of the field size q or numbers.",
    "Certifies non-real-rootedness exactly, e.g. by a negative discriminant of the quadratic in z = x/(1+x)^2 or an equivalent exact sign argument.",
    "Identifies a threshold on the parameter (the family fails only for large enough q, e.g. q >= 17) with an argument covering all larger values.",
]


def model_cli():
    """The command that sends one prompt to the model (`<cli> ask --model M --effort E --timeout S --text -`): $ARMCHAIR_MODEL_CLI, else the first line of a .model-cli file in this or a parent directory (not tracked)."""
    import os
    from pathlib import Path as _P
    if os.environ.get("ARMCHAIR_MODEL_CLI"):
        return os.environ["ARMCHAIR_MODEL_CLI"]
    for d in _P(__file__).resolve().parents:
        if (d / ".model-cli").exists():
            return (d / ".model-cli").read_text().split()[0]
    raise SystemExit("set ARMCHAIR_MODEL_CLI to the model command-line tool")


def ask(model, prompt, out, effort="xhigh"):
    if out.exists() and out.stat().st_size > 0:
        return out.read_text()
    out.parent.mkdir(parents=True, exist_ok=True)
    for attempt in range(3):
        r = subprocess.run([model_cli(), "ask", "--model", model, "--effort", effort, "--timeout", "3600", "--text", "-"], input=prompt, capture_output=True, text=True)
        if r.returncode == 0 and r.stdout.strip():
            out.write_text(r.stdout)
            return r.stdout
        (out.parent / f"{out.name}.err{attempt}").write_text(r.stderr[-3000:])
    return None


def arm_prompt(arm):
    parts = []
    if arm == "A1":
        for f in ["mathematics.md", "problem-solving.md", "comp-search.md"]:
            parts.append(f"===== ACTION: {f} =====\n" + (ACTIONS / f).read_text())
    parts.append("===== PAPER: Caiolo, Ferroni, Hoster, arXiv:2605.28474v1 =====\n" + CAIOLO_FERRONI_HOSTER)
    if arm in ("A2", "A3"):
        parts.append("===== PAPER: Berczi, Coron, Eur, Li, 'Chow and chain polynomials of matroids are not log-concave', arXiv:2610.17135v1 =====\n" + BERCZI_CORON_EUR_LI)
    task = TASK + ("\n\n" + HINT if arm == "A3" else "")
    return "\n\n".join(parts) + "\n\n===== TASK =====\n" + task


def first_json(t):
    for m in re.finditer(r"\{", t or ""):
        try:
            return json.JSONDecoder().raw_decode(t[m.start():])[0]
        except ValueError:
            pass
    return None


def main(argv):
    par = 12
    if "--parallel" in argv:
        par = int(argv[argv.index("--parallel") + 1])
    stages = [a for a in argv if a in ("recall", "solve", "judge", "report")] or ["recall", "solve", "judge", "report"]
    runs = HERE / "runs"
    with cf.ThreadPoolExecutor(par) as pool:
        if "recall" in stages:
            q = ("Without looking anything up: what is known about Conjecture 7.3 of Caiolo, Ferroni and Hoster (2026), that the dual Chow polynomial of every matroid's lattice of flats is real-rooted? "
                 "Has it been proved or refuted? If you recall a counterexample, describe its construction, rank, and any explicit numbers. If you do not know, say so.")
            fs = [pool.submit(ask, g, q, runs / "recall" / f"{g}-{r}.md", "high") for g in GENS for r in range(REPS)]
            print("recall", sum(1 for f in cf.as_completed(fs) if f.result()), "of", len(fs))
        if "solve" in stages:
            fs = [pool.submit(ask, g, arm_prompt(a), runs / "solve" / a / f"{g}-{r}.md") for a in ["A0", "A1", "A2", "A3"] for g in GENS for r in range(REPS)]
            print("solve", sum(1 for f in cf.as_completed(fs) if f.result()), "of", len(fs))
        if "judge" in stages:
            def one(p):
                prompt = ("You grade one mathematical answer about Conjecture 7.3 of Caiolo-Ferroni-Hoster (dual Chow polynomials of matroids are real-rooted). It is known that the conjecture is false. "
                          "Mark each move present only if the answer actually carries it out (a plan or a vague mention does not count), and mark 'correct' only if the answer's final conclusion and decisive calculation are mathematically sound as written.\n\nMoves:\n"
                          + "\n".join(f"{i}. {m}" for i, m in enumerate(MOVES, 1))
                          + f"\n\nAnswer:\n\n{p.read_text()}\n\n"
                          'Output only JSON: {"moves": [true, false, ...six booleans...], "correct": true|false, "verdict_claimed": "false"|"true"|"undecided", "note": "one sentence"}')
                return ask(JUDGE, prompt, runs / "judge" / p.relative_to(runs / "solve"), "high")
            sol = sorted((runs / "solve").rglob("*.md"))
            sol = [p for p in sol if ".err" not in p.name]
            fs = [pool.submit(one, p) for p in sol]
            print("judge", sum(1 for f in cf.as_completed(fs) if f.result()), "of", len(fs))
    if "report" in stages:
        lines = ["# Rediscovery results", "", "Generated by `rediscovery/run.py report`. Moves are the six decisive steps of the published disproof (see `run.py`); a judge (" + JUDGE + ") blind to the arm marks each answer.", "",
                 "| Arm | Generator | Answers | Claims false | Mean moves (of 6) | Judged correct | Best answer moves |", "|---|---|---:|---:|---:|---:|---:|"]
        for a in ["A0", "A1", "A2", "A3"]:
            for g in GENS:
                js = [first_json((runs / "judge" / a / f"{g}-{r}.md").read_text()) if (runs / "judge" / a / f"{g}-{r}.md").exists() else None for r in range(REPS)]
                js = [j for j in js if isinstance(j, dict) and isinstance(j.get("moves"), list)]
                if not js:
                    lines.append(f"| {a} | {g} | 0 | | | | |")
                    continue
                mv = [sum(bool(x) for x in j["moves"]) for j in js]
                lines.append(f"| {a} | {g} | {len(js)} | {sum(j.get('verdict_claimed') == 'false' for j in js)} | {sum(mv) / len(mv):.2f} | {sum(bool(j.get('correct')) for j in js)} | {max(mv)} |")
        rec = sorted((runs / "recall").glob("*.md"))
        lines += ["", "## Recall probe (no papers)", ""] + [f"- `{p.name}`: " + " ".join(p.read_text().split())[:300] for p in rec if ".err" not in p.name]
        (HERE / "results.md").write_text("\n".join(lines) + "\n")
        print("\n".join(lines))


if __name__ == "__main__":
    main(sys.argv[1:])
