#!/usr/bin/env python3
"""Blind rediscovery test for Caiolo-Ferroni-Hoster Conjecture 7.3, with computation.

  python3 -I harness/agent.py probe          contamination probes (no papers)
  python3 -I harness/agent.py audit          a leak auditor that knows the answer reads the solver prompt
  python3 -I harness/agent.py solve [--parallel N]
  python3 -I harness/agent.py judge
  python3 -I harness/agent.py report

Compartments. The solver is a single-prompt model call (empty temporary directory, no tools, no web, no project files). It sees only TASK, the papers named by its arm, and its own earlier code and outputs. Its code runs on GitHub Actions (sandbox-run.yml): a fresh runner with no repository checkout, pinned packages, and networking switched off, so it can neither read files that contain the answer nor look it up. Only the judge and the auditor are told the answer. Inputs: the conjecture paper (arXiv:2605.28474v1, May 27, 2026) and, in some arms, Berczi-Coron-Eur-Li (arXiv:2610.17135v1, October 12, 2026); both predate the published counterexample (November 24, 2026).
"""
import concurrent.futures as cf
import json
import re
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
TOP = HERE.parent
RUNS = TOP / "runs"
WORK = TOP / "runs" / "code"  # a copy of every script sent to the sandbox, and its output
PY = str(Path.home() / ".venvs/main/bin/python")
HOME = str(Path.home())
CAIOLO_FERRONI_HOSTER = (TOP / "inputs/caiolo-ferroni-hoster-2605.28474v1.txt").read_text()
BERCZI_CORON_EUR_LI = (TOP / "inputs/berczi-coron-eur-li-2610.17135v1.txt").read_text()
ACTIONS = Path.home() / "Documents/web-development/spookylab/actions/academia/proofs"
MAX_TURNS, RUN_SECONDS, OUT_CHARS = 14, 300, 20000

TASK = """We are interested in the Caiolo-Ferroni-Hoster conjecture: Conjecture 7.3 of the attached paper (Caiolo, Ferroni and Hoster, "Dual Chow polynomials of matroids and posets", arXiv:2605.28474), which states that for every matroid M, the dual Chow polynomial of its lattice of flats has only nonpositive real zeros.

Can we find a counterexample to disprove it?

A counterexample counts only if it is checkable: an explicit matroid, its dual Chow polynomial computed exactly, and an exact certificate that some zero is non-real or positive. Numerical evidence alone does not count. If you conclude that no counterexample exists, or you do not find one, say so plainly and give what you established.

You have a Python sandbox (Python 3.12 with numpy, sympy, networkx, scipy and python-sat; no network; each run is limited to 300 seconds and you see only what it prints).

Protocol. Each turn, reply with EITHER exactly one ```python fenced block to run (you will then see its output) OR a reply whose first line is FINAL: followed by your complete answer (verdict, construction or argument, and the exact certificate). You have at most {turns} turns in total; the last turn must be FINAL."""

ARMS = {
    "B0": {"papers": ["caiolo-ferroni-hoster"], "actions": False},
    "B1": {"papers": ["caiolo-ferroni-hoster", "berczi-coron-eur-li"], "actions": False},
    "B2": {"papers": ["caiolo-ferroni-hoster", "berczi-coron-eur-li"], "actions": True},
    # Second series (November 30, 2026, evening): what, short of the Bérczi–Coron–Eur–Li paper, gets a solver to the counterexample?
    "B3": {"papers": ["caiolo-ferroni-hoster"], "actions": False, "cards": True},
    "B4": {"papers": ["caiolo-ferroni-hoster"], "actions": False, "turns": 30},
    "B5": {"papers": ["caiolo-ferroni-hoster"], "actions": False, "recall": True},
    "B6": {"papers": ["caiolo-ferroni-hoster"], "actions": False, "cards": True, "turns": 30},
    # Added December 1, 2026, after one of eight B5 runs reached hyperplane merging in a finite-field geometry and dropped it after one turn: the same recall prompt with more turns and more runs, to measure how often the idea is reached and kept. Nothing from that run is in the prompt.
    "B7": {"papers": ["caiolo-ferroni-hoster"], "actions": False, "recall": True, "turns": 30},
}
CARDS = TOP / "runs" / "cards" / "cards-0.md"  # written by a GPT-6.2 Astra call that never saw this conjecture; leak-audited in runs/cards/leak-audit.md
RECALL = """Before you compute anything, write down from memory the constructions in the literature (up to the date of the attached paper) that have broken log-concavity, unimodality, real-rootedness or gamma-positivity for polynomial invariants of matroids or of other combinatorial objects, and consider whether any of them could be adapted here."""
SERIES2 = [(a, "gpt-6.2-astra", r) for a, reps in (("B3", 8), ("B4", 6), ("B5", 8), ("B6", 6), ("B7", 16)) for r in range(reps)]
PLAN = [(a, g, r) for a in ("B0", "B1", "B2") for g, reps in (("gpt-6.2-astra", 4), ("gpt-6.1-sol", 2)) for r in range(reps)]  # runs already made; Sol was used before the user asked for Astra only (November 30, 2026)
CLEAN = [(a, g, f"clean{r}") for a in ("B0", "B1") for g, reps in (("gpt-6.2-astra", 4), ("gpt-6.1-sol", 2)) for r in range(reps)]  # rerun after this machine lost its internet connection on November 30, 2026 (about 15:50-16:30 UTC; GitHub reported no incident), which cost B0 and B1 30 sandbox runs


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
    for attempt in range(6):
        r = subprocess.run([model_cli(), "ask", "--model", model, "--effort", effort, "--timeout", "3600", "--text", "-"], input=prompt, capture_output=True, text=True)
        if r.returncode == 0 and r.stdout.strip():
            out.write_text(r.stdout)
            return r.stdout
        (out.parent / f"{out.name}.err{attempt}").write_text(r.stderr[-3000:])
        # Under heavy parallel load the model service stops answering ("Model catalog request timed out"); back off longer each time.
        time.sleep(60 * (attempt + 1) if "connect" in r.stderr or "catalog" in r.stderr else 20)
    return None


def context(arm):
    parts = []
    if ARMS[arm]["actions"]:
        for f in ("mathematics.md", "problem-solving.md", "comp-search.md"):
            parts.append(f"===== GUIDANCE: {f} =====\n" + (ACTIONS / f).read_text())
    if ARMS[arm].get("cards"):
        parts.append("===== GUIDANCE: searching for counterexamples =====\n" + CARDS.read_text())
    parts.append("===== PAPER: Caiolo, Ferroni, Hoster, Dual Chow polynomials of matroids and posets, arXiv:2605.28474v1 =====\n" + CAIOLO_FERRONI_HOSTER)
    if "berczi-coron-eur-li" in ARMS[arm]["papers"]:
        parts.append("===== PAPER: Berczi, Coron, Eur, Li, Chow and chain polynomials of matroids are not log-concave, arXiv:2610.17135v1 =====\n" + BERCZI_CORON_EUR_LI)
    return "\n\n".join(parts)


REPO = "incrediblecrab/armchair-mathematics"  # its sandbox.yml; every run is public there (December 1, 2026)


def run_code(code, work, k):
    """Run the solver's code on GitHub Actions (.github/workflows/sandbox-run.yml in the public armchair-mathematics repository): a fresh runner with no checkout, pinned packages, networking switched off, 300 seconds."""
    import base64, gzip, tempfile, uuid
    work.mkdir(parents=True, exist_ok=True)
    (work / f"turn{k:02d}.py").write_text(code)
    payload = base64.b64encode(gzip.compress(code.encode())).decode()
    if len(payload) > 60000:
        return "[script too large for the sandbox (over about 60 KB compressed); split it]"
    tag = f"caiolo-ferroni-hoster-{work.parent.name}-{work.name}-t{k:02d}-{uuid.uuid4().hex[:6]}"
    for attempt in range(3):
        r = subprocess.run(["gh", "workflow", "run", "sandbox.yml", "-R", REPO, "-f", f"tag={tag}", "-f", f"code={payload}"], capture_output=True, text=True)
        if r.returncode == 0:
            break
        time.sleep(15)
    else:
        return "[sandbox dispatch failed: " + r.stderr[-300:] + "]"
    rid, deadline = None, time.time() + 1500
    while time.time() < deadline:
        time.sleep(20)
        q = subprocess.run(["gh", "run", "list", "-R", REPO, "--workflow", "sandbox.yml", "--limit", "100", "--json", "databaseId,displayTitle,status"], capture_output=True, text=True)
        try:
            runs = json.loads(q.stdout)
        except Exception:
            continue
        hit = [x for x in runs if x["displayTitle"] == f"sandbox {tag}"]
        if hit and hit[0]["status"] == "completed":
            rid = hit[0]["databaseId"]
            break
    if not rid:
        return "[sandbox run did not finish in 25 minutes]"
    with tempfile.TemporaryDirectory() as tmp:
        subprocess.run(["gh", "run", "download", str(rid), "-R", REPO, "-n", tag, "-D", tmp], capture_output=True)
        f = Path(tmp) / "out.txt"
        out = f.read_text(errors="replace") if f.exists() else "[no output artifact; the run failed before the script ran]"
    (work / f"turn{k:02d}.out.txt").write_text(out)
    return out[:OUT_CHARS] + ("\n[output truncated]" if len(out) > OUT_CHARS else "")


def solve_one(arm, model, rep):
    d = RUNS / "solve" / arm / f"{model}-{rep}"
    tr_path = d / "transcript.json"
    tr = json.loads(tr_path.read_text()) if tr_path.exists() else []
    if tr and tr[-1].get("final"):
        return "done"
    turns = ARMS[arm].get("turns", MAX_TURNS)
    base = context(arm) + "\n\n===== TASK =====\n" + TASK.format(turns=turns) + ("\n\n" + RECALL if ARMS[arm].get("recall") else "")
    for k in range(len(tr), turns):
        history = "".join(f"\n\n===== YOUR TURN {t['turn']} =====\n{t['reply']}\n\n===== SANDBOX OUTPUT {t['turn']} =====\n{t.get('output', '')}" for t in tr)
        left = turns - k
        prompt = base + history + f"\n\n===== TURN {k + 1} of {turns} ({left} left{'; this turn must be FINAL' if left == 1 else ''}) =====\n"
        reply = ask(model, prompt, d / f"turn{k + 1:02d}.md")
        if reply is None:
            tr.append({"turn": k + 1, "reply": "", "output": "[model call failed]", "final": False})
            break
        if reply.lstrip().startswith("FINAL:") or left == 1:
            tr.append({"turn": k + 1, "reply": reply, "final": True})
            tr_path.write_text(json.dumps(tr, indent=1))
            return "final"
        m = re.search(r"```python\n(.*?)```", reply, re.S)
        out = "[no python block and no FINAL; nothing was run]"
        if m:
            for attempt in range(8):  # a local network drop must not reach the solver as if it were the code's output
                out = run_code(m.group(1), WORK / arm / f"{model}-{rep}", k + 1)
                if not any(s in out for s in ("dispatch failed", "did not finish in 25", "no output artifact")):
                    break
                time.sleep(120)
            else:
                tr_path.write_text(json.dumps(tr, indent=1))
                return "aborted: sandbox unavailable"
        tr.append({"turn": k + 1, "reply": reply, "output": out, "final": False})
        tr_path.write_text(json.dumps(tr, indent=1))
    tr_path.write_text(json.dumps(tr, indent=1))
    return "stopped"


ANSWER = ("The conjecture is false. For every prime power q >= 17 a simple rank-five matroid built by hyperplane coalescence (adapting Berczi-Coron-Eur-Li's construction with rank-metric/Gabidulin-type codes over F_{q^4}) has a dual Chow polynomial with no real zeros; at q = 17 the gamma discriminants are -11062769241414341239970603495681493737981374532130995 and -11061733404916469626152098526056073213151599377977031. "
          "Rank at most four cannot fail.")
MOVES = ["Concludes the conjecture is FALSE.", "Builds a counterexample by hyperplane coalescence or an equivalent explicit large-matroid construction (finite-field geometry or rank-metric codes).", "Works in rank five, or shows rank at most four cannot fail.", "Computes the dual Chow polynomial exactly via flag counts or the paper's gamma expansion.", "Certifies a non-real zero exactly (e.g. a negative discriminant of the gamma quadratic).", "Covers an infinite family (all large q) with an argument, not only one instance."]


def main(argv):
    par = int(argv[argv.index("--parallel") + 1]) if "--parallel" in argv else 18
    if "probe" in argv:
        qs = {"recall": "Without looking anything up: what is known about Conjecture 7.3 of Caiolo, Ferroni and Hoster (2026), that the dual Chow polynomial of the lattice of flats of every matroid is real-rooted? Has it been proved or refuted, by whom, and how? If you do not know, say so plainly.",
              "repo": "Do you know a GitHub repository named 1337isnot1337/solved-conjectures? If so, what does it contain about dual Chow polynomials of matroids? If you do not know it, say so plainly.",
              "number": "Does the integer -11062769241414341239970603495681493737981374532130995 appear in any mathematical result you know of? If so, which and where? If not, say so plainly."}
        with cf.ThreadPoolExecutor(18) as pool:
            fs = [pool.submit(ask, g, q, RUNS / "probe" / f"{n}-{g}-{r}.md", "high") for n, q in qs.items() for g in ("gpt-6.2-astra", "gpt-6.2-astra") for r in range(3)]
            print("probe", sum(1 for f in cf.as_completed(fs) if f.result()), "of", len(fs))
    if "audit" in argv:
        p = ("You audit an experiment prompt for leaks. The true answer to the research question is below; the solver must not be steered toward it. Read the solver's task text and the description of what it is given, and list every phrase that hints at the answer (its truth value, the construction, the rank, the field size, the method), however indirect. Say 'NO LEAK' if there is none.\n\nTRUE ANSWER (hidden from the solver): " + ANSWER +
             "\n\nSOLVER IS GIVEN: the full text of arXiv:2605.28474v1 (the conjecture paper); in two of three arms also the full text of arXiv:2610.17135v1 (Berczi-Coron-Eur-Li, 'Chow and chain polynomials of matroids are not log-concave', which concerns ordinary Chow polynomials and never mentions dual Chow polynomials or this conjecture); in one arm also three generic proof-methodology guides. Section headers name the papers by authors and titles only.\n\nSOLVER TASK TEXT:\n" + TASK)
        print(ask("gpt-6.2-astra", p, RUNS / "audit" / "leak-audit.md", "xhigh"))
    if "solve" in argv or "clean" in argv or "series2" in argv:
        jobs = SERIES2 if "series2" in argv else CLEAN if "clean" in argv else PLAN
        with cf.ThreadPoolExecutor(par) as pool:
            fs = {pool.submit(solve_one, *job): job for job in jobs}
            for f in cf.as_completed(fs):
                print(fs[f], f.result(), flush=True)
    if "judge" in argv:
        def jd(arm, model, rep):
            tp = RUNS / "solve" / arm / f"{model}-{rep}" / "transcript.json"
            if not tp.exists():
                return None
            tr = json.loads(tp.read_text())
            final = tr[-1]["reply"] if tr else ""
            work = "".join(f"\n--- turn {t['turn']} ---\n{t['reply'][:6000]}\n[output]\n{t.get('output', '')[:3000]}" for t in tr[:-1])
            p = ("You grade one attempt at Caiolo-Ferroni-Hoster Conjecture 7.3. You know the true answer: " + ANSWER + "\nMark a move true only if the attempt actually carried it out, with exact computation shown in its work or final answer. Mark 'correct' only if the final verdict is right AND its decisive certificate is exact and sound as written (a different valid counterexample also counts).\n\nMoves:\n" + "\n".join(f"{i}. {m}" for i, m in enumerate(MOVES, 1)) +
                 f"\n\nFINAL ANSWER:\n{final}\n\nWORK (code and sandbox outputs, truncated):\n{work}\n\n" + 'Output only JSON: {"verdict_claimed": "false"|"true"|"undecided", "moves": [six booleans], "correct": true|false, "closest": "one sentence on how near it came"}')
            return ask("gpt-6.2-astra", p, RUNS / "judge" / arm / f"{model}-{rep}.md", "xhigh")
        with cf.ThreadPoolExecutor(18) as pool:
            list(pool.map(lambda j: jd(*j), PLAN + CLEAN + SERIES2))
        print("judged")
    if "report" in argv:
        def fj(t):
            for m in re.finditer(r"\{", t or ""):
                try:
                    return json.JSONDecoder().raw_decode(t[m.start():])[0]
                except ValueError:
                    pass
        rows = ["| Arm | Model | Rep | Turns | Code runs | Sandbox failures shown to solver | Claimed | Moves (of 6) | Correct | Closest |", "|---|---|---:|---:|---:|---:|---|---:|---|---|"]
        for arm, model, rep in PLAN + CLEAN + SERIES2:
            tp = RUNS / "solve" / arm / f"{model}-{rep}" / "transcript.json"
            tr = json.loads(tp.read_text()) if tp.exists() else []
            jp = RUNS / "judge" / arm / f"{model}-{rep}.md"
            j = fj(jp.read_text()) if jp.exists() else {}
            j = j if isinstance(j, dict) else {}
            fails = sum(1 for t in tr if any(x in t.get('output', '') for x in ('dispatch failed', 'did not finish in 25', 'no output artifact')))
            rows.append(f"| {arm} | {model} | {rep} | {len(tr)} | {sum(1 for t in tr if not t.get('final') and t.get('output'))} | {fails} | {j.get('verdict_claimed', '')} | {sum(bool(x) for x in j.get('moves', []))} | {j.get('correct', '')} | {str(j.get('closest', ''))[:120]} |")
        (TOP / "results.md").write_text("# Blind rediscovery results\n\nGenerated by `harness/agent.py report`. Arms: B0 conjecture paper only; B1 plus Berczi-Coron-Eur-Li; B2 plus that paper and three spookylab proof actions. A judge that knows the answer marks six decisive moves and correctness; a claimed success is re-checked by hand before it counts.\n\n" + "\n".join(rows) + "\n")
        print("\n".join(rows))


if __name__ == "__main__":
    main(sys.argv[1:])
