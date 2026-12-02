#!/usr/bin/env python3
"""Human-guided Lean formalization of the published Caiolo–Ferroni–Hoster counterexample (track B: not an AI-alone result).

  python3 -I harness/formalize.py [--agents N] [--tries T] run

Inputs given to each GPT-6.2 Astra formalizer: the conjecture paper (arXiv:2605.28474v1, fetched to inputs/), the published disproof write-up and exact verifier from 1337isnot1337/solved-conjectures (results/caiolo-ferroni-hoster/PROOF.md and verify_counterexample.py, MIT), and one stage goal. Not given: that repository's own Lean files, so this is an independent formalization. Each formalizer loops: write one Lean file importing Mathlib (Lean v4.33.1, Mathlib 0df444a360ea), compile it on this repository's lean-sandbox.yml with networking off, read the errors, revise; at most T tries. A file counts only if it compiles, contains no sorry, and #print axioms shows only propext, Classical.choice and Quot.sound. Outputs runs/<stage>-a<k>/.
"""
import base64
import concurrent.futures as cf
import gzip
import json
import re
import subprocess
import sys
import tempfile
import time
import uuid
from pathlib import Path

TOP = Path(__file__).resolve().parent.parent
REPO = "incrediblecrab/armchair-mathematics"
STAGES = {
    "s1-certificate": "Stage 1. From the published closed-form flag counts of the counterexample family (see the verifier script), define in Lean the gamma coefficients of the dual Chow polynomial and of the dual right-augmented Chow polynomial as explicit functions of q, and prove that at q = 17 their discriminants (gamma1^2 - 4 gamma0 gamma2) equal -11062769241414341239970603495681493737981374532130995 and -11061733404916469626152098526056073213151599377977031, hence are negative. State clearly in a comment which steps are definitions taken from the write-up and which are proved.",
    "s2-definitions": "Stage 2. Define, for a finite graded poset (or a finite lattice of flats of a matroid), the flag counts and the dual Chow polynomial exactly as the paper defines it, and prove in Lean the paper's reduction expressing the polynomial (and, in rank five, its gamma coefficients) from flag counts. Work in general, not for one example.",
    "s3-family": "Stage 3. Define the published counterexample family as a Mathlib matroid (or its lattice of flats) for a prime power q, and prove its flag counts equal the closed forms used in the verifier. Start with the smallest sub-results that can be proved and build up.",
}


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


def ask(prompt, out):
    if out.exists() and out.stat().st_size > 0:
        return out.read_text()
    out.parent.mkdir(parents=True, exist_ok=True)
    for attempt in range(6):
        r = subprocess.run([model_cli(), "ask", "--model", "gpt-6.2-astra", "--effort", "xhigh", "--timeout", "3600", "--text", "-"], input=prompt, capture_output=True, text=True)
        if r.returncode == 0 and r.stdout.strip():
            out.write_text(r.stdout)
            return r.stdout
        (out.parent / f"{out.name}.err{attempt}").write_text(r.stderr[-3000:])
        time.sleep(60 * (attempt + 1) if ("connect" in r.stderr or "catalog" in r.stderr) else 20)
    return None


def compile_lean(code, tag):
    payload = base64.b64encode(gzip.compress(code.encode())).decode()
    if len(payload) > 60000:
        return "[file too large for one dispatch; split it]"
    for attempt in range(8):
        if subprocess.run(["gh", "workflow", "run", "lean-sandbox.yml", "-R", REPO, "-f", f"tag={tag}", "-f", f"code={payload}"], capture_output=True).returncode == 0:
            break
        time.sleep(30 * (attempt + 1))
    deadline = time.time() + 3600
    while time.time() < deadline:
        time.sleep(30)
        q = subprocess.run(["gh", "run", "list", "-R", REPO, "--workflow", "lean-sandbox.yml", "--limit", "100", "--json", "databaseId,displayTitle,status"], capture_output=True, text=True)
        try:
            hit = [x for x in json.loads(q.stdout) if x["displayTitle"] == f"lean {tag}"]
        except Exception:
            continue
        if hit and hit[0]["status"] == "completed":
            with tempfile.TemporaryDirectory() as tmp:
                subprocess.run(["gh", "run", "download", str(hit[0]["databaseId"]), "-R", REPO, "-n", tag, "-D", tmp], capture_output=True)
                f = Path(tmp) / "out.txt"
                return f.read_text(errors="replace") if f.exists() else "[no output; the job failed before compiling]"
    return "[compile did not finish in an hour]"


def accepted(code, out):
    axioms = re.findall(r"depends on axioms: \[([^\]]*)\]", out)
    ok_axioms = axioms and all(set(a.replace(" ", "").split(",")) <= {"propext", "Classical.choice", "Quot.sound", ""} for a in axioms)
    return "[exit 0]" in out and "error" not in out.lower() and "sorry" not in code and bool(ok_axioms)


def agent(stage, k, tries):
    d = TOP / "runs" / f"{stage}-a{k}"
    d.mkdir(parents=True, exist_ok=True)
    ctx = "\n\n".join(f"===== {f.name} =====\n{f.read_text(errors='replace')[:300000]}" for f in sorted((TOP / "inputs").glob("*")) if f.is_file())
    history = ""
    for t in range(1, tries + 1):
        reply = ask(f"""You write Lean 4 against Mathlib (Lean v4.33.1, Mathlib commit 0df444a360ea). Goal:

{STAGES[stage]}

Write ONE complete Lean file that starts with `import Mathlib`, contains no `sorry`, and ends with `#print axioms` for every main theorem. It is compiled with `lake env lean` and networking off; you will see the compiler output. Prefer small, fully proved results over large unproved ones. Reply with the file in one ```lean fenced block, then one line saying what is proved.

===== SOURCES =====
{ctx}

===== YOUR EARLIER ATTEMPTS AND COMPILER OUTPUT =====
{history[-200000:] or "(none)"}""", d / f"try{t:02d}.md")
        m = re.search(r"```lean\n(.*?)```", reply or "", re.S)
        if not m:
            history += f"\n\n--- try {t}: no lean block ---"
            continue
        code = m.group(1)
        (d / f"try{t:02d}.lean").write_text(code)
        out = compile_lean(code, f"cfh-{stage}-a{k}-t{t:02d}-{uuid.uuid4().hex[:6]}")
        (d / f"try{t:02d}.out.txt").write_text(out)
        if accepted(code, out):
            (d / "ACCEPTED.lean").write_text(code)
            return stage, k, t, True
        history += f"\n\n--- try {t} file ---\n{code[-30000:]}\n--- compiler output ---\n{out[-15000:]}"
    return stage, k, tries, False


def main(argv):
    n = int(argv[argv.index("--agents") + 1]) if "--agents" in argv else 4
    tries = int(argv[argv.index("--tries") + 1]) if "--tries" in argv else 12
    jobs = [(s, k) for s in STAGES for k in range(1, n + 1)]
    with cf.ThreadPoolExecutor(len(jobs)) as pool:
        for stage, k, t, ok in pool.map(lambda j: agent(j[0], j[1], tries), jobs):
            print(stage, k, "accepted at try" if ok else "not accepted after", t, flush=True)


if __name__ == "__main__":
    main(sys.argv[1:])
