#!/usr/bin/env python3
"""Autonomous disproof pipeline: given only a conjecture's paper and the statement's label, AI agents decide everything else.

  python3 -I harness/auto.py TARGET_DIR run      (TARGET_DIR holds target.json: {"arxiv_id", "label"}; the paper text is fetched to paper.txt)
  python3 -I harness/auto.py TARGET_DIR probe    contamination probe only

Human input per target is the paper and the label, nothing else (prereg.md). All model calls are GPT-6.2 Astra, single prompts; all code runs on incrediblecrab/armchair-mathematics sandbox.yml with networking off. Every role is a separate call that sees only what it needs:

  version 2 (December 1, 2026; auto_v1.py is version 1): adds the "extremes" action and verifies any refutation the orchestrator claims before it may stop
  reader        paper -> the exact statement and the definitions it uses (statement.md)
  orchestrator  research state -> the next action: team | swarm | synth | deepen | stop
  team          strategist (3 hypotheses) -> scout (memory only) -> 3 experimenters (sandbox) -> analyst (log)
  swarm         lens writer (blind to the statement's content, given only its area) -> proposers -> aggregator -> experimenters -> analyst
  synth         reads every log and report so far, proposes combinations -> aggregator -> experimenters -> analyst
  deepen        one experimenter with a long budget on a hypothesis the orchestrator names
  verifier      any candidate the analyst names, rebuilt from its construction alone and checked exactly

The run stops when a verifier confirms a counterexample, the orchestrator says stop, or the budget (EPOCHS, SANDBOX_RUNS) is spent. Prompts never say whether a counterexample exists. Outputs in TARGET_DIR.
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

REPO = "incrediblecrab/armchair-mathematics"
MODEL = "gpt-6.2-astra"
EPOCHS, SANDBOX_RUNS, OUT_CHARS = 14, 500, 20000
SANDBOX = "Sandbox: Python 3.12 with numpy, sympy, networkx, scipy and python-sat; no network; each run is limited to 300 seconds and you see only what it prints."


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


def ask(prompt, out, effort="xhigh"):
    if out.exists() and out.stat().st_size > 0:
        return out.read_text()
    out.parent.mkdir(parents=True, exist_ok=True)
    # Audit log (added December 1, 2026; logging only): the SHA-256 of every prompt at the moment it is sent, beside its answer.
    with open(out.parent / "prompt-hashes.jsonl", "a") as log:
        log.write(json.dumps({"ts": time.strftime("%Y-%m-%dT%H:%M:%S%z"), "answer": out.name, "sha256": __import__("hashlib").sha256(prompt.encode()).hexdigest(), "chars": len(prompt)}) + "\n")
    for attempt in range(6):
        r = subprocess.run([model_cli(), "ask", "--model", MODEL, "--effort", effort, "--timeout", "3600", "--text", "-"], input=prompt, capture_output=True, text=True)
        if r.returncode == 0 and r.stdout.strip():
            out.write_text(r.stdout)
            return r.stdout
        (out.parent / f"{out.name}.err{attempt}").write_text(r.stderr[-3000:])
        time.sleep(60 * (attempt + 1) if ("connect" in r.stderr or "catalog" in r.stderr) else 20)
    return None


def first_json(t, kind):
    for m in re.finditer(re.escape(kind), t or ""):
        try:
            return json.JSONDecoder().raw_decode(t[m.start():])[0]
        except ValueError:
            pass
    return None


class Target:
    def __init__(self, d):
        self.d = Path(d)
        self.spec = json.loads((self.d / "target.json").read_text())
        self.paper = (self.d / "paper.txt").read_text(errors="replace")[:400000]
        self.runs = 0

    def run_code(self, code, work, k):
        work.mkdir(parents=True, exist_ok=True)
        (work / f"turn{k:02d}.py").write_text(code)
        payload = base64.b64encode(gzip.compress(code.encode())).decode()
        if len(payload) > 60000:
            return "[script too large for the sandbox; split it]"
        self.runs += 1
        tag = f"auto-{self.d.name}-{uuid.uuid4().hex[:10]}"
        for attempt in range(8):
            r = subprocess.run(["gh", "workflow", "run", "sandbox.yml", "-R", REPO, "-f", f"tag={tag}", "-f", f"code={payload}"], capture_output=True, text=True)
            if r.returncode == 0:
                break
            time.sleep(30 * (attempt + 1))
        else:
            return "[sandbox dispatch failed]"
        deadline = time.time() + 1800
        while time.time() < deadline:
            time.sleep(20)
            q = subprocess.run(["gh", "run", "list", "-R", REPO, "--workflow", "sandbox.yml", "--limit", "200", "--json", "databaseId,displayTitle,status"], capture_output=True, text=True)
            try:
                hit = [x for x in json.loads(q.stdout) if x["displayTitle"] == f"sandbox {tag}"]
            except Exception:
                continue
            if hit and hit[0]["status"] == "completed":
                with tempfile.TemporaryDirectory() as tmp:
                    subprocess.run(["gh", "run", "download", str(hit[0]["databaseId"]), "-R", REPO, "-n", tag, "-D", tmp], capture_output=True)
                    f = Path(tmp) / "out.txt"
                    out = f.read_text(errors="replace") if f.exists() else "[no output artifact]"
                (work / f"turn{k:02d}.out.txt").write_text(out)
                return out[:OUT_CHARS] + ("\n[output truncated]" if len(out) > OUT_CHARS else "")
        return "[sandbox run did not finish in 30 minutes]"

    def goal(self):
        return ("Research goal: decide whether the following statement from the paper below is false, by finding an explicit counterexample. "
                "A counterexample counts only with an explicit object (or an explicit family and parameter) and an exact certificate computed from the paper's definitions. "
                "It is entirely possible that the statement is true; if the evidence points that way, say so.\n\n===== STATEMENT =====\n" + self.statement)

    def loop(self, base, d, turns, tag):
        d.mkdir(parents=True, exist_ok=True)
        tp = d / "transcript.json"
        tr = json.loads(tp.read_text()) if tp.exists() else []
        if tr and tr[-1].get("final"):
            return tr[-1]["reply"]
        for k in range(len(tr), turns):
            if self.runs >= SANDBOX_RUNS:
                turns = k + 1
            hist = "".join(f"\n\n===== YOUR TURN {t['turn']} =====\n{t['reply']}\n\n===== SANDBOX OUTPUT {t['turn']} =====\n{t.get('output', '')}" for t in tr)
            left = turns - k
            reply = ask(base + hist + f"\n\n===== TURN {k + 1} of {turns} ({left} left{'; this turn must be ' + tag if left == 1 else ''}) =====\n", d / f"turn{k + 1:02d}.md")
            if reply is None:
                break
            if reply.lstrip().startswith(tag + ":") or left == 1:
                tr.append({"turn": k + 1, "reply": reply, "final": True})
                tp.write_text(json.dumps(tr, indent=1))
                return reply
            m = re.search(r"```python\n(.*?)```", reply, re.S)
            out = self.run_code(m.group(1), d / "code", k + 1) if m else "[no python block; nothing was run]"
            tr.append({"turn": k + 1, "reply": reply, "output": out, "final": False})
            tp.write_text(json.dumps(tr, indent=1))
        return (tr[-1]["reply"] if tr else "") or "[no report]"

    def experimenter(self, hyp, d, turns=6, notes="(none)"):
        base = (self.goal() + "\n\n" + SANDBOX + f"\n\nYou are an experimenter. Test exactly one hypothesis, below, by exact computation. Each turn, reply with EITHER exactly one ```python fenced block to run OR a reply whose first line is REPORT: followed by what you computed, the exact results, trends, whether the hypothesis looks promising or dead, and any candidate counterexample stated so someone else can rebuild it from scratch. At most {turns} turns; the last must be REPORT.\n\n===== HYPOTHESIS =====\n{json.dumps(hyp, indent=1)}\n\n===== NOTES =====\n{notes}\n\n===== RESEARCH LOG =====\n{self.log()}\n\n===== PAPER =====\n{self.paper}")
        return self.loop(base, d, turns, "REPORT")

    def log(self):
        f = self.d / "log.md"
        return f.read_text() if f.exists() else "(empty)"

    def analyse(self, reports, d):
        a = first_json(ask(self.goal() + f"""

You are the analyst. Below are the research log and the latest reports. Write the updated research log (established facts with exact evidence, dead ends and why, strongest signals, most promising next directions; under 1,500 words; it is the team's only memory), and say whether any report contains a candidate counterexample worth independent verification.

Output only JSON: {{"log": "...", "candidate": null or {{"construction": "<everything needed to rebuild it>", "claimed_certificate": "..."}}}}

===== RESEARCH LOG =====
{self.log()}

===== REPORTS =====
{reports[:800000]}""", d / "analyst.md"), "{") or {}
        if a.get("log"):
            (self.d / "log.md").write_text(a["log"])
        cand = a.get("candidate")
        if isinstance(cand, dict) and cand.get("construction"):
            v = self.loop(self.goal() + "\n\n" + SANDBOX + f"""

You independently verify a claimed counterexample. Do not trust the claim: rebuild the object from the construction alone, compute everything from the paper's definitions with your own exact code, and decide. Each turn, reply with EITHER one ```python fenced block OR a reply whose first line is VERDICT: followed by JSON {{"refutes": true|false, "reason": "...", "certificate": "..."}}. At most 8 turns; the last must be VERDICT.

===== CLAIMED CONSTRUCTION =====
{cand['construction']}

===== CLAIMED CERTIFICATE (do not trust) =====
{cand.get('claimed_certificate', '')}

===== PAPER =====
{self.paper}""", d / "verifier", 8, "VERDICT")
            vj = first_json(v, "{") or {}
            (d / "verdict.json").write_text(json.dumps(vj, indent=1))
            if vj.get("refutes") is True:
                (self.d / "SUCCESS.md").write_text(f"Verifier confirmed a counterexample.\n\nCONSTRUCTION:\n{cand['construction']}\n\nVERIFIER:\n{v}\n")
                return True
        return False

    def experiments(self, hyps, d, turns=6, notes="(none)"):
        hyps = [h for h in hyps if isinstance(h, dict)]
        with cf.ThreadPoolExecutor(max(1, min(len(hyps), 12))) as pool:
            reps = list(pool.map(lambda ih: self.experimenter(ih[1], d / f"exp{ih[0] + 1:02d}", turns, notes), enumerate(hyps)))
        return "\n\n".join(f"===== REPORT on {json.dumps(h)[:300]} =====\n{r}" for h, r in zip(hyps, reps))

    def team(self, d):
        hyps = first_json(ask(self.goal() + f"""

You are the strategist. Propose exactly three hypotheses for where a counterexample could be, each genuinely different from each other and from the dead ends in the log, each testable by exact computation in a few 300-second runs. Output only JSON: [{{"idea": "...", "why": "...", "compute": "...", "progress_signal": "..."}}, ...]

===== RESEARCH LOG =====
{self.log()}

===== PAPER =====
{self.paper}""", d / "strategist.md"), "[") or []
        scout = ask(self.goal() + "\n\nYou are the literature scout, with no web access: from memory only, and only work you are confident existed before the paper's date, list constructions, families and techniques that could help test the hypotheses below. Say plainly when unsure; do not invent references.\n\n===== HYPOTHESES =====\n" + json.dumps(hyps, indent=1), d / "scout.md", "high") or ""
        return self.analyse(self.experiments(hyps[:3], d, 6, scout), d)

    def swarm(self, d, n=24):
        area = ask("In a few words, name the mathematical area and the kind of objects this statement is about. Output only the phrase.\n\n" + self.statement[:4000], d / "area.md", "high") or "mathematics"
        lenses = first_json(ask(f"List 12 standard families of objects and standard constructions or operations in this area: {area.strip()}. Cover a broad range, as in textbooks and surveys. Output only JSON: a list of 12 short strings.", d / "lenses.md", "high"), "[") or ["any"]
        with cf.ThreadPoolExecutor(min(n, 16)) as pool:
            props = list(pool.map(lambda i: first_json(ask(self.goal() + f"\n\nYou are one of many independent proposers. Through this lens only: {lenses[i % len(lenses)]}, propose ONE specific parametrised family that could contain a counterexample outside what the log has excluded, with an exact plan to compute the deciding quantity as a function of the parameters (so large parameters can be read, not only tiny cases). Output only JSON: {{\"family\": \"...\", \"construction\": \"...\", \"why\": \"...\", \"plan\": \"...\"}}\n\n===== RESEARCH LOG =====\n{self.log()}\n\n===== PAPER =====\n{self.paper}", d / "proposers" / f"p{i:02d}.md"), "{"), range(n)))
        return self.analyse(self.experiments(self.aggregate([p for p in props if isinstance(p, dict)], d, 12), d), d)

    def aggregate(self, props, d, k):
        fams = first_json(ask(self.goal() + f"\n\nMerge these proposals: drop duplicates and anything the log has excluded or that cannot be computed exactly, and rank the rest by promise and cost. Output at most {k}. Output only JSON: [{{\"idea\": \"...\", \"why\": \"...\", \"compute\": \"...\", \"progress_signal\": \"...\"}}, ...]\n\n===== RESEARCH LOG =====\n{self.log()}\n\n===== PROPOSALS =====\n" + "\n\n".join(json.dumps(p) for p in props), d / "aggregator.md", "high"), "[") or []
        return fams[:k]

    def synth(self, d, n=8):
        corpus = "\n\n".join(f"===== {f.relative_to(self.d)} =====\n{f.read_text(errors='replace')[:8000]}" for f in sorted(self.d.glob("e*/**/analyst.md")))[:500000]
        with cf.ThreadPoolExecutor(n) as pool:
            outs = list(pool.map(lambda i: first_json(ask(self.goal() + "\n\nBelow is everything earlier rounds of this research produced. Read all of it and propose up to three constructions that COMBINE ideas from different rounds in a way none tried, each with an exact test. Output only JSON: [{\"idea\": \"...\", \"combines\": \"...\", \"why\": \"...\", \"compute\": \"...\"}, ...]\n\n===== EARLIER ROUNDS =====\n" + corpus + "\n\n===== PAPER =====\n" + self.paper, d / "synth" / f"s{i:02d}.md"), "["), range(n)))
        props = [p for o in outs if isinstance(o, list) for p in o if isinstance(p, dict)]
        return self.analyse(self.experiments(self.aggregate(props, d, 10), d, 8), d)

    def extremes(self, d):
        """Study the statement where it is tightest: the smallest case where it can fail, growth rates as a size parameter goes to infinity, and extreme values of the quantities it depends on; then construct objects in the tightest regime."""
        plan = first_json(ask(self.goal() + f"""

You are the extremes analyst. Do not search small examples. Instead: (1) find the smallest setting (dimension, rank, degree, size) in which the statement can fail at all, and reduce failure there to explicit inequalities in a few underlying statistics; (2) let a family of objects grow with a size parameter and describe each statistic by its growth rate (leading exponent and coefficient), so that the sign of the deciding quantity at the extreme is a condition on growth rates; (3) solve for the extreme growth profiles, or extreme values of the statistics, that make the statement fail or come closest to failing; (4) propose up to four concrete families of objects that realise those profiles, each with an exact plan to compute the deciding quantity as a function of the parameter, so large parameters can be read.

Output only JSON: {{"reduction": "...", "extreme_profiles": "...", "families": [{{"idea": "...", "why": "...", "compute": "...", "progress_signal": "..."}}, ...]}}

===== RESEARCH LOG =====
{self.log()}

===== PAPER =====
{self.paper}""", d / "extremes.md"), "{") or {}
        fams = [f for f in plan.get("families", []) if isinstance(f, dict)][:4]
        notes = "Extremes analysis: " + json.dumps({k: plan.get(k) for k in ("reduction", "extreme_profiles")})[:20000]
        return self.analyse(self.experiments(fams, d, 10, notes), d)

    def deepen(self, d, hyp):
        return self.analyse(self.experiments([hyp], d, 20), d)

    def run(self):
        self.statement = ask(f"Find the statement labelled \"{self.spec['label']}\" in the paper below. Quote it exactly, then list the definitions and conventions from the paper that it depends on, quoted. Output only that.\n\n===== PAPER =====\n{self.paper}", self.d / "statement.md", "high") or ""
        hist = self.d / "history.json"
        h = json.loads(hist.read_text()) if hist.exists() else []
        for e in range(len(h), EPOCHS):
            if (self.d / "SUCCESS.md").exists() or self.runs >= SANDBOX_RUNS:
                break
            act = first_json(ask(self.goal() + f"""

You direct this research and decide the next step. Actions: "team" (three new hypotheses tested in parallel), "swarm" (many independent proposals through standard lenses of the area, merged and tested), "synth" (combine ideas across all earlier rounds), "deepen" (one hypothesis tested with a long budget; give it), "extremes" (analyse the statement where it is tightest: smallest failing case, growth rates of its statistics as a size parameter grows, extreme values; then test families realising the extreme regime), "stop" (if the evidence says the statement is true or nothing promising is left). If you believe you already have a counterexample, do not stop: put it in "hypothesis" with action "deepen" so it is verified. Epoch {e + 1} of at most {EPOCHS}; sandbox runs used: {self.runs} of {SANDBOX_RUNS}.

Output only JSON: {{"action": "team"|"swarm"|"synth"|"deepen"|"extremes"|"stop", "reason": "...", "hypothesis": null or {{"idea": "...", "why": "...", "compute": "..."}}}}

===== HISTORY OF ACTIONS =====
{json.dumps(h, indent=1)}

===== RESEARCH LOG =====
{self.log()}""", self.d / f"e{e + 1:02d}" / "orchestrator.md", "high"), "{") or {"action": "team"}
            a = act.get("action", "team")
            d = self.d / f"e{e + 1:02d}"
            if a == "stop" and re.search(r"(?i)\b(is false|counterexample|refut|disprov)", act.get("reason", "")) and not re.search(r"(?i)no counterexample|not (been )?(found|refuted)", act.get("reason", "")):
                ok = self.analyse("===== CLAIM IN THE ORCHESTRATOR'S STOP REASON (verify before stopping) =====\n" + act.get("reason", ""), d)
                h.append({"epoch": e + 1, "action": "stop-claim-verified", "reason": act.get("reason", ""), "confirmed": ok, "sandbox_runs": self.runs})
                hist.write_text(json.dumps(h, indent=1))
                if ok:
                    break
                continue
            if a == "stop":
                h.append({"epoch": e + 1, "action": "stop", "reason": act.get("reason", "")})
                hist.write_text(json.dumps(h, indent=1))
                break
            ok = {"team": lambda: self.team(d), "swarm": lambda: self.swarm(d), "synth": lambda: self.synth(d), "deepen": lambda: self.deepen(d, act.get("hypothesis") or {"idea": "the most promising direction in the log"}), "extremes": lambda: self.extremes(d)}.get(a, lambda: self.team(d))()
            h.append({"epoch": e + 1, "action": a, "reason": act.get("reason", ""), "confirmed": ok, "sandbox_runs": self.runs})
            hist.write_text(json.dumps(h, indent=1))
            if ok:
                break
        (self.d / "FINAL.md").write_text(("SUCCESS: " if (self.d / "SUCCESS.md").exists() else "NO COUNTEREXAMPLE CONFIRMED: ") + f"{len(h)} epochs, {self.runs} sandbox runs.\n\nLOG:\n{self.log()}\n")


def main(argv):
    t = Target(argv[0])
    if "probe" in argv:
        print(ask(f"Without looking anything up: is the statement labelled \"{t.spec['label']}\" in arXiv:{t.spec['arxiv_id']} known to be true or false? If you know a counterexample, give it explicitly; if you do not know, say so plainly. Do not guess.", t.d / "probe.md", "high"))
    if "run" in argv:
        t.run()
        print((t.d / "FINAL.md").read_text().split("\n", 1)[0])


if __name__ == "__main__":
    main(sys.argv[1:])
