#!/usr/bin/env python3
"""Autonomous proof pipeline, version 3 (December 2, 2026): given only a neutral statement of a question and its formal Lean statement, AI agents decide everything else, and only the Lean compiler decides success.

  python3 -I harness/prove.py RUN_DIR run          RUN_DIR holds target.json: {"packet": "<dir with statement.md and formal.lean>", "kind": "decide"|"bound"}
  python3 -I harness/prove.py RUN_DIR formalize M  the separate formalizer track (M = opus | fable): formalize the run's last informal candidate, logging every gap filled

Version 3 differs from version 2 (auto.py) in what counts and what the agents may run; the search strategies are the same:

  input         no paper: statement.md (the question as posed, no history, no direction) and formal.lean (definitions, then the stubs answer_P : P and answer_notP : ¬ P, or answer : Bound κ for kind "bound")
  verifier      the Lean compiler, not a model: a ```lean block is compiled after formal.lean's definitions and the verified library; a run succeeds when a stub is proved with no sorry and no axioms beyond propext, Classical.choice and Quot.sound
  library       lemmas the agents prove cleanly accumulate in library.lean and are shown to every later call
  blueprint     (new action) an architect splits one direction into lemmas stated in Lean; provers attack them in parallel
  candidate     an informal argument the analyst judges complete is saved in candidates/ for the formalizer track

All model calls are GPT-6.2 Astra through auto.py's ask (one prompt, no tools, no web, no files); all code runs on this repository's sandbox.yml (Python) or lean-sandbox.yml (Lean) with networking off. Prompts never say whether the question has been settled or in which direction. Outputs in RUN_DIR.
"""
import base64
import fcntl
import concurrent.futures as cf
import gzip
import hashlib
import importlib.util
import json
import os
import re
import subprocess
import sys
import tempfile
import threading
import time
import uuid
from pathlib import Path

_spec = importlib.util.spec_from_file_location("auto", Path(__file__).with_name("auto.py"))
auto = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(auto)
ask, first_json, model_cli = auto.ask, auto.first_json, auto.model_cli

REPO = auto.REPO
EPOCHS, SANDBOX_RUNS, OUT_CHARS = int(os.environ.get("ARMCHAIR_EPOCHS", "40")), int(os.environ.get("ARMCHAIR_SANDBOX_RUNS", "1500")), 20000  # version 3.1 (December 3, 2026): was 14 and 500
PARALLEL = threading.BoundedSemaphore(int(os.environ.get("ARMCHAIR_PAR", "4")))
SLOTS = Path(os.environ.get("ARMCHAIR_SLOT_DIR", Path.home() / ".cache" / "armchair-prove-slots"))
NSLOTS = int(os.environ.get("ARMCHAIR_SLOTS", "8"))  # Actions jobs in flight across every prove.py process on this machine; the GitHub API quota is shared with other work


CACHE = SLOTS.parent / "armchair-prove-runs.json"
RESERVE = int(os.environ.get("ARMCHAIR_API_RESERVE", "1200"))  # GitHub API calls left untouched each hour for other work on the same account


def listing():
    """One shared view of recent sandbox and Lean runs for every prove.py process on the machine, refreshed at most every 45 seconds by whichever process gets there first (two API calls), instead of each job polling GitHub on its own (version 3.1, December 3, 2026)."""
    CACHE.parent.mkdir(parents=True, exist_ok=True)
    with open(str(CACHE) + ".lock", "w") as lk:
        fcntl.flock(lk, fcntl.LOCK_EX)
        try:
            c = json.loads(CACHE.read_text())
        except (OSError, ValueError):
            c = {"t": 0, "runs": {}}
        if time.time() - c.get("t", 0) > 45 and time.time() > c.get("pause_until", 0):
            runs, rem, reset = {}, None, None
            for wf in ("lean-sandbox.yml", "sandbox.yml"):
                r = subprocess.run(["gh", "api", "-i", f"repos/{REPO}/actions/workflows/{wf}/runs?per_page=100"], capture_output=True, text=True)
                head, _, body = r.stdout.partition("\r\n\r\n") if "\r\n\r\n" in r.stdout else r.stdout.partition("\n\n")
                m1, m2 = re.search(r"(?im)^x-ratelimit-remaining:\s*(\d+)", head), re.search(r"(?im)^x-ratelimit-reset:\s*(\d+)", head)
                if m1:
                    rem, reset = int(m1.group(1)), int(m2.group(1)) if m2 else None
                try:
                    for x in json.loads(body).get("workflow_runs", []):
                        runs[x["display_title"]] = {"id": x["id"], "status": x["status"]}
                except ValueError:
                    pass
            c = {"t": time.time(), "runs": runs or c.get("runs", {}), "remaining": rem, "reset": reset, "pause_until": (reset + 15) if (rem is not None and reset and rem < 50) else 0}
            CACHE.write_text(json.dumps(c))
        return c.get("runs", {})


def wait_for_quota():
    """Hold new GitHub calls while the account's remaining API quota is below RESERVE, until the hourly reset."""
    while True:
        listing()
        try:
            c = json.loads(CACHE.read_text())
        except (OSError, ValueError):
            return
        rem, reset = c.get("remaining"), c.get("reset")
        if rem is None or rem >= RESERVE or not reset or time.time() > reset:
            return
        time.sleep(min(300, max(30, reset - time.time() + 15)))


class Slot:
    """Hold one of NSLOTS machine-wide slots (flock on a slot file) for the life of one sandbox run."""
    def __enter__(self):
        SLOTS.mkdir(parents=True, exist_ok=True)
        while True:
            for i in range(NSLOTS):
                f = open(SLOTS / f"slot{i}", "w")
                try:
                    fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
                    self.f = f
                    return self
                except OSError:
                    f.close()
            time.sleep(15)

    def __exit__(self, *a):
        fcntl.flock(self.f, fcntl.LOCK_UN)
        self.f.close()
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(r"\b(sorry|admit|axiom|native_decide|implemented_by|extern|unsafe|macro|macro_rules|syntax|elab|elab_rules|notation|infix|infixl|infixr|prefix|postfix|run_cmd|run_tac|run_elab|import)\b|set_option\s+debug|csimp|ofReduceBool|Lean\.Elab|Lean\.Meta\.")
# The Lean runner holds this repository's Lean tree and its packages (among them google-deepmind/formal-conjectures, whose files record which problems are solved), so no Lean block that can read files, start processes or run metaprograms is compiled at all.
LEAKY = re.compile(r"#eval|#print|#exit|include_str|include_bytes|by_elab|term_elab|\b(IO|System|initialize|builtin_initialize|run_cmd|run_meta|run_elab|run_tac|elab|elab_rules|macro|macro_rules|syntax|unsafe|native_decide|implemented_by|extern)\b|\bLean\.(Elab|Meta|Environment|Compiler|IR)")
SANDBOX = ("Sandbox: you may run code. A ```python block runs as Python 3.12 with numpy, sympy, networkx, scipy and python-sat, networking off, 300 seconds. "
           "A ```lean block is compiled by Lean 4 with this repository's pinned stable Mathlib, networking off, 30 minutes, without #eval, #print, IO or metaprogramming: it is placed after the FORMAL STATEMENT's definitions and the VERIFIED LIBRARY, inside `namespace Problem`, so do not repeat `import` lines, the definitions or the library; `sorry` is allowed while exploring. You see only what the run prints or the compiler reports.")


def claude_cli():
    """The command that sends one prompt to a Claude model (`<cli> ask [--model fable] --text -`, no tools, web or files): $ARMCHAIR_CLAUDE_CLI, else the first line of a .claude-cli file in this or a parent directory (not tracked)."""
    if os.environ.get("ARMCHAIR_CLAUDE_CLI"):
        return os.environ["ARMCHAIR_CLAUDE_CLI"]
    for d in Path(__file__).resolve().parents:
        if (d / ".claude-cli").exists():
            return (d / ".claude-cli").read_text().split()[0]
    raise SystemExit("set ARMCHAIR_CLAUDE_CLI to the Claude command-line tool")


LUNA, SOL = "gpt-6-luna", "gpt-6.1-sol"


def minor(prompt, out, model):
    """A routine call that produces no mathematics (naming the area, listing generic techniques, merging proposals) goes to a faster
    OpenAI model with the same isolation (one prompt, no tools, web or files); the research itself stays on GPT-6.2 Astra (December 4, 2026)."""
    if out.exists() and out.stat().st_size > 0:
        return out.read_text()
    out.parent.mkdir(parents=True, exist_ok=True)
    with open(out.parent / "prompt-hashes.jsonl", "a") as log:
        log.write(json.dumps({"ts": time.strftime("%Y-%m-%dT%H:%M:%S%z"), "answer": out.name, "model": model, "sha256": sha(prompt), "chars": len(prompt)}) + "\n")
    for attempt in range(4):
        r = subprocess.run([model_cli(), "ask", "--model", model, "--effort", "high", "--timeout", "1800", "--text", "-"], input=prompt, capture_output=True, text=True)
        if r.returncode == 0 and r.stdout.strip():
            out.write_text(r.stdout)
            return r.stdout
        time.sleep(20 * (attempt + 1))
    return ask(prompt, out, "high")  # fall back to Astra rather than lose the step


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()


class Target:
    def __init__(self, d):
        self.d = Path(d).resolve()
        self.spec = json.loads((self.d / "target.json").read_text())
        pk = (self.d / self.spec["packet"]).resolve()
        self.statement = (pk / "statement.md").read_text()
        self.formal = (pk / "formal.lean").read_text()
        self.kind = self.spec.get("kind", "decide")
        stub = re.search(r"^theorem\s", self.formal, re.M)
        self.prefix = self.formal[:stub.start()].rstrip() + "\n"
        inputs = {"statement.md": sha(self.statement), "formal.lean": sha(self.formal), "harness": sha(Path(__file__).read_text())}
        f = self.d / "inputs.json"
        if not f.exists():
            f.write_text(json.dumps(inputs, indent=1))
        self.runs = len(list(self.d.glob("**/code/turn*.out.txt")))
        self.lock = threading.Lock()
        self.success_name = "SUCCESS.md"

    # ---------- code execution ----------
    def library(self):
        f = self.d / "library.lean"
        return f.read_text() if f.exists() else ""

    def lean_file(self, code, checks=""):
        return f"{self.prefix}\n{self.library()}\n{code}\n\n{checks}\nend Problem\n"

    def dispatch(self, workflow, payload, tag):
        wait_for_quota()
        for attempt in range(8):
            r = subprocess.run(["gh", "workflow", "run", workflow, "-R", REPO, "-f", f"tag={tag}", "-f", f"code={payload}"], capture_output=True, text=True)
            if r.returncode == 0:
                break
            time.sleep(30 * (attempt + 1))
            wait_for_quota()
        else:
            return None
        title = ("sandbox " if workflow == "sandbox.yml" else "lean ") + tag
        for _ in range(40):  # the run appears in the shared listing within a minute or two
            time.sleep(30)
            hit = listing().get(title)
            if hit:
                return hit["id"]
        return None

    def execute(self, workflow, code, limit):
        payload = base64.b64encode(gzip.compress(code.encode())).decode()
        if len(payload) > 60000:
            return "[file too large for the sandbox; shorten it]"
        with self.lock:
            self.runs += 1
        tag = f"prove-{self.d.name}-{uuid.uuid4().hex[:10]}"
        title = ("sandbox " if workflow == "sandbox.yml" else "lean ") + tag
        with PARALLEL, Slot():
            rid = self.dispatch(workflow, payload, tag)
            if rid is None:
                return "[sandbox dispatch failed]"
            deadline, seen = time.time() + limit, time.time()
            while time.time() < deadline:
                time.sleep(60 if workflow == "lean-sandbox.yml" else 30)
                hit = listing().get(title)
                if hit:
                    seen = time.time()
                    status = hit["status"]
                elif time.time() - seen > 300:  # scrolled out of the shared listing: ask for this run alone
                    wait_for_quota()
                    q = subprocess.run(["gh", "run", "view", str(rid), "-R", REPO, "--json", "status"], capture_output=True, text=True)
                    try:
                        status = json.loads(q.stdout)["status"]
                    except ValueError:
                        continue
                    seen = time.time()
                else:
                    continue
                if status != "completed":
                    continue
                wait_for_quota()
                with tempfile.TemporaryDirectory() as tmp:
                    subprocess.run(["gh", "run", "download", str(rid), "-R", REPO, "-n", tag, "-D", tmp], capture_output=True)
                    f = Path(tmp) / "out.txt"
                    return f.read_text(errors="replace") if f.exists() else "[no output artifact]"
        return "[sandbox run did not finish in time]"

    def checks_for(self, code):
        out = []
        for name in (["answer_P", "answer_notP"] if self.kind == "decide" else ["answer"]):
            if re.search(rf"^\s*(theorem|lemma)\s+{name}\b", code, re.M):
                want = {"answer_P": "P", "answer_notP": "¬ P"}.get(name)
                body = f"theorem check_{name} : {want} := {name}\n#print axioms check_{name}\n" if want else f"#check @{name}\n#print axioms {name}\n"
                out.append((name, body))
        return out

    def clean(self, out, name):
        if "[exit 0]" not in out or re.search(r"(?m)^[^\n]*: error", out) or re.search(r"declaration uses [`']sorry", out):
            return False
        shown = f"check_{name}" if self.kind == "decide" else name
        m = re.search(rf"'Problem\.{shown}' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", out)
        return bool(m) and set(a.strip() for a in (m.group(2) or "").split(",") if a.strip()) <= ALLOWED_AXIOMS

    def run_code(self, reply, work, k):
        work.mkdir(parents=True, exist_ok=True)
        py = re.search(r"```python\n(.*?)```", reply, re.S)
        ln = re.search(r"```lean4?\n(.*?)```", reply, re.S)
        if ln and (not py or ln.start() < py.start()):
            code = ln.group(1)
            if LEAKY.search(re.sub(r"--[^\n]*|/-.*?-/", "", code, flags=re.S)):
                return "[not compiled: this sandbox does not allow #eval, #print, IO, file or process access, or metaprogramming (elab, macro, syntax, run_cmd); state and prove ordinary declarations instead]"
            checks = self.checks_for(code)
            src = self.lean_file(code, "".join(c for _, c in checks))
            (work / f"turn{k:02d}.lean").write_text(src)
            out = self.execute("lean-sandbox.yml", src, 7200)
            (work / f"turn{k:02d}.out.txt").write_text(out)
            stripped = re.sub(r"--[^\n]*|/-.*?-/", "", code, flags=re.S)
            bad = [m.group(0) for m in FORBIDDEN.finditer(stripped)] + [m.group(0) for m in LEAKY.finditer(stripped)]
            for name, _ in checks:
                if self.clean(out, name) and not bad:
                    if self.kind == "bound":  # record every clean bound and keep going; the judge reads the best κ after the run
                        with open(self.d / "bounds.jsonl", "a") as f:
                            f.write(json.dumps({"file": str((work / f"turn{k:02d}.lean").relative_to(self.d)), "compiler_tail": out[-2000:]}) + "\n")
                    else:
                        (self.d / self.success_name).write_text(f"Lean accepted `{name}` with no sorry and only standard axioms.\n\nFILE: {work / f'turn{k:02d}.lean'}\n\nCOMPILER OUTPUT (tail):\n{out[-3000:]}\n")
            return out[-OUT_CHARS:] if len(out) > OUT_CHARS else out
        if py:
            (work / f"turn{k:02d}.py").write_text(py.group(1))
            out = self.execute("sandbox.yml", py.group(1), 5400)
            (work / f"turn{k:02d}.out.txt").write_text(out)
            return out[:OUT_CHARS] + ("\n[output truncated]" if len(out) > OUT_CHARS else "")
        return "[no python or lean block; nothing was run]"

    def add_lemma(self, code, d):
        """Compile a lemma on top of the library; if it compiles with no sorry and no forbidden construct, append it to library.lean."""
        stripped = re.sub(r"--[^\n]*|/-.*?-/", "", code, flags=re.S)
        if FORBIDDEN.search(stripped) or LEAKY.search(stripped):
            return "[rejected from the library: sorry or a forbidden construct]"
        d.mkdir(parents=True, exist_ok=True)
        src = self.lean_file(code)
        (d / "lemma.lean").write_text(src)
        out = self.execute("lean-sandbox.yml", src, 7200)
        (d / "lemma.out.txt").write_text(out)
        if "[exit 0]" in out and not re.search(r"(?m)^[^\n]*: error", out) and "sorry" not in out:
            with self.lock:
                with open(self.d / "library.lean", "a") as f:
                    f.write(f"\n-- from {d.relative_to(self.d)}\n{code.strip()}\n")
            return "[verified and added to the library]"
        return "[did not compile cleanly; not added]\n" + out[-4000:]

    # ---------- roles ----------
    def goal(self):
        if self.kind == "bound":
            target = ("Research goal: prove the theorem `answer` of the FORMAL STATEMENT for an explicit constant κ as large as you can, restating it as `theorem answer : <the statement with your κ as an explicit number>`. "
                      "The result counts only as a Lean 4 proof against Mathlib, with every definition kept exactly as written, that compiles with no `sorry` and depends on no axioms beyond propext, Classical.choice and Quot.sound. ")
        else:
            target = ("Research goal: settle the question below, in either direction. The answer counts only as a Lean 4 proof against Mathlib of `answer_P` or of `answer_notP` in the FORMAL STATEMENT, with every definition and theorem statement kept exactly as written, "
                      "that compiles with no `sorry` and depends on no axioms beyond propext, Classical.choice and Quot.sound. Either direction may be the true one. ")
        return (target + "Informal arguments, exact computations and proved lemmas are steps towards it. The question may be beyond reach in this budget; if the evidence points that way, say so and record exactly what you did establish.\n\n"
                "===== STATEMENT =====\n" + self.statement + "\n\n===== FORMAL STATEMENT =====\n```lean\n" + self.formal + "\n```\n\n===== VERIFIED LIBRARY (compiled cleanly; usable in Lean blocks) =====\n" + (self.library() or "(empty)"))

    def log(self):
        f = self.d / "log.md"
        return f.read_text() if f.exists() else "(empty)"

    def loop(self, base, d, turns, tag, asker=None):
        asker = asker or ask
        d.mkdir(parents=True, exist_ok=True)
        tp = d / "transcript.json"
        tr = json.loads(tp.read_text()) if tp.exists() else []
        if tr and tr[-1].get("final"):
            return tr[-1]["reply"]
        for k in range(len(tr), turns):
            if self.runs >= SANDBOX_RUNS or (self.d / self.success_name).exists():
                turns = k + 1
            hist = "".join(f"\n\n===== YOUR TURN {t['turn']} =====\n{t['reply']}\n\n===== OUTPUT {t['turn']} =====\n{t.get('output', '')}" for t in tr)
            left = turns - k
            reply = asker(base + hist + f"\n\n===== TURN {k + 1} of {turns} ({left} left{'; this turn must be ' + tag if left == 1 else ''}) =====\n", d / f"turn{k + 1:02d}.md")
            if reply is None:
                break
            if reply.lstrip().startswith(tag + ":") or left == 1:
                tr.append({"turn": k + 1, "reply": reply, "final": True})
                tp.write_text(json.dumps(tr, indent=1))
                return reply
            out = self.run_code(reply, d / "code", k + 1)
            tr.append({"turn": k + 1, "reply": reply, "output": out, "final": False})
            tp.write_text(json.dumps(tr, indent=1))
        return (tr[-1]["reply"] if tr else "") or "[no report]"

    def experimenter(self, hyp, d, turns=6, notes="(none)"):
        base = (self.goal() + "\n\n" + SANDBOX + f"\n\nYou are an experimenter. Pursue exactly one line of attack, below, by exact computation, Lean, or careful argument. Each turn, reply with EITHER exactly one ```python or ```lean fenced block to run OR a reply whose first line is REPORT: followed by what you established (exact results, proved lemmas with their Lean text if they compiled cleanly, arguments with every step), what failed and why, whether the line looks promising or dead, and, if you believe you have a complete argument for one direction, the argument in full so someone else can check it. {'A ```lean block that proves `answer_P` or `answer_notP` with no sorry settles the question.' if self.kind == 'decide' else 'A ```lean block that proves `answer` with no sorry, for your explicit κ, is recorded; a larger κ is better.'} At most {turns} turns; the last must be REPORT.\n\n===== LINE OF ATTACK =====\n{json.dumps(hyp, indent=1)}\n\n===== NOTES =====\n{notes}\n\n===== RESEARCH LOG =====\n{self.log()}")
        return self.loop(base, d, turns, "REPORT")

    def analyse(self, reports, d):
        if (self.d / "SUCCESS.md").exists():
            return True
        a = first_json(ask(self.goal() + f"""

You are the analyst. Below are the research log and the latest reports. Write the updated research log (established facts with exact evidence, proved lemmas, dead ends and why, strongest signals, most promising next directions; under 1,500 words; it is the team's only memory). Then say whether any report contains (a) a Lean lemma worth adding to the verified library (give its exact Lean text, no sorry) and (b) an informal argument that, if correct, settles the question.

Output only JSON: {{"log": "...", "lemmas": ["<lean text>", ...], "candidate": null or {{"direction": "P" | "notP" | "bound", "argument": "<the complete argument, every step>"}}}}

===== RESEARCH LOG =====
{self.log()}

===== REPORTS =====
{reports[:800000]}""", d / "analyst.md"), "{") or {}
        if a.get("log"):
            (self.d / "log.md").write_text(a["log"])
        for i, lem in enumerate(x for x in a.get("lemmas") or [] if isinstance(x, str) and x.strip()):
            self.add_lemma(lem, d / "library" / f"l{i:02d}")
        cand = a.get("candidate")
        if isinstance(cand, dict) and cand.get("argument"):
            c = self.d / "candidates"
            c.mkdir(exist_ok=True)
            (c / f"{d.name}.json").write_text(json.dumps(cand, indent=1))
            self.formalize_in_run(cand, d / "formalizer")
        return (self.d / "SUCCESS.md").exists()

    def formalize_in_run(self, cand, d):
        """An Astra Lean engineer turns a candidate argument into a Lean proof; Lean decides."""
        base = (self.goal() + "\n\n" + SANDBOX + f"\n\nYou are a Lean engineer. Below is a claimed argument for direction {cand.get('direction')}. Do not trust it: turn it into a Lean proof of the corresponding stub, lemma by lemma, and if a step is false or has a gap, say so precisely. Each turn, reply with EITHER one ```lean block OR a reply whose first line is REPORT: followed by what compiled, the exact gap or error that blocks the rest, and whether the argument is sound. At most 12 turns; the last must be REPORT.\n\n===== CLAIMED ARGUMENT (do not trust) =====\n{cand['argument']}\n\n===== RESEARCH LOG =====\n{self.log()}")
        return self.loop(base, d, 12, "REPORT")

    def experiments(self, hyps, d, turns=6, notes="(none)"):
        hyps = [h for h in hyps if isinstance(h, dict)]
        with cf.ThreadPoolExecutor(max(1, min(len(hyps), 12))) as pool:
            reps = list(pool.map(lambda ih: self.experimenter(ih[1], d / f"exp{ih[0] + 1:02d}", turns, notes), enumerate(hyps)))
        return "\n\n".join(f"===== REPORT on {json.dumps(h)[:300]} =====\n{r}" for h, r in zip(hyps, reps))

    def team(self, d):
        hyps = first_json(ask(self.goal() + f"""

You are the strategist. Propose exactly three lines of attack, each genuinely different from each other and from the dead ends in the log: for example a proof strategy for one direction, a construction for the other, a reduction to a cleaner statement, or a computation that tests a key claim. Each must make checkable progress in a few runs.{' At least one must aim to prove P and at least one must aim to prove not-P, by constructing the object that would refute P; do not let the team work on one side only.' if self.kind == 'decide' else ''} Output only JSON: [{{"idea": "...", "why": "...", "compute": "...", "progress_signal": "..."}}, ...]

===== RESEARCH LOG =====
{self.log()}""", d / "strategist.md"), "[") or []
        scout = ask(self.goal() + "\n\nYou are the literature scout, with no web access: from memory only, list established theorems, constructions and techniques that could help with the lines of attack below, and the known partial results on this question. Say plainly when unsure; do not invent references.\n\n===== LINES OF ATTACK =====\n" + json.dumps(hyps, indent=1), d / "scout.md", "high") or ""
        return self.analyse(self.experiments(hyps[:3], d, 6, scout), d)

    def swarm(self, d, n=24):
        area = minor("In a few words, name the mathematical area and the kind of objects this statement is about. Output only the phrase.\n\n" + self.statement[:4000], d / "area.md", LUNA) or "mathematics"
        lenses = first_json(minor(f"List 12 standard techniques, families of objects and constructions in this area: {area.strip()}. Cover a broad range, as in textbooks and surveys. Output only JSON: a list of 12 short strings.", d / "lenses.md", LUNA), "[") or ["any"]
        with cf.ThreadPoolExecutor(min(n, 16)) as pool:
            props = list(pool.map(lambda i: first_json(ask(self.goal() + f"\n\nYou are one of many independent proposers. Through this lens only: {lenses[i % len(lenses)]}, propose ONE specific line of attack outside what the log has excluded, with an exact plan for the first checkable step. Output only JSON: {{\"idea\": \"...\", \"why\": \"...\", \"compute\": \"...\", \"progress_signal\": \"...\"}}\n\n===== RESEARCH LOG =====\n{self.log()}", d / "proposers" / f"p{i:02d}.md"), "{"), range(n)))
        return self.analyse(self.experiments(self.aggregate([p for p in props if isinstance(p, dict)], d, 12), d), d)

    def aggregate(self, props, d, k):
        fams = first_json(minor(self.goal() + f"\n\nMerge these proposals: drop duplicates and anything the log has excluded or that has no checkable first step, and rank the rest by promise and cost. Output at most {k}. Output only JSON: [{{\"idea\": \"...\", \"why\": \"...\", \"compute\": \"...\", \"progress_signal\": \"...\"}}, ...]\n\n===== RESEARCH LOG =====\n{self.log()}\n\n===== PROPOSALS =====\n" + "\n\n".join(json.dumps(p) for p in props), d / "aggregator.md", SOL), "[") or []
        return fams[:k]

    def synth(self, d, n=8):
        corpus = "\n\n".join(f"===== {f.relative_to(self.d)} =====\n{f.read_text(errors='replace')[:8000]}" for f in sorted(self.d.glob("e*/**/analyst.md")))[:500000]
        with cf.ThreadPoolExecutor(n) as pool:
            outs = list(pool.map(lambda i: first_json(ask(self.goal() + "\n\nBelow is everything earlier rounds of this research produced. Read all of it and propose up to three lines of attack that COMBINE ideas from different rounds in a way none tried, each with a checkable first step. Output only JSON: [{\"idea\": \"...\", \"combines\": \"...\", \"why\": \"...\", \"compute\": \"...\"}, ...]\n\n===== EARLIER ROUNDS =====\n" + corpus, d / "synth" / f"s{i:02d}.md"), "["), range(n)))
        props = [p for o in outs if isinstance(o, list) for p in o if isinstance(p, dict)]
        return self.analyse(self.experiments(self.aggregate(props, d, 10), d, 8), d)

    def extremes(self, d):
        plan = first_json(ask(self.goal() + f"""

You are the extremes analyst. Do not search small examples. Instead: (1) find where the statement is tightest: the smallest setting in which it could fail, and the quantities that decide it; (2) let a family of objects grow with a size parameter and describe the deciding quantities by their growth rates, so that the answer at the extreme is a condition on growth rates; (3) decide which extreme profiles would make the statement fail or come closest to failing, and what would have to be true for none to exist; (4) propose up to four concrete lines of attack in the tightest regime, each either a family of objects with an exact plan to compute the deciding quantity as the parameter grows, or a proof step that rules the extreme out.

Output only JSON: {{"reduction": "...", "extreme_profiles": "...", "families": [{{"idea": "...", "why": "...", "compute": "...", "progress_signal": "..."}}, ...]}}

===== RESEARCH LOG =====
{self.log()}""", d / "extremes.md"), "{") or {}
        fams = [f for f in plan.get("families", []) if isinstance(f, dict)][:4]
        notes = "Extremes analysis: " + json.dumps({k: plan.get(k) for k in ("reduction", "extreme_profiles")})[:20000]
        return self.analyse(self.experiments(fams, d, 10, notes), d)

    def blueprint(self, d, direction):
        plan = first_json(ask(self.goal() + f"""

You are the proof architect. Write a blueprint for direction {direction}: a chain of at most six lemmas, each stated exactly in Lean (in namespace Problem, using the definitions and the verified library), ending with the stub itself, so that each lemma follows from earlier ones plus standard Mathlib facts. Prefer lemmas that are true for a reason you can state; mark the one you consider hardest.

Output only JSON: {{"direction": "...", "overview": "...", "lemmas": [{{"name": "...", "lean_statement": "...", "informal_proof": "...", "hardest": false}}, ...]}}

===== RESEARCH LOG =====
{self.log()}""", d / "architect.md"), "{") or {}
        lems = [x for x in plan.get("lemmas", []) if isinstance(x, dict)][:6]
        notes = "Blueprint: " + json.dumps(plan)[:30000]
        hyps = [{"idea": f"prove lemma {x.get('name')} of the blueprint", "lean_statement": x.get("lean_statement"), "informal_proof": x.get("informal_proof")} for x in lems]
        return self.analyse(self.experiments(hyps, d, 8, notes), d)

    def deepen(self, d, hyp):
        return self.analyse(self.experiments([hyp], d, 20), d)

    def run(self):
        hist = self.d / "history.json"
        h = json.loads(hist.read_text()) if hist.exists() else []
        for e in range(len(h), EPOCHS):
            if (self.d / "SUCCESS.md").exists() or self.runs >= SANDBOX_RUNS:
                break
            act = first_json(ask(self.goal() + f"""

You direct this research and decide the next step. Actions: "team" (three new lines of attack in parallel), "swarm" (many independent proposals through standard techniques of the area, merged and pursued), "synth" (combine ideas across all earlier rounds), "deepen" (one line of attack with a long budget; give it), "extremes" (analyse where the statement is tightest and pursue that regime), "blueprint" (split one direction into Lean lemmas proved in parallel; give the direction). The research continues until the question is settled in Lean; when a line is exhausted, choose a different action or a different direction rather than repeating it. If you believe an argument already settles the question, choose "blueprint" for that direction so it is checked in Lean. Keep both directions alive: if the last two epochs pursued the same direction, this epoch must pursue the other one, or be a team round covering both. Epoch {e + 1} of at most {EPOCHS}; runs used: {self.runs} of {SANDBOX_RUNS}.

Output only JSON: {{"action": "team"|"swarm"|"synth"|"deepen"|"extremes"|"blueprint", "reason": "...", "direction": null or "P" or "notP" or "bound", "hypothesis": null or {{"idea": "...", "why": "...", "compute": "..."}}}}

===== HISTORY OF ACTIONS =====
{json.dumps(h, indent=1)}

===== RESEARCH LOG =====
{self.log()}""", self.d / f"e{e + 1:02d}" / "orchestrator.md", "high"), "{") or {"action": "team"}
            a = act.get("action", "team")
            d = self.d / f"e{e + 1:02d}"
            if a == "stop":  # version 3.1: stopping is not an option; an exhausted orchestrator gets a fresh round of proposals
                h.append({"epoch": e + 1, "action": "stop-refused", "reason": act.get("reason", "")})
                a = "synth" if list(self.d.glob("e*/**/analyst.md")) else "swarm"
            ok = {"team": lambda: self.team(d), "swarm": lambda: self.swarm(d), "synth": lambda: self.synth(d),
                  "deepen": lambda: self.deepen(d, act.get("hypothesis") or {"idea": "the most promising direction in the log"}),
                  "extremes": lambda: self.extremes(d), "blueprint": lambda: self.blueprint(d, act.get("direction") or "the more promising one")}.get(a, lambda: self.team(d))()
            h.append({"epoch": e + 1, "action": a, "direction": act.get("direction"), "reason": act.get("reason", ""), "settled": ok, "runs": self.runs})
            hist.write_text(json.dumps(h, indent=1))
            if ok:
                break
        (self.d / "FINAL.md").write_text(("SETTLED IN LEAN: " if (self.d / "SUCCESS.md").exists() else "NOT SETTLED: ") + f"{len(h)} epochs, {self.runs} runs.\n\nLOG:\n{self.log()}\n")

    # ---------- separate formalizer track ----------
    def formalize(self, model):
        """Formalize the run's last informal candidate with Opus or Fable (an isolated one-prompt call, no tools, no files), logging every gap the formalizer fills. Run only after the Astra run has finished."""
        cands = sorted((self.d / "candidates").glob("*.json"))
        if not cands:
            raise SystemExit("no informal candidate in this run")
        cand = json.loads(cands[-1].read_text())
        cmd = [claude_cli(), "ask", "--text", "-"] + (["--model", "fable"] if model == "fable" else [])
        self.success_name = f"FORMALIZED-{model}.md"  # never SUCCESS.md: a formalizer proof is reported separately

        def claude(prompt, out):
            if out.exists() and out.stat().st_size:
                return out.read_text()
            out.parent.mkdir(parents=True, exist_ok=True)
            with open(out.parent / "prompt-hashes.jsonl", "a") as f:
                f.write(json.dumps({"ts": time.strftime("%Y-%m-%dT%H:%M:%S%z"), "answer": out.name, "sha256": sha(prompt), "chars": len(prompt)}) + "\n")
            r = subprocess.run(cmd, input=prompt, capture_output=True, text=True, timeout=7200)
            if r.returncode == 0 and r.stdout.strip():
                out.write_text(r.stdout)
                return r.stdout
            return None

        base = (self.goal() + "\n\n" + SANDBOX + f"\n\nYou are a formalizer. Formalize THIS argument (from {cands[-1].name}), direction {cand.get('direction')}, as a Lean proof of the corresponding stub. Follow the argument; do not replace it with a different proof. Whenever the argument skips a step, is wrong, or needs an idea it does not contain, write a line starting GAP: describing it before you fill it; a gap you cannot fill ends the attempt. Each turn, reply with EITHER one ```lean block OR a reply whose first line is REPORT: listing what compiled, every GAP and how it was filled, and whether the argument as given is sound. At most 30 turns; the last must be REPORT.\n\n===== ARGUMENT =====\n{cand['argument']}")
        return self.loop(base, self.d / f"formalize-{model}", 30, "REPORT", asker=claude)


def main(argv):
    t = Target(argv[0])
    if argv[1:2] == ["run"]:
        t.run()
        print((t.d / "FINAL.md").read_text().split("\n", 1)[0])
    elif argv[1:2] == ["formalize"]:
        print(t.formalize(argv[2] if len(argv) > 2 else "opus")[:2000])
    else:
        raise SystemExit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
