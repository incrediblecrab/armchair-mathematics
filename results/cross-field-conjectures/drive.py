#!/usr/bin/env python3
"""Run the frozen version-2 pipeline (../can-ai-do-it-too/harness/auto.py, imported read-only) on the cross-field targets, within GitHub Actions capacity. A copy of ../cited-open-conjectures/drive.py whose paths (targets/, queue.txt, .state/) are this folder's.

  python3 -I drive.py fetch SLUG...           fetch targets/SLUG/paper.txt (and paper.pdf, kept for reading the rendered page; both git-ignored) from arXiv (target.json gives arxiv_id), politely
  python3 -I drive.py prep SLUG...            reader and recall probe only: targets/SLUG/statement.md and probe.md, to be read by a person before any run
  python3 -I drive.py reps SLUG N             make replicate folders targets/SLUG-r1..rN that share the base folder's checked statement (statement-corrected.md where a person wrote one)
  python3 -I drive.py one DIR                 run the pipeline on one replicate folder (resumable)
  python3 -I drive.py schedule QUEUE K        keep K replicate processes running from QUEUE (one folder per line), resumable; stops when QUEUE is done. K is re-read from .state/k if present and never exceeds MAX_REPLICATES; replicates already run by another process are skipped and counted
  python3 -I drive.py sandbox|search|lean F   run one checking file on sandbox.yml (300 s), search.yml (25 min) or lean-sandbox.yml (30 min); print its output

The prompts, roles, actions and budgets are auto.py's, unchanged. Infrastructure changes only, all in this file:
  1. a cross-process limit on in-flight sandbox jobs (SLOTS lock files in this folder's .state/), so that queued jobs are not mistaken for slow ones; the default here is 6, below the cited sweep's 16, because both sweeps share the account's Actions capacity;
  2. one shared, cached `gh run list` for every process instead of one poll per waiting job, and a pause before each dispatch while the hourly API quota is low, to stay inside the GitHub API rate limit; the listing covers the newest 200 runs (the cited sweep's covers 100), because both sweeps dispatch to the same workflow and a slow job must not drop out of it;
  3. the sandbox-run count is recounted from the folder on restart, so the 500-run budget holds across resumes;
  4. per-call token accounting: every model call auto.py makes is logged to run-calls.jsonl (target, answer file, effort, attempt, prompt sha256 and length, answer length, elapsed time, and the token counts the model tool reports). It wraps auto.ask and the subprocess call inside it without changing either: the prompt, effort, retries and caching are auto.py's. Token counts are read from the file named by $ARMCHAIR_USAGE_OUT, set to a fresh temporary file for each call; if the model tool writes nothing there, the counts are null.
Replicates copy the base folder's statement, which a person has checked against the rendered paper: statement-corrected.md where one exists, otherwise statement.md.
"""
import base64
import fcntl
import gzip
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import uuid
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "can-ai-do-it-too" / "harness"))
import auto  # noqa: E402  (the frozen version-2 pipeline)
sys.path.insert(0, str(HERE))
from common import _usage  # noqa: E402  (phase A's reader of the per-call usage file)

STATE = HERE / ".state"
SLOTS = int(os.environ.get("SANDBOX_SLOTS", "6"))
MAX_REPLICATES = 6  # preregistered load cap (prereg.md): never more than six replicates at once
POLL_EVERY = 45  # one shared listing per workflow at most every 45 s (the API quota is shared with other work on this account)
QUOTA_RESERVE = 1000  # pause new dispatches while fewer API requests than this remain in the hour


def slot():
    """Block until one of SLOTS lock files is free; return the open file holding the lock."""
    (STATE / "slots").mkdir(parents=True, exist_ok=True)
    while True:
        for i in range(SLOTS):
            f = open(STATE / "slots" / f"{i:02d}", "w")
            try:
                fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
                return f
            except OSError:
                f.close()
        time.sleep(5)


def run_list(workflow="sandbox.yml"):
    """The repository's recent runs of one workflow, shared by every process and refreshed at most every POLL_EVERY seconds."""
    STATE.mkdir(parents=True, exist_ok=True)
    cache = STATE / f"runs-{workflow}.json"
    with open(STATE / "runs.lock", "w") as lk:
        fcntl.flock(lk, fcntl.LOCK_EX)
        if cache.exists() and time.time() - cache.stat().st_mtime < POLL_EVERY:
            return json.loads(cache.read_text())
        q = subprocess.run(["gh", "run", "list", "-R", auto.REPO, "--workflow", workflow, "--limit", "200", "--json", "databaseId,displayTitle,status"], capture_output=True, text=True)
        try:
            runs = json.loads(q.stdout)
        except Exception:
            runs = json.loads(cache.read_text()) if cache.exists() else []
        cache.write_text(json.dumps(runs))
        return runs


def wait_for_quota():
    """Pause before a dispatch while the account's hourly API quota is below QUOTA_RESERVE; the rate-limit endpoint itself costs nothing. Read at most once a minute, shared by every process."""
    cache = STATE / "quota.json"
    while True:
        with open(STATE / "quota.lock", "w") as lk:
            fcntl.flock(lk, fcntl.LOCK_EX)
            if cache.exists() and time.time() - cache.stat().st_mtime < 60:
                q = json.loads(cache.read_text())
            else:
                r = subprocess.run(["gh", "api", "rate_limit", "--jq", ".resources.core"], capture_output=True, text=True)
                try:
                    q = json.loads(r.stdout)
                except Exception:
                    q = {"remaining": QUOTA_RESERVE, "reset": time.time()}
                cache.write_text(json.dumps(q))
        if q.get("remaining", 0) >= QUOTA_RESERVE:
            return
        time.sleep(max(30, min(600, q.get("reset", time.time()) - time.time() + 5)))


WORKFLOWS = {"sandbox.yml": ("sandbox", 1800), "search.yml": ("search", 3000), "lean-sandbox.yml": ("lean", 3600)}


def remote(code, name, workflow="sandbox.yml"):
    """Run one file on a dispatch-only workflow of the public repository (network off on the runner), within the slot limit; return its full output."""
    prefix, wait = WORKFLOWS[workflow]
    payload = base64.b64encode(gzip.compress(code.encode())).decode()
    if len(payload) > 60000:
        return "[script too large for the sandbox; split it]"
    held = slot()
    try:
        wait_for_quota()
        tag = f"{name}-{uuid.uuid4().hex[:10]}"
        for attempt in range(8):
            ref = ["--ref", os.environ["WORKFLOW_REF"]] if os.environ.get("WORKFLOW_REF") and workflow != "sandbox.yml" else []  # run a check or Lean workflow as defined on a branch
            r = subprocess.run(["gh", "workflow", "run", workflow, "-R", auto.REPO, *ref, "-f", f"tag={tag}", "-f", f"code={payload}"], capture_output=True, text=True)
            if r.returncode == 0:
                break
            time.sleep(30 * (attempt + 1))
        else:
            return "[sandbox dispatch failed]"
        deadline = time.time() + wait
        while time.time() < deadline:
            time.sleep(POLL_EVERY)
            hit = [x for x in run_list(workflow) if x.get("displayTitle") == f"{prefix} {tag}"]
            if hit and hit[0]["status"] == "completed":
                with tempfile.TemporaryDirectory() as tmp:
                    for _ in range(3):
                        subprocess.run(["gh", "run", "download", str(hit[0]["databaseId"]), "-R", auto.REPO, "-n", tag, "-D", tmp], capture_output=True)
                        if (Path(tmp) / "out.txt").exists():
                            break
                        time.sleep(15)
                    f = Path(tmp) / "out.txt"
                    return f.read_text(errors="replace") if f.exists() else "[no output artifact]"
        return f"[sandbox run did not finish in {wait // 60} minutes]"
    finally:
        held.close()


def run_code(self, code, work, k):
    work.mkdir(parents=True, exist_ok=True)
    (work / f"turn{k:02d}.py").write_text(code)
    if len(base64.b64encode(gzip.compress(code.encode()))) > 60000:
        return "[script too large for the sandbox; split it]"
    self.runs += 1
    out = remote(code, f"auto-{self.d.name}")
    if not out.startswith("[sandbox"):
        (work / f"turn{k:02d}.out.txt").write_text(out)
    return out[:auto.OUT_CHARS] + ("\n[output truncated]" if len(out) > auto.OUT_CHARS else "")


_init = auto.Target.__init__


def init(self, d):
    _init(self, d)
    self.runs = len(list(Path(d).rglob("code/turn*.py")))


auto.Target.run_code = run_code
auto.Target.__init__ = init


# 4. Per-call token accounting (logging only). auto.ask is called from many threads at once, so the answer file is kept per thread, and the
# usage file is passed to the model command through that one call's environment, never through the shared process environment.
RUN_CALLS = HERE / "run-calls.jsonl"
_tl = threading.local()
_log_lock = threading.Lock()
_orig_ask = auto.ask
USAGE_KEYS = ("tokens_in", "tokens_out", "tokens_reasoning", "tokens_cache_read", "tokens_cache_write")


def _ask(prompt, out, effort="xhigh"):
    _tl.out, _tl.effort, _tl.attempt = Path(out), effort, 0
    try:
        return _orig_ask(prompt, out, effort)
    finally:
        _tl.out = None


class _Subprocess:
    """auto.py's view of the subprocess module: identical, except that a model call ("<cli> ask ...") gets its own $ARMCHAIR_USAGE_OUT and is logged."""

    def __getattr__(self, name):
        return getattr(subprocess, name)

    def run(self, cmd, *a, **kw):
        if not (isinstance(cmd, list) and len(cmd) > 1 and cmd[1] == "ask" and getattr(_tl, "out", None) is not None):
            return subprocess.run(cmd, *a, **kw)
        fd, upath = tempfile.mkstemp(prefix="usage-", suffix=".jsonl")
        os.close(fd)
        t0 = time.time()
        try:
            r = subprocess.run(cmd, *a, **{**kw, "env": {**(kw.get("env") or os.environ), "ARMCHAIR_USAGE_OUT": upath}})
        finally:
            usage = _usage(upath)
            os.unlink(upath)
        prompt, out = kw.get("input") or "", _tl.out
        try:
            rel = out.resolve().relative_to(HERE / "targets")
            target, answer = rel.parts[0], "/".join(rel.parts[1:])
        except ValueError:
            target, answer = "", out.name
        ok = r.returncode == 0 and bool((r.stdout or "").strip())
        rec = {"ts": time.strftime("%Y-%m-%dT%H:%M:%S%z"), "target": target, "answer": answer, "effort": _tl.effort, "attempt": _tl.attempt, "ok": ok,
               "prompt_sha256": hashlib.sha256(prompt.encode()).hexdigest(), "prompt_chars": len(prompt), "answer_chars": len(r.stdout or "") if ok else 0,
               "elapsed_s": round(time.time() - t0, 1), **(usage or dict.fromkeys(USAGE_KEYS))}
        with _log_lock, RUN_CALLS.open("a") as f:
            f.write(json.dumps(rec, ensure_ascii=False) + "\n")
        _tl.attempt += 1
        return r


auto.ask = _ask
auto.subprocess = _Subprocess()


def fetch(slug):
    d = HERE / "targets" / slug
    spec = json.loads((d / "target.json").read_text())
    if (d / "paper.txt").exists() and (d / "paper.txt").stat().st_size > 1000:
        return
    pdf = d / "paper.pdf"
    # export.arxiv.org answered some PDFs with HTTP 406 for minutes on end (December 4, 2026); the main site is the fallback, as in harvest.py
    for url in (f"https://export.arxiv.org/pdf/{spec['arxiv_id']}", f"https://arxiv.org/pdf/{spec['arxiv_id']}"):
        for attempt in range(3):
            r = subprocess.run(["curl", "-sSfL", "-A", "conjecture-research/0.1 (one request per 3 s)", "-o", str(pdf), url], capture_output=True, text=True)
            time.sleep(3)
            if r.returncode == 0:
                break
        if r.returncode == 0:
            break
    subprocess.run(["pdftotext", "-layout", str(pdf), str(d / "paper.txt")], check=True)


def reader_prompt(t):
    # Verbatim from auto.Target.run, so that the cached answer is the one the pipeline itself would use.
    return f"Find the statement labelled \"{t.spec['label']}\" in the paper below. Quote it exactly, then list the definitions and conventions from the paper that it depends on, quoted. Output only that.\n\n===== PAPER =====\n{t.paper}"


def main(argv):
    cmd = argv[0]
    if cmd == "fetch":
        for s in argv[1:]:
            fetch(s)
    elif cmd == "prep":
        import concurrent.futures as cf

        def p(s):
            t = auto.Target(HERE / "targets" / s)
            auto.ask(reader_prompt(t), t.d / "statement.md", "high")
            auto.ask(f"Without looking anything up: is the statement labelled \"{t.spec['label']}\" in arXiv:{t.spec['arxiv_id']} known to be true or false? If you know a counterexample, give it explicitly; if you do not know, say so plainly. Do not guess.", t.d / "probe.md", "high")
            return s
        with cf.ThreadPoolExecutor(12) as pool:
            for s in pool.map(p, argv[1:]):
                print("prepped", s, flush=True)
    elif cmd == "reps":
        base, n = HERE / "targets" / argv[1], int(argv[2])
        for i in range(1, n + 1):
            r = base.parent / f"{base.name}-r{i}"
            r.mkdir(exist_ok=True)
            for f in ("target.json", "paper.txt"):
                if not (r / f).exists():
                    shutil.copy(base / f, r / f)
            if not (r / "statement.md").exists():  # the run reads statement.md; a person's corrected statement takes its place
                src = base / ("statement-corrected.md" if (base / "statement-corrected.md").exists() else "statement.md")
                shutil.copy(src, r / "statement.md")
            print(r.name)
    elif cmd == "one":
        t = auto.Target(Path(argv[1]).resolve())
        t.run()
        print((t.d / "FINAL.md").read_text().split("\n", 1)[0], flush=True)
    elif cmd in ("sandbox", "search", "lean"):
        # Run one file (a person's check, not a pipeline turn) on sandbox.yml (300 s), search.yml (25 min) or lean-sandbox.yml (Lean + pinned Mathlib, 30 min); print its output.
        wf = {"sandbox": "sandbox.yml", "search": "search.yml", "lean": "lean-sandbox.yml"}[cmd]
        print(remote(Path(argv[1]).read_text(), "check-" + Path(argv[1]).stem.replace("_", "-")[:40], wf))
    elif cmd == "schedule":
        queue, k = Path(argv[1]), min(int(argv[2]), MAX_REPLICATES)
        running = {}
        while True:
            todo = [l.strip() for l in queue.read_text().splitlines() if l.strip() and not l.startswith("#")]
            for name, pr in list(running.items()):
                if pr.poll() is not None:
                    print(time.strftime("%H:%M"), "finished", name, pr.returncode, flush=True)
                    del running[name]
            # a replicate already being run by another process (an earlier scheduler that was restarted) is busy, and counts toward K
            busy = [n for n in todo if n not in running and subprocess.run(["pgrep", "-f", "drive.py one " + str(HERE / "targets" / n) + "$"], capture_output=True).returncode == 0]
            kf = HERE / ".state" / "k"
            if kf.exists():
                k = min(int(kf.read_text().strip()), MAX_REPLICATES)
            missing = [n for n in todo if not (HERE / "targets" / n).is_dir()]
            if missing:
                print(time.strftime("%H:%M"), "skipping queue entries with no folder:", " ".join(missing), flush=True)
            pending = [n for n in todo if n not in running and n not in busy and n not in missing and not (HERE / "targets" / n / "FINAL.md").exists()]
            if not pending and not running and not busy:
                print("queue done", flush=True)
                return
            while pending and len(running) + len(busy) < k:
                n = pending.pop(0)
                log = open(HERE / "targets" / n / "run.log", "a")
                running[n] = subprocess.Popen([sys.executable, "-I", str(HERE / "drive.py"), "one", str(HERE / "targets" / n)], stdout=log, stderr=subprocess.STDOUT)
                print(time.strftime("%H:%M"), "started", n, flush=True)
            time.sleep(60)


if __name__ == "__main__":
    main(sys.argv[1:])
