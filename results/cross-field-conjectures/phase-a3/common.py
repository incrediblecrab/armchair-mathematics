"""Phase A3 copy of ../common.py (sha256 in source-sha256.txt). Changes: HERE is phase-a3/, so calls.jsonl, papers/ and arxiv/ are phase A3's own; ask() takes a `model` argument (default GPT-6.2 Astra), logs it in every calls.jsonl line, and counts only the usage records of that model. Everything else is unchanged.

Shared helpers for the cross-field harvest: paths, the model call with per-call token accounting, JSON parsing, quote location.

Every model call goes through ask(). It sends one prompt on stdin to the model command-line tool ($ARMCHAIR_MODEL_CLI, else the first word of an untracked .model-cli file in this or a parent directory) in JSON mode, caches the answer at `out`, and appends one line per attempt to calls.jsonl: the stage, the key (paper or statement id), the prompt's sha256 and length, the answer's length, the elapsed time, and the token counts the model tool reports. Token counts are read from the file named by $ARMCHAIR_USAGE_OUT, which the call sets to a fresh temporary file; if the model tool writes nothing there, the counts are null. tokens_in is the total input (it already includes cached input); tokens_reasoning is reported as given, separately from tokens_out.
"""
import hashlib
import json
import os
import re
import subprocess
import tempfile
import threading
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
PAPERS = HERE / "papers"  # third-party texts, git-ignored
ARXIV = HERE / "arxiv"
MODEL = "gpt-6.2-astra"
CALLS = HERE / "calls.jsonl"
_LOCK = threading.Lock()


def model_cli():
    if os.environ.get("ARMCHAIR_MODEL_CLI"):
        return os.environ["ARMCHAIR_MODEL_CLI"]
    for d in HERE.parents:
        if (d / ".model-cli").exists():
            return (d / ".model-cli").read_text().split()[0]
    raise SystemExit("set ARMCHAIR_MODEL_CLI to the model command-line tool")


def _usage(path, model=MODEL):
    """Sum the per-request token counts the model tool wrote to `path`: one JSON object per line with tokens_in, tokens_out, tokens_reasoning, tokens_cache_read and tokens_cache_write (and optionally model). None if it wrote nothing."""
    keys = ("tokens_in", "tokens_out", "tokens_reasoning", "tokens_cache_read", "tokens_cache_write")
    tot, seen = dict.fromkeys(keys, 0), False
    try:
        lines = Path(path).read_text().splitlines()
    except OSError:
        return None
    for line in lines:
        try:
            u = json.loads(line)
        except ValueError:
            continue
        if not isinstance(u, dict) or (u.get("model") and u["model"] != model):
            continue
        seen = True
        for k in keys:
            tot[k] += int(u.get(k) or 0)
    return tot if seen else None


def log_call(rec):
    with _LOCK, CALLS.open("a") as f:
        f.write(json.dumps(rec, ensure_ascii=False) + "\n")


def ask(prompt, out, stage, key, effort="xhigh", timeout=3600, attempts=3, model=MODEL):
    """One model call, cached at `out`. Returns the answer text or None."""
    out = Path(out)
    if out.exists() and out.stat().st_size > 0:
        return out.read_text()
    out.parent.mkdir(parents=True, exist_ok=True)
    sha = hashlib.sha256(prompt.encode()).hexdigest()
    for attempt in range(attempts):
        fd, upath = tempfile.mkstemp(prefix="usage-", suffix=".jsonl")
        os.close(fd)
        t0 = time.time()
        try:
            r = subprocess.run([model_cli(), "ask", "--model", model, "--effort", effort, "--timeout", str(timeout), "-"],
                               input=prompt, capture_output=True, text=True, timeout=timeout + 300,
                               env={**os.environ, "ARMCHAIR_USAGE_OUT": upath})
            rc, stdout, stderr = r.returncode, r.stdout, r.stderr
        except subprocess.TimeoutExpired:
            rc, stdout, stderr = -1, "", "timeout"
        usage = _usage(upath, model)
        os.unlink(upath)
        env = None
        for line in reversed(stdout.splitlines()):
            if line.strip().startswith("{"):
                try:
                    env = json.loads(line)
                    break
                except ValueError:
                    pass
        text = (env or {}).get("text") or ""
        ok = rc == 0 and bool(env and env.get("ok")) and bool(text.strip())
        log_call({"ts": time.strftime("%Y-%m-%dT%H:%M:%S%z"), "stage": stage, "key": key, "model": model, "effort": effort, "attempt": attempt,
                  "ok": ok, "prompt_sha256": sha, "prompt_chars": len(prompt), "answer_chars": len(text) if ok else 0,
                  "elapsed_s": round(time.time() - t0, 1), **(usage or dict.fromkeys(("tokens_in", "tokens_out", "tokens_reasoning", "tokens_cache_read", "tokens_cache_write")))})
        if ok:
            out.write_text(text)
            return text
        (out.parent / f"{out.name}.err{attempt}").write_text(((env or {}).get("error") or stderr or stdout)[-3000:])
        time.sleep(20 * (attempt + 1))
    return None


def first_json(t, kind="["):
    for m in re.finditer(re.escape(kind), t or ""):
        try:
            return json.JSONDecoder(strict=False).raw_decode(t[m.start():])[0]  # strict=False: verbatim quotes can carry control characters from pdftotext
        except ValueError:
            pass
    return None


def base_id(a):
    return re.sub(r"v\d+$", "", str(a).replace("arXiv:", "").strip())


def text_path(aid):
    return PAPERS / (base_id(aid).replace("/", "_") + ".txt")


def norm(s):
    import unicodedata
    return re.sub(r"\s+", " ", re.sub(r"[^\w]+", " ", unicodedata.normalize("NFKC", s or "").lower())).strip()


def locate(quote, text, mode=False):
    """Find a quote in a pdftotext page-separated text, ignoring case, punctuation, ligatures and spacing. Returns the 1-based PDF page, or None (with mode=True, a pair (page, "exact" | "in order")).

    exact: the normalized quote occurs contiguously (a quote longer than 160 normalized characters by its first 120 and last 60).
    in order: pdftotext's layout mode interleaves the lines of two-column pages, so a sentence is rarely contiguous; then at least 90% of the quote's words must occur in order within a window of three times the quote's length plus 40 words, starting at its first word. Weaker than exact; the funnel's top statements are read on the rendered page.
    """
    q = norm(quote)
    if len(q) < 12:
        return (None, None) if mode else None
    pages = [norm(p) for p in text.split("\f")]
    body, starts, pos = "", [], 0
    for n in pages:
        starts.append(pos)
        pos += len(n) + 1
    body = " ".join(pages)
    page_of = lambda i: max(k + 1 for k, s0 in enumerate(starts) if s0 <= i)
    probes = [q] if len(q) <= 160 else [q[:120], q[-60:]]
    i = body.find(probes[0])
    if i >= 0 and all(body.find(p, i) >= 0 for p in probes[1:]):
        return (page_of(i), "exact") if mode else page_of(i)
    qw = q.split()
    for k, n in enumerate(pages):
        words = n.split()
        for st in (j for j, w in enumerate(words) if w == qw[0] or (len(qw) > 1 and w == qw[1])):
            win, hit, j = words[st:st + 3 * len(qw) + 40], 0, 0
            for w in qw:
                try:
                    j = win.index(w, j) + 1
                    hit += 1
                except ValueError:
                    pass
            if hit >= 0.9 * len(qw):
                return (k + 1, "in order") if mode else k + 1
    return (None, None) if mode else None
