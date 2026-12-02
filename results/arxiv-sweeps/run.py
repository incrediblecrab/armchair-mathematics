#!/usr/bin/env python3
"""discovery/run.py, stages 2-6 of the conjecture search. Model calls run locally through a model command-line tool in single-prompt mode; the generated search and checker scripts run only on the public repository incrediblecrab/armchair-mathematics (search.yml, through discovery/dispatch.py), never on this machine.

  python3 -I discovery/run.py [--parallel N] [--top K] [extract] [rank] [scripts] [collect] [verify] [report]

extract  one GPT-6.2 Astra call per candidate paper: every conjecture or open question the paper states, with a triage score and a kill-test plan (out/extract/<id>.json)
rank     merge, drop resolved or imprecise ones, score, keep the top K (default 50) in out/queue.json
scripts  GPT-6.2 Astra writes one self-contained exact search script per queued conjecture (out/kill/<n>/search.py)
collect  retired: discovery/dispatch.py runs every script without a verdict on the public repository incrediblecrab/armchair-mathematics (search.yml) and writes discovery/kill/<n>/verdict.json and .../verify/verdict.json
verify   for every claimed counterexample, GPT-6.2 Astra, in a separate call, writes an independent checker from the statement and the witness alone; discovery/dispatch.py runs it
report   discovery/report.md
"""
import concurrent.futures as cf
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
OUT = ROOT  # this folder: results/arxiv-sweeps
PAPERS = ROOT / "papers"  # third-party paper texts, git-ignored
PY = str(Path.home() / ".venvs/main/bin/python")
KILL_SECONDS = 900  # the scripts' own wall-time budget; the runner's search.yml gives each 25 minutes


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


def ask(model, prompt, out, effort="high", timeout=3600):
    if out.exists() and out.stat().st_size > 0:
        return out.read_text()
    out.parent.mkdir(parents=True, exist_ok=True)
    for attempt in range(3):
        r = subprocess.run([model_cli(), "ask", "--model", model, "--effort", effort, "--timeout", str(timeout), "--text", "-"], input=prompt, capture_output=True, text=True)
        if r.returncode == 0 and r.stdout.strip():
            out.write_text(r.stdout)
            return r.stdout
        (out.parent / f"{out.name}.err{attempt}").write_text(r.stderr[-3000:])
    return None


def first_json(t, kind="["):
    for m in re.finditer(re.escape(kind), t or ""):
        try:
            return json.JSONDecoder().raw_decode(t[m.start():])[0]
        except ValueError:
            pass
    return None


EXTRACT = """You read one mathematics paper and list every conjecture, open question or open problem it states, whether the authors pose it or cite it. Skip statements the paper itself proves or refutes. For each, give:
- "statement": the exact mathematical statement, self-contained (define every object and parameter it uses, so a reader without the paper can test it),
- "label": the paper's label (e.g. "Conjecture 5.2") and "posed_by" ("this paper" or the cited source),
- "universal": true if it is a "for all ... holds" claim that one explicit object would refute,
- "small_cases": 0-3, how feasible an exact computer check of small cases is (3 = objects are finite and small instances are cheap to enumerate exactly),
- "counterexample_odds": 0-3, your honest estimate that it is false and a counterexample is findable by search (3 = the paper reports only limited evidence, or a neighbouring statement failed),
- "evidence": what checking the paper says has already been done (ranges, sizes), quoted briefly,
- "kill_test": one paragraph: exactly what to enumerate or compute, over which parameter range, and what output would refute it.
Output only JSON: a list of objects with those keys (an empty list if there are none)."""


SCRIPT = """Write one self-contained Python 3 script that searches for a counterexample to the conjecture below by exact computation (integers, fractions, exact polynomial arithmetic or SAT; no floating point in any deciding step). It may import only the standard library, numpy, sympy, networkx, scipy and pysat. It must not use the network, read or write files outside its working directory, or spawn processes. Extend the search beyond the range the paper reports as already checked, cheapest cases first, and stop cleanly before {seconds} seconds of wall time (check time.monotonic() inside every loop that can run long, including verification). Keep memory bounded well under 16 GB: never materialise a product, permutation set or catalogue whose size grows factorially or exponentially; stream and cap caches. Test exactly the conjecture as stated, with every hypothesis, domain restriction and quantifier; where the statement is ambiguous, take its strict reading and say so in a comment. A case outside the stated domain is not a counterexample. If it finds a counterexample, it must re-verify it directly from the definition with separate code before reporting it. Its final printed line must be a single JSON object: {{"status": "counterexample" | "none_found" | "error", "checked": "<exact description of the range covered>", "witness": <the explicit refuting object in a form a checker can rebuild, or null>, "note": "<one sentence>"}}.

Conjecture ({label}, posed by {posed_by}, from arXiv:{paper}):
{statement}

Evidence already reported: {evidence}
Suggested kill test: {kill_test}

Output only the script, in one ```python fenced block."""


VERIFY = """A search program claims the following witness refutes the conjecture below. Write an independent Python 3 checker that rebuilds the witness from the JSON, recomputes everything from the definitions in the statement by exact arithmetic, and prints a final JSON line {{"refutes": true | false, "reason": "<one sentence>"}}. Use only the standard library, numpy, sympy, networkx, scipy and pysat; no network, no files outside the working directory. Do not trust anything the search program asserted beyond the witness itself.

Conjecture: {statement}

Witness JSON: {witness}

Output only the script, in one ```python fenced block."""


FETCH_LOCK = __import__("threading").Lock()


def fetch_text(vid, txt):
    """Fetch one arXiv paper's text politely: one request at a time, three seconds apart, as arXiv asks of automated clients."""
    import time
    if str(Path(__file__).resolve().parent) not in sys.path:
        sys.path.insert(0, str(Path(__file__).resolve().parent))  # python3 -I leaves the script folder off sys.path
    from harvest import get
    if not re.fullmatch(r"\d{4}\.\d{4,5}(v\d+)?", vid):
        return
    with FETCH_LOCK:
        try:
            pdf = txt.with_suffix(".pdf")
            pdf.write_bytes(get(f"https://export.arxiv.org/pdf/{vid}"))
            subprocess.run(["pdftotext", "-layout", str(pdf), str(txt)], check=True, capture_output=True)
            pdf.unlink()
        except Exception as exc:
            print("  fetch failed", vid, exc, flush=True)
        time.sleep(3)


RELATED = """We want to find a counterexample to the conjecture below, if one exists. A first exact search over small cases found none. Below are the title and abstract of every arXiv paper in the same field posted from October 1, 2026 to November 30, 2026. Rank the five papers that would most help construct a counterexample (new constructions or families, techniques that broke a neighbouring conjecture, computations of the same invariants), most useful first. Exclude arXiv:{paper}, the paper that states it. Judge only from what is written here.

Output only JSON: [{{"id": "<arXiv id>", "why": "<one sentence>"}}, ...] with exactly five entries.

Conjecture ({label}, posed by {posed_by}, from arXiv:{paper}):
{statement}

First search covered: {checked}

===== {n} papers =====
{listing}"""


RESCRIPT = """A first exact search for a counterexample to the conjecture below found none in the range it covered. Small cases may simply be the wrong place: counterexamples to conjectures like this are often large, structured objects (finite-field and projective-geometry constructions, products, coalescences, parametrised families) where a closed-form or polynomial-in-q count shows the property failing for large parameters. Read the related papers below for constructions you can adapt.

Write one self-contained Python 3 script that searches for a counterexample by such a construction (or several), using exact arithmetic for every deciding step (integers, fractions, exact polynomials in a parameter, SAT). Where a family is indexed by a parameter, compute the relevant invariant symbolically or for a growing range of the parameter rather than only tiny cases. It may import only the standard library, numpy, sympy, networkx, scipy and pysat; no network, no files outside its working directory, no subprocesses. Stop cleanly before {seconds} seconds of wall time (check time.monotonic() inside every long loop), and keep memory well under 16 GB. Test exactly the conjecture as stated, with every hypothesis; a case outside its domain is not a counterexample. If it finds a counterexample, re-verify it with separate code from the definition (for a large object, verify the closed-form counts against direct computation on the smallest members of the family). Its final printed line must be a single JSON object: {{"status": "counterexample" | "none_found" | "error", "checked": "<exact description of what was covered>", "witness": <the explicit refuting object or the family and parameter, in a form a checker can rebuild, or null>, "note": "<one sentence>"}}.

Conjecture ({label}, posed by {posed_by}, from arXiv:{paper}):
{statement}

First search covered: {checked}

{related}

Output only the script, in one ```python fenced block."""


def code_block(t):
    m = re.search(r"```python\n(.*?)```", t or "", re.S)
    return m.group(1) if m else None


def main(argv):
    par, top = 50, 50
    if "--parallel" in argv:
        par = int(argv[argv.index("--parallel") + 1])
    if "--top" in argv:
        top = int(argv[argv.index("--top") + 1])
    stages = [a for a in argv if a in ("extract", "rank", "scripts", "related", "rescript", "collect", "verify", "report")] or ["extract", "rank", "scripts"]
    cands = json.loads((OUT / "arxiv" / "candidates.json").read_text())
    with cf.ThreadPoolExecutor(par) as pool:
        if "extract" in stages:
            def ex(p):
                t = PAPERS / (p["id"].replace("/", "_") + ".txt")
                if not t.exists():
                    return None
                body = t.read_text(errors="replace")[:600000]
                return ask("gpt-6.2-astra", f"{EXTRACT}\n\n===== PAPER arXiv:{p['id']}: {p['title']} =====\n{body}", OUT / "extract" / f"{p['id'].replace('/', '_')}.md")
            fs = [pool.submit(ex, p) for p in cands]
            print("extract", sum(1 for f in cf.as_completed(fs) if f.result()), "of", len(fs), flush=True)
        if "rank" in stages:
            rows = []
            for p in cands:
                f = OUT / "extract" / f"{p['id'].replace('/', '_')}.md"
                items = first_json(f.read_text()) if f.exists() else None
                for it in items if isinstance(items, list) else []:
                    if not isinstance(it, dict) or not it.get("statement"):
                        continue
                    s = 2 * int(it.get("small_cases") or 0) + 2 * int(it.get("counterexample_odds") or 0) + (2 if it.get("universal") else 0) + (1 if it.get("posed_by") == "this paper" else 0)
                    rows.append({**it, "paper": p["id"], "title": p["title"], "score": s})
            rows.sort(key=lambda r: -r["score"])
            (OUT / "all_conjectures.json").write_text(json.dumps(rows, indent=1))
            # The queue only grows: its order numbers the discovery/kill/<n>/ folders, so existing entries keep their place and new ones are appended in score order.
            old = json.loads((OUT / "queue.json").read_text()) if (OUT / "queue.json").exists() else []
            seen = {(r["paper"], r["statement"]) for r in old}
            new = [r for r in rows if (r["paper"], r["statement"]) not in seen]
            (OUT / "queue.json").write_text(json.dumps(old + new[:max(0, top - len(old))], indent=1))
            print("rank", len(rows), "conjectures;", len(json.loads((OUT / "queue.json").read_text())), "queued", flush=True)
        queue = json.loads((OUT / "queue.json").read_text()) if (OUT / "queue.json").exists() else []
        if "scripts" in stages:
            def sc(i, c):
                d = OUT / "kill" / f"{i:02d}"
                t = ask("gpt-6.2-astra", SCRIPT.format(seconds=KILL_SECONDS, **{k: c.get(k, "") for k in ("label", "posed_by", "paper", "statement", "evidence", "kill_test")}), d / "script.md", "xhigh")
                code = code_block(t)
                if code:
                    (d / "script.py").write_text(code)
                return bool(code)
            fs = [pool.submit(sc, i, c) for i, c in enumerate(queue)]
            print("scripts", sum(1 for f in cf.as_completed(fs) if f.result()), "of", len(fs), flush=True)
        if "related" in stages or "rescript" in stages:
            listing = {}
            for f in sorted((OUT / "arxiv").glob("listing-*.json")):
                for p in json.loads(f.read_text()):
                    listing.setdefault(p["id"], p)
            def field(pid):
                p = next((x for k, x in listing.items() if k.split("v")[0] == pid.split("v")[0]), None)
                return (p or {}).get("categories", ["math.CO"])[0]
            targets = [(i, c) for i, c in enumerate(queue) if (OUT / "kill" / f"{i:02d}" / "verdict.json").exists() and json.loads((OUT / "kill" / f"{i:02d}" / "verdict.json").read_text()).get("status") == "none_found"]
        if "related" in stages:
            def rl(i, c):
                d = OUT / "kill" / f"{i:02d}"
                cat = field(c["paper"])
                rows = [p for p in listing.values() if cat in p.get("categories", [])[:1] and p["id"].split("v")[0] != c["paper"].split("v")[0]]
                text = "\n\n".join(f"[{p['id']}] {p['title']}\n{p['abstract']}" for p in rows)[:2400000]
                v = json.loads((d / "verdict.json").read_text())
                return ask("gpt-6.2-astra", RELATED.format(n=len(rows), listing=text, checked=v.get("checked", ""), **{k: c.get(k, "") for k in ("label", "posed_by", "paper", "statement")}), d / "related.md", "high")
            fs = [pool.submit(rl, i, c) for i, c in targets]
            print("related", sum(1 for f in cf.as_completed(fs) if f.result()), "of", len(fs), flush=True)
        if "rescript" in stages:
            def rs(i, c):
                d = OUT / "kill" / f"{i:02d}"
                if "--skip-started" in argv and (d / "round2").exists() and not (d / "round2" / "script.md").exists():
                    return False  # another process is writing this one
                picks = first_json((d / "related.md").read_text()) if (d / "related.md").exists() else None
                if not isinstance(picks, list):
                    return False
                parts = []
                for it in picks[:2]:
                    t = PAPERS / (str(it.get("id", "")).replace("/", "_") + ".txt")
                    if not t.exists():
                        fetch_text(str(it.get("id", "")), t)
                    if t.exists():
                        parts.append(f"===== RELATED PAPER arXiv:{it['id']} ({it.get('why', '')}) =====\n" + t.read_text(errors="replace")[:200000])
                if not parts:
                    return False
                v = json.loads((d / "verdict.json").read_text())
                t = ask("gpt-6.2-astra", RESCRIPT.format(seconds=KILL_SECONDS, checked=v.get("checked", ""), related="\n\n".join(parts), **{k: c.get(k, "") for k in ("label", "posed_by", "paper", "statement")}), d / "round2" / "script.md", "high")  # max effort on ~700k-character prompts timed out (3 x 3600 s) on November 30, 2026
                code = code_block(t)
                if code:
                    (d / "round2" / "script.py").write_text(code)
                return bool(code)
            fs = [pool.submit(rs, i, c) for i, c in targets]
            print("rescript", sum(1 for f in cf.as_completed(fs) if f.result()), "of", len(fs), flush=True)
    if "collect" in stages:
        print("collect is retired: run python3 -I discovery/dispatch.py, which writes each verdict.json directly", flush=True)
    if "verify" in stages:
        with cf.ThreadPoolExecutor(8) as pool2:
            def vf(i, c):
                d = OUT / "kill" / f"{i:02d}"
                vj = d / "verdict.json"
                if not vj.exists() or json.loads(vj.read_text()).get("status") != "counterexample":
                    return
                vd = d / "verify"
                t = ask("gpt-6.2-astra", VERIFY.format(statement=c["statement"], witness=json.dumps(json.loads(vj.read_text()).get("witness"))), vd / "script.md", "xhigh")
                code = code_block(t)
                if code:
                    (vd / "script.py").write_text(code)
            list(pool2.map(lambda a: vf(*a), list(enumerate(queue))))
        print("verify scripts written; run python3 -I discovery/dispatch.py", flush=True)
    if "report" in stages:
        lines = ["# Pilot report", "", f"{len(cands)} candidate papers; queue of {len(queue)} conjectures. A claim counts only if an independent checker (a separate GPT-6.2 Astra call) confirms it; even then it is a lead for human review, not a result.", "", "| # | Paper | Label | Score | Kill status | Checked | Independent check |", "|---:|---|---|---:|---|---|---|"]
        for i, c in enumerate(queue):
            d = OUT / "kill" / f"{i:02d}"
            v = json.loads((d / "verdict.json").read_text()) if (d / "verdict.json").exists() else {}
            vv = json.loads((d / "verify/verdict.json").read_text()) if (d / "verify/verdict.json").exists() else {}
            lines.append(f"| {i} | {c['paper']} | {c.get('label', '')} | {c['score']} | {v.get('status', '-')} | {str(v.get('checked', ''))[:80]} | {('refutes' if vv.get('refutes') else 'does not refute') if vv else ''} |")
        (OUT / "report.md").write_text("\n".join(lines) + "\n")
        print("\n".join(lines[-len(queue):]) if queue else "no queue")


if __name__ == "__main__":
    main(sys.argv[1:])
