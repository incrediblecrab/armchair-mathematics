#!/usr/bin/env python3
"""Stage 2: one GPT-6.2 Astra call per candidate, from memory only, to find the conjectures in the middle band: older than the citing paper, not famous, and refutable by one explicit object whose deciding quantity can be computed exactly.

  python3 -I triage.py [--parallel N] [run] [report]

run     triage/<cid>.md, one answer per candidate in candidates.json (cached: a rerun skips finished calls)
report  triage.json (every parsed answer) and shortlist.md (ranked)

The model has no web access, so its statements about status and origin are leads to check, not facts: the origin is resolved against the arXiv API in stage 3, and status against the literature before a target gets a long run.
"""
import concurrent.futures as cf
import json
import re
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
MODEL = "gpt-6.2-astra"

PROMPT = """A mathematics paper posted on arXiv in October or November 2026 cites the conjecture below from earlier work. Judge it from memory only (you have no web access). Be honest about what you do not know; never invent a reference.

Answer these:
1. "origin": who first posed it, the title of that work, the year, the label it has there, and the arXiv identifier if you are confident of it (else null).
2. "status": from memory, "open", "proved", "disproved" or "unknown"; and "status_note" in one sentence. Only say proved or disproved if you are confident.
3. "famous": 0-3. 3 = a famous problem many people and AI groups attack (named classical conjectures, Erdős problems, anything on major open-problem lists); 2 = well known in its field with a sizable literature; 1 = cited a few times; 0 = obscure.
4. "one_object": true if one explicit finite object (or one member of an explicit family at one parameter value) with an exact computation would refute it.
5. "decidable_check": 0-3, how cheaply the deciding quantity of a given candidate object can be computed exactly (3 = polynomial time on objects of a few hundred elements).
6. "near_misses": what is known that makes failure plausible: a neighbouring statement that failed, a strengthening that failed, a weakening that was proved with difficulty, limited computer evidence. One or two sentences, or "none known".
7. "where_to_look": one sentence: the kind of object most likely to break it, if it is false.
8. "promise": 0-10, the chance-weighted value of attacking it now with a strong search: high when it is open, not famous, old enough that people care (two or more years), cheap to check, and failure is plausible.

Output only JSON with keys origin, status, status_note, famous, one_object, decidable_check, near_misses, where_to_look, promise.

Citing paper: arXiv:{paper}, "{title}"
Cited as: {label}, posed by {posed_by}
Statement (as the citing paper's extraction gives it):
{statement}
Evidence the citing paper reports: {evidence}"""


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
    for attempt in range(4):
        r = subprocess.run([model_cli(), "ask", "--model", MODEL, "--effort", effort, "--timeout", "1800", "--text", "-"], input=prompt, capture_output=True, text=True)
        if r.returncode == 0 and r.stdout.strip():
            out.write_text(r.stdout)
            return r.stdout
        (out.parent / f"{out.name}.err{attempt}").write_text(r.stderr[-3000:])
        time.sleep(30 * (attempt + 1))
    return None


def first_json(t):
    for m in re.finditer(r"\{", t or ""):
        try:
            return json.JSONDecoder().raw_decode(t[m.start():])[0]
        except ValueError:
            pass
    return None


def main(argv):
    par = int(argv[argv.index("--parallel") + 1]) if "--parallel" in argv else 16
    cands = json.loads((HERE / "candidates.json").read_text())
    if "run" in argv:
        def one(c):
            ask(PROMPT.format(**{k: c.get(k) or "" for k in ("paper", "title", "label", "posed_by", "statement", "evidence")}), HERE / "triage" / f"{c['cid']:04d}.md")
        with cf.ThreadPoolExecutor(par) as pool:
            for n, _ in enumerate(pool.map(one, cands)):
                if n % 50 == 0:
                    print("triaged", n, flush=True)
    if "report" in argv:
        rows = []
        for c in cands:
            f = HERE / "triage" / f"{c['cid']:04d}.md"
            j = first_json(f.read_text()) if f.exists() else None
            if isinstance(j, dict):
                rows.append({**c, "triage": j})
        (HERE / "triage.json").write_text(json.dumps(rows, indent=1, ensure_ascii=False) + "\n")
        def ok(r):
            t = r["triage"]
            return t.get("status") in ("open", "unknown") and t.get("one_object") is True and (t.get("famous") or 0) <= 2
        good = sorted((r for r in rows if ok(r)), key=lambda r: (-(r["triage"].get("promise") or 0), -(r["triage"].get("decidable_check") or 0)))
        lines = ["# Shortlist", "", f"Generated by `triage.py report` from {len(rows)} parsed answers of {len(cands)} candidates. Kept: status open or unknown (from model memory), one explicit object refutes it, famous at most 2. Ranked by promise, then by how cheap the check is. Model judgments, not facts.", "", "| cid | promise | famous | check | origin | label | citing paper | first sweep |", "|---:|---:|---:|---:|---|---|---|---|"]
        for r in good:
            t, o = r["triage"], r["triage"].get("origin") or {}
            org = f"{o.get('authors', '')} ({o.get('year', '')})" if isinstance(o, dict) else str(o)
            lines.append(f"| {r['cid']} | {t.get('promise')} | {t.get('famous')} | {t.get('decidable_check')} | {org[:70]} | {(o.get('label') if isinstance(o, dict) else '') or r['label']} | {r['paper']} | {r.get('sweep_verdict', '')} |")
        (HERE / "shortlist.md").write_text("\n".join(lines) + "\n")
        print(len(rows), "parsed;", len(good), "kept")


if __name__ == "__main__":
    main(sys.argv[1:])
