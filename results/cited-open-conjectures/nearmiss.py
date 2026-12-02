#!/usr/bin/env python3
"""The near-miss rule fixed before the first run (README, "Rules"): further replicates go to targets whose research log records a near miss, chosen from the logs, not from the outcome.

One GPT-6.2 Astra call per finished replicate without a verifier-confirmed counterexample reads its log.md and FINAL.md and says whether the log records a near miss: a construction whose deciding quantity came within a stated small margin of violating the statement, or a family whose trend points toward a violation just beyond the parameters tested. The rule, fixed here before it is applied: a target with at least one replicate judged a near miss gets three more plain replicates (-r3, -r4, -r5), once. Targets listed in known-before-run.md are skipped.

  python3 -I nearmiss.py judge [PARALLEL]   writes nearmiss/<run>.md (cached)
  python3 -I nearmiss.py queue              appends -r3..-r5 for near-miss targets to queue.txt; writes nearmiss.md
"""
import json
import re
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE / "nearmiss"
MODEL = "gpt-6.2-astra"

PROMPT = """Below is the research log of an automated search for a counterexample to a mathematical statement, and its final report. No counterexample was confirmed. Decide from the log alone whether it records a NEAR MISS: a specific construction or family whose deciding quantity came within a small stated margin of violating the statement, or whose measured trend points to a violation just beyond the parameters actually tested, with that next step left untested. A search that only confirmed the statement on many cases, or whose best margin was far from violation, is not a near miss. Output only JSON:
{{"near_miss": true|false, "closest": "the construction and the exact margin reached, quoted from the log", "untested": "the concrete next step the log leaves untested", "strength": 0-10}}

===== STATEMENT =====
{statement}

===== RESEARCH LOG =====
{log}

===== FINAL REPORT =====
{final}
"""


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


def known():
    f = HERE / "known-before-run.md"
    return {l.split(":", 1)[0] for l in f.read_text().splitlines() if ":" in l} if f.exists() else set()


def finished():
    k = known()
    for d in sorted((HERE / "targets").glob("c????-*")):
        if (d / "FINAL.md").exists() and not (d / "SUCCESS.md").exists() and d.name.split("-")[0] not in k and (d / "log.md").exists():
            yield d


def judge(d):
    out = OUT / f"{d.name}.md"
    if out.exists() and out.read_text().strip():
        return d.name, "cached"
    prompt = PROMPT.format(statement=(d / "statement.md").read_text(), log=(d / "log.md").read_text()[-400000:], final=(d / "FINAL.md").read_text()[:50000])
    for _ in range(3):
        r = subprocess.run([model_cli(), "ask", "--model", MODEL, "--effort", "xhigh", "--timeout", "1800", "--text", "-"], input=prompt, capture_output=True, text=True)
        if r.returncode == 0 and "{" in r.stdout:
            out.write_text(r.stdout)
            return d.name, "ok"
    return d.name, "failed"


def parse(t):
    m = re.search(r"\{.*\}", t, re.S)
    try:
        return json.loads(m.group(0)) if m else None
    except json.JSONDecodeError:
        return None


def main(argv):
    OUT.mkdir(exist_ok=True)
    if argv[0] == "judge":
        with ThreadPoolExecutor(int(argv[1]) if len(argv) > 1 else 24) as ex:
            for name, st in ex.map(judge, list(finished())):
                print(name, st, flush=True)
    elif argv[0] == "queue":
        k, rows, hits = known(), [], set()
        for f in sorted(OUT.glob("*.md")):
            j = parse(f.read_text()) or {}
            cid = f.stem.split("-")[0]
            rows.append(f"| {f.stem} | {'yes' if j.get('near_miss') else 'no'} | {j.get('strength', '')} | {str(j.get('closest', ''))[:220].replace('|', '/')} |")
            if j.get("near_miss") and cid not in k:
                hits.add(cid)
        queue = HERE / "queue.txt"
        listed = set(queue.read_text().split())
        add = []
        for cid in sorted(hits):
            base = HERE / "targets" / cid
            src = base / ("statement-corrected.md" if (base / "statement-corrected.md").exists() else "statement.md")
            for i in (3, 4, 5):
                name = f"{cid}-r{i}"
                if name in listed:
                    continue
                r = HERE / "targets" / name
                r.mkdir(exist_ok=True)
                for fn in ("target.json", "paper.txt"):
                    if not (r / fn).exists():
                        shutil.copy(base / fn, r / fn)
                if not (r / "statement.md").exists():
                    shutil.copy(src, r / "statement.md")
                add.append(name)
        if add:
            with open(queue, "a") as f:
                f.write("# near-miss replicates (nearmiss.py)\n" + "\n".join(add) + "\n")
        (HERE / "nearmiss.md").write_text("# Near-miss judgments\n\nOne GPT-6.2 Astra call per finished replicate without a confirmed counterexample (`nearmiss.py`). A target with any replicate judged a near miss gets three more plain replicates, once.\n\n"
                                          f"Targets given near-miss replicates: {', '.join(sorted(hits)) or 'none'}.\n\n| Run | Near miss | Strength | Closest approach (from the log) |\n|---|---|---:|---|\n" + "\n".join(rows) + "\n")
        print("near-miss targets:", " ".join(sorted(hits)), "| queued", len(add))


if __name__ == "__main__":
    main(sys.argv[1:])
