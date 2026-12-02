#!/usr/bin/env python3
"""Think-only extremes swarm: many independent GPT-6.2 Astra calls reason without code, each committing to one family and a short exact program; the sandbox then runs the programs.

  python3 -I harness/think.py TARGET_DIR [--n N] run

Model calls are unlimited, sandbox jobs are not, so this arm spends calls, not jobs. Each call sees only the conjecture's paper, the statement (from the pipeline's reader) and the generic extremes method of harness/auto.py; it returns one family and one self-contained Python program that computes the deciding quantity exactly for parameters large enough to matter. Each program runs once on sandbox.yml (300 s, network off). Any program that reports a violation goes to the same independent verifier as the pipeline (Target.analyse). Same human input as the pipeline: the paper and the label. Outputs TARGET_DIR/think/.
"""
import concurrent.futures as cf
import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from auto import Target, ask, first_json  # noqa: E402

PROMPT = """{goal}

Work by reasoning, not by trial runs. Use the extremes method: find the smallest setting where the statement can fail and reduce failure there to explicit inequalities in a few statistics; let a family grow with a size parameter and describe each statistic by its growth rate; find the extreme regime that makes the statement fail or come closest; then commit to ONE concrete family realising that regime.

Return one self-contained Python 3 program (standard library, numpy, sympy, networkx, scipy, python-sat; no network; finishes within 250 seconds) that computes the deciding quantity EXACTLY for this family at parameter values large enough to matter, and prints a final JSON line {{"violates": true|false, "parameters": "...", "value": "...", "construction": "<everything needed to rebuild the object>"}}. Prefer closed forms or exact recursions in the parameter over enumeration.

Output: a short paragraph on the reasoning, then the program in one ```python fenced block.

===== PAPER =====
{paper}"""


def main(argv):
    t = Target(argv[0])
    n = int(argv[argv.index("--n") + 1]) if "--n" in argv else 100
    t.statement = ask(f"Find the statement labelled \"{t.spec['label']}\" in the paper below. Quote it exactly, then list the definitions and conventions from the paper that it depends on, quoted. Output only that.\n\n===== PAPER =====\n{t.paper}", t.d / "statement.md", "high") or ""
    d = t.d / "think"

    def one(i):
        r = ask(PROMPT.format(goal=t.goal(), paper=t.paper), d / f"t{i:03d}.md")
        m = re.search(r"```python\n(.*?)```", r or "", re.S)
        if not m:
            return i, None
        out = t.run_code(m.group(1), d / f"t{i:03d}", 1)
        js = [first_json(l, "{") for l in out.splitlines() if l.strip().startswith("{")]
        js = [j for j in js if isinstance(j, dict)]
        return i, (js[-1] if js else {"violates": None, "note": out[-300:]})

    with cf.ThreadPoolExecutor(min(n, 24)) as pool:
        res = list(pool.map(one, range(n)))
    (d / "results.json").write_text(json.dumps([{"i": i, "result": r} for i, r in res], indent=1))
    hits = [(i, r) for i, r in res if isinstance(r, dict) and r.get("violates") is True]
    print(len(res), "calls;", sum(1 for _, r in res if r), "programs ran;", len(hits), "claimed violations", flush=True)
    for i, r in hits:
        if t.analyse(f"===== THINK-ONLY CLAIM t{i:03d} =====\n{json.dumps(r)}\n\nPROGRAM AND REASONING:\n{(d / f't{i:03d}.md').read_text()[:40000]}", d / f"t{i:03d}-check"):
            print("CONFIRMED by the verifier:", i, flush=True)
            break


if __name__ == "__main__":
    main(sys.argv[1:])
