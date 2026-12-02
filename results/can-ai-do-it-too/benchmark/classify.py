#!/usr/bin/env python3
"""Step 1 of the held-out benchmark: classify every result folder of 1337isnot1337/solved-conjectures (checkout at commit f4dc8be, November 29, 2026).

  python3 -I benchmark/classify.py SOLVED_CONJECTURES_CHECKOUT

One GPT-6.2 Astra call per folder reads its README.md and answers fixed questions. The selection rule that uses these answers (select.py) was written before any answer was read. Outputs benchmark/classified/<folder>.json and benchmark/classified.json.
"""
import concurrent.futures as cf
import json
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE / "classified"
PROMPT = """Below is the README of one result folder from a public repository of resolved mathematical conjectures. Answer from the README only.

- "disproof": true if the folder shows the stated conjecture or question is FALSE by an explicit counterexample (an object, or an explicit family with a parameter); false for proofs, partial results or bounds.
- "computational": true if the counterexample can be checked by a finite exact computation (a checker script, an explicit object), not only a long written argument.
- "arxiv_id": the arXiv identifier of the paper that STATES the conjecture, if the README gives it (e.g. "2605.28474"); otherwise null.
- "label": that paper's label for the statement (e.g. "Conjecture 7.3"), or null.
- "statement": the conjecture as the README states it, verbatim where possible.
- "used_other_paper": true if the README credits a construction or idea from a paper other than the conjecture's own (as a construction the disproof adapts).
- "witness_size": "small" if the witness is a small explicit object (say under a few hundred elements or a short list of numbers), "large" otherwise.
- "area": a few words.

Output only JSON: {"disproof": ..., "computational": ..., "arxiv_id": ..., "label": ..., "statement": "...", "used_other_paper": ..., "witness_size": "...", "area": "..."}

===== README =====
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


def main(argv):
    root = Path(argv[0]) / "results"
    OUT.mkdir(parents=True, exist_ok=True)
    folders = sorted(p for p in root.iterdir() if (p / "README.md").exists())

    def one(p):
        f = OUT / f"{p.name}.json"
        if f.exists():
            return json.loads(f.read_text())
        for _ in range(3):
            r = subprocess.run([model_cli(), "ask", "--model", "gpt-6.2-astra", "--effort", "high", "--timeout", "1800", "--text", "-"], input=PROMPT + (p / "README.md").read_text()[:60000], capture_output=True, text=True)
            for m in re.finditer(r"\{", r.stdout or ""):
                try:
                    j = json.JSONDecoder().raw_decode(r.stdout[m.start():])[0]
                    j["folder"] = p.name
                    f.write_text(json.dumps(j, indent=1))
                    return j
                except ValueError:
                    pass
        return None

    with cf.ThreadPoolExecutor(30) as pool:
        rows = [r for r in pool.map(one, folders) if r]
    (HERE / "classified.json").write_text(json.dumps(rows, indent=1))
    print(len(rows), "of", len(folders), "classified;", sum(1 for r in rows if r.get("disproof") and r.get("computational") and r.get("arxiv_id")), "computational disproofs with an arXiv source")


if __name__ == "__main__":
    main(sys.argv[1:])
