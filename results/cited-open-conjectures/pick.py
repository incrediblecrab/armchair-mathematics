#!/usr/bin/env python3
"""Stage 1: pick the cited conjectures to triage.

  python3 -I pick.py

Reads ../arxiv-sweeps/all_conjectures.json (every conjecture or open question that GPT-6.2 Astra extracted from 910 papers posted October 1 to November 30, 2026) and keeps the ones a paper cites from earlier work rather than poses itself, that one explicit object would refute (universal), and whose small cases can be checked exactly (small_cases >= 2). Each is joined against the first sweep's queue (../arxiv-sweeps/queue.json) and its verdicts, so work already done is not repeated. Writes candidates.json.
"""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
SWEEP = HERE.parent / "arxiv-sweeps"


def key(c):
    return (c.get("paper"), c.get("label"), (c.get("statement") or "")[:200])


def main():
    allc = json.loads((SWEEP / "all_conjectures.json").read_text())
    queue = json.loads((SWEEP / "queue.json").read_text())
    qidx = {key(c): i for i, c in enumerate(queue)}
    out = []
    for c in allc:
        if "this paper" in (c.get("posed_by") or "this paper").lower():
            continue
        if not c.get("universal") or (c.get("small_cases") or 0) < 2:
            continue
        rec = {k: c.get(k) for k in ("statement", "label", "posed_by", "paper", "title", "evidence", "kill_test", "small_cases", "counterexample_odds", "score")}
        i = qidx.get(key(c))
        if i is not None:
            rec["sweep_index"] = i
            v = SWEEP / "kill" / str(i) / "verdict.json"
            if v.exists():
                rec["sweep_verdict"] = json.loads(v.read_text()).get("status")
        out.append(rec)
    out.sort(key=lambda r: -(r.get("score") or 0))
    for n, r in enumerate(out):
        r["cid"] = n
    (HERE / "candidates.json").write_text(json.dumps(out, indent=1, ensure_ascii=False) + "\n")
    print(len(out), "candidates;", sum("sweep_index" in r for r in out), "already in the first sweep's queue")


if __name__ == "__main__":
    main()
