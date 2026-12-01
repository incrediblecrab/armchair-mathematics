#!/usr/bin/env python3
"""Proposal swarm on Caiolo–Ferroni–Hoster Conjecture 7.3, without the Bérczi–Coron–Eur–Li paper.

  python3 -I harness/swarm.py [--proposers N] [--families K] run
  python3 -I harness/swarm.py judge report

Model calls are unlimited; sandbox runs are not (about 20 concurrent GitHub jobs per account). So breadth comes from thinking calls and sandbox time goes only to the best ideas:

  proposers    N separate GPT-6.2 Astra calls, each given the conjecture paper, what earlier no-paper runs already ruled out, and one generic lens from LENSES; each proposes ONE parametrised family and how to compute the dual Chow gamma coefficients as functions of the parameter
  aggregator   merges the proposals into at most K distinct families, ranked
  experimenters one per family, in parallel, up to 6 code turns each in this repository's network-off sandbox.yml (the same loop as harness/team.py)
  analyst      reads every report and names any candidate counterexample
  verifier     rebuilds the candidate from its construction alone and checks it exactly

LENSES (runs/swarm/lenses.md) was written by a separate Astra call never shown the conjecture, asked for 16 standard matroid families and operations; it is used as written. RULED_OUT is taken from the B3-B6 final answers (our own earlier results), not from the published disproof. Outputs runs/swarm/.
"""
import concurrent.futures as cf
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import agent  # noqa: E402
import team  # noqa: E402

OUT = agent.RUNS / "swarm"
LENSES = json.loads((agent.RUNS / "swarm" / "lenses.md").read_text())  # written by a GPT-6.2 Astra call never shown the conjecture: "list 16 standard families of matroids and standard constructions or operations"
RULED_OUT = """Earlier attempts in this project (our own results, without the construction paper) report, unverified: no counterexample of rank at most four; none among paving and sparse paving matroids of any rank; none among matroids whose simplification has at most about 14 points; none among the small binary, uniform and graphic matroids searched (smallest gamma discriminant found +420, positive)."""

PROPOSER = team.GOAL + "\n\n" + RULED_OUT + """

You are one of many independent proposers. Look at the problem through this lens only: {lens}. Propose ONE specific family of matroids, indexed by one or more parameters, that could contain a counterexample outside what is ruled out above. Give: the exact construction; why the property might fail in it (which statistics of the lattice of flats it pushes to extremes); and a concrete plan to compute the dual Chow polynomial's gamma coefficients EXACTLY as functions of the parameters (closed-form flag counts or an exact recursion), so that the sign of the discriminant can be read for large parameters rather than only tiny cases. Be concrete; no generic advice.

Output only JSON: {{"family": "<name>", "construction": "...", "why": "...", "plan": "...", "parameters": "..."}}

{paper}"""

AGGREGATOR = team.GOAL + """

Below are proposals from independent researchers. Merge duplicates and near-duplicates, drop proposals that fall inside the ruled-out classes or cannot be computed exactly, and rank the rest by how likely they are to contain a counterexample and how cheaply an exact test can show it. Output at most {k} distinct families.

""" + RULED_OUT + """

Output only JSON: [{{"id": "F1", "idea": "<construction>", "why": "...", "compute": "<exact plan>", "progress_signal": "<what result would count as progress>", "from": ["<proposal numbers>"]}}, ...]

===== PROPOSALS =====
{proposals}"""


def main(argv):
    n = int(argv[argv.index("--proposers") + 1]) if "--proposers" in argv else 48
    k = int(argv[argv.index("--families") + 1]) if "--families" in argv else 24
    OUT.mkdir(parents=True, exist_ok=True)
    if "run" in argv:
        with cf.ThreadPoolExecutor(min(n, 16)) as pool:  # about 60 concurrent model calls overloaded the API on December 1, 2026
            props = list(pool.map(lambda i: agent.ask("gpt-6.2-astra", PROPOSER.format(lens=LENSES[i % len(LENSES)], paper=team.PAPER), OUT / "proposers" / f"p{i:02d}.md", "xhigh"), range(n)))  # max effort timed out at 3600 s
        good = [(i, team.first_json(p, "{")) for i, p in enumerate(props)]
        good = [(i, j) for i, j in good if isinstance(j, dict)]
        print("proposals", len(good), "of", n, flush=True)
        fams = team.first_json(agent.ask("gpt-6.2-astra", AGGREGATOR.format(k=k, proposals="\n\n".join(f"[{i}] lens: {LENSES[i % len(LENSES)]}\n{json.dumps(j, indent=1)}" for i, j in good)), OUT / "aggregator.md", "high"), "[") or []
        fams = [f for f in fams if isinstance(f, dict)][:k]
        print("families", len(fams), flush=True)
        with cf.ThreadPoolExecutor(len(fams) or 1) as pool:
            reports = list(pool.map(lambda fi: team.loop(team.EXPERIMENTER.format(turns=6, hyp=json.dumps(fi[1], indent=1), scout="(none)", log="(this is a one-round swarm: no log)", paper=team.PAPER), OUT / f"exp{fi[0] + 1:02d}", 6, "REPORT"), enumerate(fams)))
        rep = "\n\n".join(f"===== REPORT on {f.get('id', '')}: {f.get('idea', '')[:200]} =====\n{r}" for f, r in zip(fams, reports))
        a = team.first_json(agent.ask("gpt-6.2-astra", team.ANALYST.format(log="(none)", reports=rep[:900000]), OUT / "analyst.md", "max"), "{") or {}
        (OUT / "analyst.json").write_text(json.dumps(a, indent=1))
        cand = a.get("candidate")
        final = f"FINAL (swarm): no candidate counterexample from {len(fams)} families.\n\nLOG:\n{a.get('log', '')}"
        if isinstance(cand, dict) and cand.get("construction"):
            v = team.loop(team.VERIFIER.format(turns=8, construction=cand["construction"], certificate=cand.get("claimed_certificate", ""), paper=team.PAPER), OUT / "verifier", 8, "VERDICT")
            vj = team.first_json(v, "{") or {}
            (OUT / "verdict.json").write_text(json.dumps(vj, indent=1))
            final = f"FINAL (swarm): candidate {'CONFIRMED' if vj.get('refutes') is True else 'not confirmed'} by the independent verifier.\n\nCONSTRUCTION:\n{cand['construction']}\n\nVERIFIER:\n{v}\n\nLOG:\n{a.get('log', '')}"
        (OUT / "final.md").write_text(final)
        print(final.split("\n", 1)[0], flush=True)


if __name__ == "__main__":
    main(sys.argv[1:])
