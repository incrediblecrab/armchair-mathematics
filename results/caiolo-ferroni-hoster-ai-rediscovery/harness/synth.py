#!/usr/bin/env python3
"""Cross-pollination round on Caiolo–Ferroni–Hoster Conjecture 7.3, without the Bérczi–Coron–Eur–Li paper.

  python3 -I harness/synth.py [--synths N] [--families K] run

Each no-paper run so far worked alone: the teams kept their own logs, the solvers their own transcripts. Here N separate GPT-6.2 Astra synthesizers each read ALL of that earlier no-paper work (every team's research log, the swarm's final report, and every B3-B7 solver's final answer), unselected and unannotated, and propose constructions that combine ideas from different runs. An aggregator merges them into at most K families; experimenters test each in this repository's sandbox.yml; an analyst and an independent verifier follow, as in harness/swarm.py.

Disclosure (also in the README): this round was added on December 1, 2026 after the near-misses were seen to lie in different runs. Nothing in the prompt says which runs or ideas to combine, and no run is selected or highlighted; the corpus is everything, in a fixed order. Outputs runs/synth/.
"""
import concurrent.futures as cf
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import agent  # noqa: E402
import team  # noqa: E402

OUT = agent.RUNS / "synth"


def corpus():
    parts = []
    for d in sorted((agent.RUNS / "team").glob("T*")):
        if (d / "log.md").exists():
            parts.append(f"===== TEAM {d.name} RESEARCH LOG =====\n{(d / 'log.md').read_text()}")
    a = agent.RUNS / "swarm" / "analyst.json"
    if a.exists():
        parts.append("===== SWARM FINAL REPORT =====\n" + json.loads(a.read_text()).get("log", ""))
    for f in sorted((agent.RUNS / "solve").glob("B[3-7]/*/transcript.json")):
        tr = json.loads(f.read_text())
        if tr and tr[-1].get("final"):
            parts.append(f"===== SOLVER {f.parent.parent.name}/{f.parent.name} FINAL ANSWER =====\n{tr[-1]['reply'][:6000]}")
    return "\n\n".join(parts)


SYNTH = team.GOAL + """

Below is everything earlier independent attempts in this project produced (none found a counterexample): research logs of eight teams, a swarm's final report, and the final answers of many single solvers. They worked separately and never saw each other's work. Read all of it. Propose up to three constructions that COMBINE ideas from different attempts in a way none of them tried, each with a concrete exact test (closed-form counts or exact recursions in the parameters, so large parameters can be read, not only tiny cases). Avoid repeating what the attempts already excluded.

Output only JSON: [{{"family": "...", "construction": "...", "combines": "<which attempts' ideas>", "why": "...", "plan": "..."}}, ...]

===== EARLIER ATTEMPTS =====
{corpus}

{paper}"""


def main(argv):
    n = int(argv[argv.index("--synths") + 1]) if "--synths" in argv else 12
    k = int(argv[argv.index("--families") + 1]) if "--families" in argv else 12
    OUT.mkdir(parents=True, exist_ok=True)
    if "run" not in argv:
        return
    c = corpus()
    (OUT / "corpus-chars.txt").write_text(str(len(c)) + "\n")
    with cf.ThreadPoolExecutor(min(n, 12)) as pool:
        outs = list(pool.map(lambda i: agent.ask("gpt-6.2-astra", SYNTH.format(corpus=c[:700000], paper=team.PAPER), OUT / "synth" / f"s{i:02d}.md", "xhigh"), range(n)))
    props = []
    for i, o in enumerate(outs):
        js = team.first_json(o, "[") or []
        props += [(i, j) for j in js if isinstance(j, dict)]
    print("proposals", len(props), flush=True)
    import swarm
    fams = team.first_json(agent.ask("gpt-6.2-astra", swarm.AGGREGATOR.format(k=k, proposals="\n\n".join(f"[{i}] {json.dumps(j, indent=1)}" for i, j in props)), OUT / "aggregator.md", "high"), "[") or []
    fams = [f for f in fams if isinstance(f, dict)][:k]
    print("families", len(fams), flush=True)
    with cf.ThreadPoolExecutor(len(fams) or 1) as pool:
        reports = list(pool.map(lambda fi: team.loop(team.EXPERIMENTER.format(turns=8, hyp=json.dumps(fi[1], indent=1), scout="(none)", log="(cross-pollination round: see the hypothesis)", paper=team.PAPER), OUT / f"exp{fi[0] + 1:02d}", 8, "REPORT"), enumerate(fams)))
    rep = "\n\n".join(f"===== REPORT on {f.get('id', '')}: {f.get('idea', '')[:200]} =====\n{r}" for f, r in zip(fams, reports))
    a = team.first_json(agent.ask("gpt-6.2-astra", team.ANALYST.format(log="(none)", reports=rep[:900000]), OUT / "analyst.md", "xhigh"), "{") or {}
    (OUT / "analyst.json").write_text(json.dumps(a, indent=1))
    cand = a.get("candidate")
    final = f"FINAL (synthesis): no candidate counterexample from {len(fams)} families.\n\nLOG:\n{a.get('log', '')}"
    if isinstance(cand, dict) and cand.get("construction"):
        v = team.loop(team.VERIFIER.format(turns=8, construction=cand["construction"], certificate=cand.get("claimed_certificate", ""), paper=team.PAPER), OUT / "verifier", 8, "VERDICT")
        vj = team.first_json(v, "{") or {}
        (OUT / "verdict.json").write_text(json.dumps(vj, indent=1))
        final = f"FINAL (synthesis): candidate {'CONFIRMED' if vj.get('refutes') is True else 'not confirmed'} by the independent verifier.\n\nCONSTRUCTION:\n{cand['construction']}\n\nVERIFIER:\n{v}\n\nLOG:\n{a.get('log', '')}"
    (OUT / "final.md").write_text(final)
    print(final.split("\n", 1)[0], flush=True)


if __name__ == "__main__":
    main(sys.argv[1:])
