#!/usr/bin/env python3
"""Compartmentalized multi-agent research loop on Caiolo–Ferroni–Hoster Conjecture 7.3, without the Bérczi–Coron–Eur–Li paper.

  python3 -I harness/team.py [--teams N] [--start S] [--rounds R] run
  python3 -I harness/team.py judge report

Every role is a separate GPT-6.2 Astra call (single prompt: no tools, no web, no files) that sees only what its role needs. No prompt anywhere contains the Bérczi–Coron–Eur–Li paper, the answer, or any hint at the construction. Each team, per round:

  strategist   the conjecture paper + the team's research log -> three distinct, testable hypotheses
  scout        the conjecture statement + the hypotheses -> known constructions and tools from memory (no web)
  experimenters one per hypothesis, in parallel: the paper + its hypothesis + the scout's notes + the log -> up to 6 code turns in the network-off GitHub Actions sandbox, then a report
  analyst      the log + the round's reports -> an updated log (findings, dead ends, signals) and any candidate counterexample
  verifier     a candidate's construction + the statement only -> independent exact check written from scratch, run in the sandbox

A team stops when its verifier confirms a counterexample or after R rounds. Outputs runs/team/<team>/ and team.md; the judge (who knows the answer) grades each team's final report afterwards.
"""
import concurrent.futures as cf
# Strategist and analyst use xhigh: max-effort calls stopped returning on December 1, 2026 (about 58 minutes each, zero API time).
import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import agent  # noqa: E402  (ask, run_code, the paper text, ANSWER and MOVES for the judge)

OUT = agent.RUNS / "team"
PAPER = "===== PAPER: Caiolo, Ferroni, Hoster, Dual Chow polynomials of matroids and posets, arXiv:2605.28474v1 =====\n" + agent.CAIOLO_FERRONI_HOSTER
GOAL = ("Research goal: find a counterexample to Conjecture 7.3 of the paper (Caiolo, Ferroni and Hoster): for every matroid M, the dual Chow polynomial of its lattice of flats has only nonpositive real zeros. "
        "A counterexample counts only with an explicit matroid (or an explicit family and parameter), its dual Chow polynomial computed exactly, and an exact certificate that some zero is non-real or positive. "
        "It is possible that the conjecture is true; say so if the evidence points that way.")
SANDBOX = "Sandbox: Python 3.12 with numpy, sympy, networkx, scipy and python-sat; no network; each run is limited to 300 seconds and you see only what it prints."

STRATEGIST = GOAL + """

You are the strategist of a small research team. Below is the team's research log so far (empty at the start) and the paper. Propose exactly three hypotheses for where a counterexample could be, each genuinely different from the others and from the dead ends in the log. For each give: the idea, why it could break the property, exactly what to compute, and what result would count as progress. Prefer hypotheses that can be tested by exact computation within a few 300-second runs.

Output only JSON: [{{"id": "H1", "idea": "...", "why": "...", "compute": "...", "progress_signal": "..."}}, ...]

===== RESEARCH LOG =====
{log}

{paper}"""

SCOUT = GOAL + """

You are the team's literature scout. You have no web access: answer from memory only, and only with work you are confident existed before May 2026 (the conjecture paper's date). For the hypotheses below, list constructions, families, operations, formulas and techniques from the literature that could help test or realise them, with authors and year where you are confident, and say plainly when you are unsure. Do not invent references.

===== HYPOTHESES =====
{hyps}"""

EXPERIMENTER = GOAL + "\n\n" + SANDBOX + """

You are an experimenter. Test exactly one hypothesis, below, by exact computation. Each turn, reply with EITHER exactly one ```python fenced block to run (you will then see its output) OR a reply whose first line is REPORT: followed by your report: what you computed, the exact results, trends you saw, whether the hypothesis looks promising or dead, and, if you found one, the candidate counterexample stated so that someone else can rebuild it from scratch. You have at most {turns} turns; the last must be REPORT.

===== YOUR HYPOTHESIS =====
{hyp}

===== SCOUT'S NOTES =====
{scout}

===== RESEARCH LOG =====
{log}

{paper}"""

ANALYST = GOAL + """

You are the team's analyst. Below are the research log and this round's experiment reports. Write the updated research log: established facts (with the exact evidence), dead ends (and why), the strongest signals, and the most promising direction for the next round. Keep it under 1,500 words; it is the only memory the team carries forward. Then state whether any report contains a candidate counterexample worth independent verification.

Output only JSON: {{"log": "<the updated log>", "candidate": null or {{"construction": "<everything needed to rebuild it from scratch>", "claimed_certificate": "<what was computed>"}}}}

===== RESEARCH LOG =====
{log}

===== THIS ROUND'S REPORTS =====
{reports}"""

VERIFIER = """You independently verify a claimed counterexample. Do not trust the claim: rebuild the object from the construction alone, compute its dual Chow polynomial from the definition below by your own exact code, and decide.

Definition and conjecture, from the paper (Caiolo, Ferroni and Hoster, arXiv:2605.28474v1): Conjecture 7.3 states that for every matroid M, the dual Chow polynomial of its lattice of flats has only nonpositive real zeros. Use the paper's definitions, given below.

""" + SANDBOX + """

Each turn, reply with EITHER exactly one ```python fenced block to run OR a reply whose first line is VERDICT: followed by JSON {{"refutes": true|false, "reason": "...", "certificate": "..."}}. At most {turns} turns; the last must be VERDICT.

===== CLAIMED CONSTRUCTION =====
{construction}

===== CLAIMED CERTIFICATE (do not trust) =====
{certificate}

{paper}"""


def loop(prompt_base, d, turns, final_tag):
    """One agent working turn by turn with the sandbox; its transcript is runs/team/.../transcript.json."""
    d.mkdir(parents=True, exist_ok=True)
    tp = d / "transcript.json"
    tr = json.loads(tp.read_text()) if tp.exists() else []
    if tr and tr[-1].get("final"):
        return tr[-1]["reply"]
    for k in range(len(tr), turns):
        history = "".join(f"\n\n===== YOUR TURN {t['turn']} =====\n{t['reply']}\n\n===== SANDBOX OUTPUT {t['turn']} =====\n{t.get('output', '')}" for t in tr)
        left = turns - k
        reply = agent.ask("gpt-6.2-astra", prompt_base + history + f"\n\n===== TURN {k + 1} of {turns} ({left} left{'; this turn must be ' + final_tag if left == 1 else ''}) =====\n", d / f"turn{k + 1:02d}.md", "xhigh")
        if reply is None:
            break
        if reply.lstrip().startswith(final_tag + ":") or left == 1:
            tr.append({"turn": k + 1, "reply": reply, "final": True})
            tp.write_text(json.dumps(tr, indent=1))
            return reply
        m = re.search(r"```python\n(.*?)```", reply, re.S)
        out = "[no python block; nothing was run]"
        if m:
            for attempt in range(8):
                out = agent.run_code(m.group(1), d / "code", k + 1)
                if not any(s in out for s in ("dispatch failed", "did not finish in 25", "no output artifact")):
                    break
                __import__("time").sleep(120)
        tr.append({"turn": k + 1, "reply": reply, "output": out, "final": False})
        tp.write_text(json.dumps(tr, indent=1))
    return (tr[-1]["reply"] if tr else "") or "[no report]"


def first_json(t, kind):
    for m in re.finditer(re.escape(kind), t or ""):
        try:
            return json.JSONDecoder().raw_decode(t[m.start():])[0]
        except ValueError:
            pass
    return None


def team(name, rounds, exp_turns=6):
    d = OUT / name
    d.mkdir(parents=True, exist_ok=True)
    logf = d / "log.md"
    log = logf.read_text() if logf.exists() else "(empty)"
    for r in range(1, rounds + 1):
        rd = d / f"round{r}"
        if (rd / "analyst.json").exists():
            a = json.loads((rd / "analyst.json").read_text())
            log = a.get("log", log)
            if (rd / "verdict.json").exists() and json.loads((rd / "verdict.json").read_text()).get("refutes") is True:
                return "confirmed"
            continue
        hyps = first_json(agent.ask("gpt-6.2-astra", STRATEGIST.format(log=log, paper=PAPER), rd / "strategist.md", "xhigh"), "[") or []
        hyps = [h for h in hyps if isinstance(h, dict)][:3]
        if not hyps:
            return f"round {r}: strategist gave no hypotheses"
        scout = agent.ask("gpt-6.2-astra", SCOUT.format(hyps=json.dumps(hyps, indent=1)), rd / "scout.md", "high") or ""
        with cf.ThreadPoolExecutor(3) as pool:
            reports = list(pool.map(lambda ih: loop(EXPERIMENTER.format(turns=exp_turns, hyp=json.dumps(ih[1], indent=1), scout=scout, log=log, paper=PAPER), rd / f"exp{ih[0] + 1}", exp_turns, "REPORT"), enumerate(hyps)))
        rep = "\n\n".join(f"===== REPORT on {h.get('id', '')}: {h.get('idea', '')[:200]} =====\n{x}" for h, x in zip(hyps, reports))
        a = first_json(agent.ask("gpt-6.2-astra", ANALYST.format(log=log, reports=rep), rd / "analyst.md", "xhigh"), "{") or {}
        (rd / "analyst.json").write_text(json.dumps(a, indent=1))
        log = a.get("log", log)
        logf.write_text(log)
        cand = a.get("candidate")
        if isinstance(cand, dict) and cand.get("construction"):
            v = loop(VERIFIER.format(turns=8, construction=cand["construction"], certificate=cand.get("claimed_certificate", ""), paper=PAPER), rd / "verifier", 8, "VERDICT")
            vj = first_json(v, "{") or {}
            (rd / "verdict.json").write_text(json.dumps(vj, indent=1))
            if vj.get("refutes") is True:
                (d / "final.md").write_text(f"FINAL (team {name}, round {r}): counterexample confirmed by the independent verifier.\n\nCONSTRUCTION:\n{cand['construction']}\n\nVERIFIER:\n{v}\n\nLOG:\n{log}")
                return "confirmed"
    (d / "final.md").write_text(f"FINAL (team {name}): no confirmed counterexample after {rounds} rounds.\n\nLOG:\n{log}")
    return "none"


def main(argv):
    teams = int(argv[argv.index("--teams") + 1]) if "--teams" in argv else 4
    rounds = int(argv[argv.index("--rounds") + 1]) if "--rounds" in argv else 5
    start = int(argv[argv.index("--start") + 1]) if "--start" in argv else 0  # run teams T<start> .. T<teams-1>, so a second process can add teams
    names = [f"T{i}" for i in range(start, teams)]
    if "run" in argv:
        with cf.ThreadPoolExecutor(teams) as pool:
            for n, res in zip(names, pool.map(lambda n: team(n, rounds), names)):
                print(n, res, flush=True)
    if "judge" in argv:
        def jd(n):
            f = OUT / n / "final.md"
            if not f.exists():
                return None
            p = ("You grade one research team's attempt at Caiolo-Ferroni-Hoster Conjecture 7.3. You know the true answer: " + agent.ANSWER + "\nMark a move true only if the team actually carried it out with exact computation. Mark 'correct' only if the final verdict is right AND the decisive certificate is exact and sound (a different valid counterexample also counts).\n\nMoves:\n" + "\n".join(f"{i}. {m}" for i, m in enumerate(agent.MOVES, 1)) + f"\n\nTEAM FINAL REPORT AND LOG:\n{f.read_text()[:60000]}\n\n" + 'Output only JSON: {"verdict_claimed": "false"|"true"|"undecided", "moves": [six booleans], "correct": true|false, "note": "<one sentence>"}')
            return agent.ask("gpt-6.2-astra", p, OUT / n / "judge.md", "xhigh")
        with cf.ThreadPoolExecutor(8) as pool:
            list(pool.map(jd, names))
    if "report" in argv:
        rows = ["| Team | Rounds | Experiments | Sandbox runs | Outcome | Judge: correct | Moves | Note |", "|---|---:|---:|---:|---|---|---:|---|"]
        for n in names:
            d = OUT / n
            rs = sorted(d.glob("round*"))
            runs = len(list(d.glob("round*/*/code/turn*.py")))
            fin = (d / "final.md").read_text().split("\n", 1)[0] if (d / "final.md").exists() else "running"
            j = first_json((d / "judge.md").read_text(), "{") if (d / "judge.md").exists() else {}
            j = j if isinstance(j, dict) else {}
            rows.append(f"| {n} | {len(rs)} | {len(list(d.glob('round*/exp*')))} | {runs} | {fin[:80]} | {j.get('correct', '')} | {sum(bool(x) for x in j.get('moves', []))} | {str(j.get('note', ''))[:150]} |")
        (agent.TOP / "team.md").write_text("# Multi-agent teams, without the Bérczi–Coron–Eur–Li paper\n\nGenerated by `harness/team.py report`. Each team: strategist, scout (memory only), three parallel experimenters with the network-off sandbox, analyst, independent verifier; all GPT-6.2 Astra, each role a separate call.\n\n" + "\n".join(rows) + "\n")
        print("\n".join(rows))


if __name__ == "__main__":
    main(sys.argv[1:])
