#!/usr/bin/env python3
"""Phase A2: operations research and supply chain, harvested with phase A's own scripts, prompts and standards. No counterexample runs.

  python3 -I a2.py harvest list          arXiv listings of math.OC, cs.DS, econ.GN and eess.SY, October 1 to November 30, 2026 (a2/arxiv/)
  python3 -I a2.py screen                the cs.DS relevance screen (a2/arxiv/cs-ds-screen.json, answers in a2/screen/)
  python3 -I a2.py harvest cands         papers, candidates and the seeded tier-2 pool (only after the screen)
  python3 -I a2.py harvest fetch         texts into the shared, git-ignored papers/
  python3 -I a2.py extract --pool run report
  python3 -I a2.py triage run report
  python3 -I a2.py prior queries search judge report
  python3 -I a2.py prior --sids a2/location-gate.txt queries search judge

This file only points phase A's modules at phase A2's inputs and outputs; every prompt, cue, cut, effort, keep rule and search comes from harvest.py, extract.py, triage.py, prior.py and common.py by import, unchanged. What differs:
- categories: math.OC, cs.DS, econ.GN and eess.SY, all one field, "Operations research". A paper whose primary category is one of these, or another non-mathematical category, counts there; one whose primary is mathematical other than math.OC (math.PR, math.CO, cs.DM, ...) gets its own row, as in phase A.
- cs.DS is screened: a paper that enters only through cs.DS (listed in none of the other three) is kept only if GPT-6.1 Sol, reading its title and abstract in a batch of up to 40, says it is about scheduling, packing, routing, facility location, inventory, matching markets, network flows, online algorithms or approximation ratios. The screen runs before the first candidate list, so the seeded tier-2 pool is drawn from screened papers only.
- dedupe: papers listed by phase A (arxiv/papers.json, every listed paper, not only candidates) are excluded, besides those of ../arxiv-sweeps/ and ../cited-open-conjectures/ that harvest.prior_ids already excludes.
- prior work: GitHub issue searches include pull requests (prior.INCLUDE_PRS), which phase A's did not.
- models: GPT-6.2 Astra for extraction, triage and the prior-work judge, as in phase A; GPT-6.1 Sol for the cs.DS screen and the prior-work search phrases (MINOR below). Each line of a2/calls.jsonl names its model.
- every output, and the per-call token log, is under a2/; paper texts share phase A's papers/ folder (the id sets are disjoint).
"""
import concurrent.futures as cf
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import common  # noqa: E402
import extract  # noqa: E402
import harvest  # noqa: E402
import prior  # noqa: E402
import triage  # noqa: E402
from common import base_id, first_json  # noqa: E402

HERE = common.HERE
A2 = HERE / "a2"
ARX = A2 / "arxiv"
CATS = ["math.OC", "cs.DS", "econ.GN", "eess.SY"]
FIELD = {c: "Operations research" for c in CATS}
SCREEN = ARX / "cs-ds-screen.json"
BATCH = 40

SCREEN_PROMPT = """Below are the titles and abstracts of papers listed in arXiv's cs.DS (data structures and algorithms) category. For each paper, decide from its title and abstract alone whether it is about at least one of these topics: scheduling, packing, routing, facility location, inventory, matching markets, network flows, online algorithms, approximation ratios.

Output only JSON: a list with one object per paper, in the order given: {{"id": "<the id as given>", "keep": true or false, "topics": ["<each topic from the list above that applies; empty if none>"]}}.

===== {n} PAPERS =====
{papers}"""

# Models. GPT-6.2 Astra (common.MODEL) for extraction, triage and the prior-work judge, as in phase A, so the funnel stays comparable; GPT-6.1 Sol, at the user's direction of December 4, 2026, for the two minor steps: the cs.DS screen and the prior-work search phrases. common.ask() reads common.MODEL at call time (for the command and for the usage filter), and each invocation of this script runs one stage, so setting it per stage is enough. Every line of a2/calls.jsonl names its model.
ASTRA = common.MODEL
MINOR = {"screen": "gpt-6.1-sol", "prior-queries": "gpt-6.1-sol"}
_ask, _log_call = common.ask, common.log_call


def ask(prompt, out, stage, key, **kw):
    common.MODEL = MINOR.get(stage, ASTRA)
    return _ask(prompt, out, stage, key, **kw)


common.log_call = lambda rec: _log_call({"model": common.MODEL, **rec})

# Point phase A's modules at phase A2.
common.CALLS = A2 / "calls.jsonl"
extract.ask = triage.ask = prior.ask = ask
harvest.ARXIV, harvest.CATS, harvest.FIELD = ARX, CATS, FIELD
extract.ARXIV, extract.OUT, extract.HERE = ARX, A2 / "extract", A2
triage.OUT, triage.HERE = A2 / "triage", A2
prior.OUT, prior.HERE, prior.INCLUDE_PRS = A2 / "prior", A2, True

_prior_ids, _papers = harvest.prior_ids, harvest.papers


def prior_ids():
    return _prior_ids() | {base_id(p["id"]) for p in json.loads((HERE / "arxiv" / "papers.json").read_text())}


def ds_only(p):
    return [c for c in CATS if c in p["listed_in"]] == ["cs.DS"]


def papers():
    """harvest.papers(), less the cs.DS-only papers the screen dropped. Refuses to run before every cs.DS-only paper is screened, so no candidate list or tier-2 pool is ever drawn from unscreened papers."""
    ps = _papers()
    scr = json.loads(SCREEN.read_text()) if SCREEN.exists() else {}
    missing = [p["id"] for p in ps if ds_only(p) and base_id(p["id"]) not in scr]
    if missing:
        raise SystemExit(f"{len(missing)} cs.DS-only papers are not screened yet: run `a2.py screen` first")
    return [p for p in ps if not ds_only(p) or scr[base_id(p["id"])]["keep"]]


harvest.prior_ids, harvest.papers = prior_ids, papers


def screen():
    ds = sorted((p for p in _papers() if ds_only(p)), key=lambda p: base_id(p["id"]))
    out = {}
    batches = [ds[i:i + BATCH] for i in range(0, len(ds), BATCH)]
    for rnd in range(3):  # a paper missing from an answer is asked again in a later batch, never dropped silently
        todo = []

        def one(kb):
            k, b = kb
            name = f"r{rnd}-b{k:03d}"
            txt = "\n\n".join(f"[{base_id(p['id'])}] {p['title']}\n{p['abstract']}" for p in b)
            return name, b, first_json(ask(SCREEN_PROMPT.format(n=len(b), papers=txt), A2 / "screen" / f"{name}.md", "screen", name))
        with cf.ThreadPoolExecutor(6) as pool:
            answers = list(pool.map(one, enumerate(batches)))
        for name, b, ans in answers:
            got = {str(a.get("id")).strip("[] "): a for a in ans if isinstance(a, dict)} if isinstance(ans, list) else {}
            for p in b:
                a = got.get(base_id(p["id"]))
                if a is None or not isinstance(a.get("keep"), bool):
                    todo.append(p)
                else:
                    out[base_id(p["id"])] = {"keep": a["keep"], "topics": a.get("topics") or [], "answer": name, "title": p["title"]}
        print(f"screen round {rnd}: {len(out)} of {len(ds)} answered", flush=True)
        if not todo:
            break
        batches = [todo[i:i + BATCH] for i in range(0, len(todo), BATCH)]
    harvest.write(SCREEN, out)
    print(f"cs.DS-only papers: {len(ds)}; answered {len(out)}; kept {sum(v['keep'] for v in out.values())}")


def main(argv):
    ARX.mkdir(parents=True, exist_ok=True)
    cmd, rest = argv[0], argv[1:]
    if cmd == "screen":
        screen()
    else:
        {"harvest": harvest, "extract": extract, "triage": triage, "prior": prior}[cmd].main(rest)


if __name__ == "__main__":
    main(sys.argv[1:])
