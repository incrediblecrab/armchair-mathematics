#!/usr/bin/env python3
"""Phase A3, added tier: a cheap first-pass screen on title and abstract, between the tier-1 cue and GPT-6.2 Astra's extraction.

  python3 -I screen.py sol        GPT-6.1 Sol (effort high) screens every tier-1 candidate, 40 per call (screen/sol-*.md, arxiv/screen-sol.json)
  python3 -I screen.py astra      GPT-6.2 Astra (effort xhigh) screens a seeded sample with the same prompt and batches (screen/astra-*.md, arxiv/screen-astra.json)
  python3 -I screen.py recall     agreement of the two on the sample, per field (arxiv/screen-recall.json)
  python3 -I screen.py queue      arxiv/extract-queue.json and arxiv/fetch-queue.json: what is extracted, in what order

Why: phase A3's tier-1 cue (unchanged from phase A, including the bare word "question") matches thousands of papers in computer science alone, most of them about question answering or research questions. Extracting every one with GPT-6.2 Astra at xhigh would take days. The screen drops only papers whose cue word is clearly used in another sense or whose open question is clearly empirical, and keeps a paper when unsure. It is reported as its own column, and its recall is measured twice: against GPT-6.2 Astra running the same screen on a seeded sample of 40 tier-1 candidates per field (screen-level recall), and by extracting and triaging a seeded sample of the papers it dropped (funnel-level loss; see `queue`).

Order of extraction: the screen also scores each paper 0-3 for how likely it states a precise, universally quantified mathematical conjecture. Papers kept by the screen are extracted by that score, highest first, and within a score by the field's expected yield (FIELD_PRIOR, estimated from phase A's rates before any phase A3 extraction). If the run is stopped before the end, the funnel reports how many kept papers of each field and score were extracted, rather than truncating silently.
"""
import concurrent.futures as cf
import json
import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import ARXIV, HERE, ask, base_id, first_json  # noqa: E402
from harvest import FIELDS, write  # noqa: E402

BATCH, SEED, SAMPLE_PER_FIELD, DROPPED_SAMPLE_PER_FIELD = 40, 20261204, 40, 6
SOL, ASTRA = "gpt-6.1-sol", "gpt-6.2-astra"
# Expected share of tier-1 candidates reaching the Lean-feasible column, guessed from phase A's rates (physics 32/484, economics 15/114, mathematics 4/36, chemistry 0/20, biology 0/16) and the kind of papers each archive holds. Only the order of extraction depends on it; it is fixed here before any phase A3 extraction.
FIELD_PRIOR = {"Computer science (theory)": 0.10, "Mathematics (cross-listed)": 0.10, "Mathematical physics": 0.08, "Nonlinear sciences": 0.04,
               "High-energy physics": 0.03, "Condensed matter (other)": 0.03, "General relativity and quantum cosmology": 0.03, "Statistics": 0.03,
               "Computer science (other)": 0.02, "Quantitative finance": 0.02, "Economics (econometrics)": 0.02, "Electrical engineering (other)": 0.02,
               "Computer science (AI and learning)": 0.01, "Physics (other)": 0.01, "Quantitative biology (other)": 0.005, "Nuclear physics": 0.005,
               "Astrophysics": 0.003}

PROMPT = """Below are the titles and abstracts of {n} arXiv papers. Each matched a word search for "conjecture", "open question", "open problem", "we ask whether", "remains open" or "question". We are looking for papers that state or cite a conjecture, open question or open problem that is a precise mathematical claim, one that could be settled by proof or exact computation: for example a claim about graphs, matrices, polynomials, lattices, codes, games, automata, quantum states or operators, algorithms' worst-case behaviour, or combinatorial structures. A later step reads the full paper, so err on the side of keeping.

For each paper decide from its title and abstract alone:
- "keep": false only if the matched word is clearly used in another sense (question answering, research questions, survey or interview questions, questions as items in a dataset or benchmark) or the open question is clearly empirical, experimental, observational or about engineering performance, and nothing in the abstract suggests a mathematical conjecture or open problem. Otherwise true. When unsure, true. A paper that proves, refutes or makes progress on a conjecture is kept: it may state or cite others.
- "score": 0 to 3, how likely the paper states or cites a precise mathematical conjecture or open problem of the form "for every object of some class, property P holds", which one explicit finite object could refute (3 = very likely; 0 = no sign of one).

Output only JSON: a list with one object per paper, in the order given: {{"id": "<the id as given>", "keep": true or false, "score": 0-3, "why": "<at most 12 words>"}}.

===== {n} PAPERS =====
{papers}"""


def cands():
    return [c for c in json.loads((ARXIV / "candidates.json").read_text()) if c["tier"] == 1]


def run(model, papers, tag, effort, par):
    """Screen `papers` in batches of BATCH; a paper missing from an answer is asked again in a later round, never dropped silently."""
    papers = sorted(papers, key=lambda p: base_id(p["id"]))
    out, batches = {}, [papers[i:i + BATCH] for i in range(0, len(papers), BATCH)]
    for rnd in range(3):
        def one(kb):
            k, b = kb
            name = f"{tag}-r{rnd}-b{k:04d}"
            txt = "\n\n".join(f"[{base_id(p['id'])}] {p['title']}\n{p['abstract']}" for p in b)
            return b, name, first_json(ask(PROMPT.format(n=len(b), papers=txt), HERE / "screen" / f"{name}.md", f"screen-{tag}", name, effort=effort, model=model))
        todo = []
        with cf.ThreadPoolExecutor(par) as pool:
            for b, name, ans in pool.map(one, enumerate(batches)):
                got = {str(a.get("id")).strip("[] "): a for a in ans if isinstance(a, dict)} if isinstance(ans, list) else {}
                for p in b:
                    a = got.get(base_id(p["id"]))
                    if a is None or not isinstance(a.get("keep"), bool):
                        todo.append(p)
                    else:
                        out[base_id(p["id"])] = {"keep": a["keep"], "score": a.get("score"), "why": a.get("why"), "answer": name, "field": p["field"]}
        print(f"{tag} round {rnd}: {len(out)} of {len(papers)} answered", flush=True)
        if not todo:
            break
        batches = [todo[i:i + BATCH] for i in range(0, len(todo), BATCH)]
    return out


def sample():
    rng, ids = random.Random(SEED), []
    cs = cands()
    for f in FIELDS + sorted({c["field"] for c in cs} - set(FIELDS)):
        pool = sorted(base_id(c["id"]) for c in cs if c["field"] == f)
        ids += rng.sample(pool, min(SAMPLE_PER_FIELD, len(pool)))
    return set(ids)


def main(argv):
    if "sol" in argv:
        res = run(SOL, cands(), "sol", "high", 8)
        write(ARXIV / "screen-sol.json", res)
        print("sol: kept", sum(v["keep"] for v in res.values()), "of", len(res))
    if "astra" in argv:
        s = sample()
        res = run(ASTRA, [c for c in cands() if base_id(c["id"]) in s], "astra", "xhigh", 8)
        write(ARXIV / "screen-astra.json", res)
        print("astra: kept", sum(v["keep"] for v in res.values()), "of", len(res))
    if "recall" in argv:
        sol, ast = json.loads((ARXIV / "screen-sol.json").read_text()), json.loads((ARXIV / "screen-astra.json").read_text())
        by = {}
        for k, a in ast.items():
            if k not in sol:
                continue
            r = by.setdefault(a["field"], {"sample": 0, "astra_keep": 0, "sol_keep": 0, "both_keep": 0, "astra_keep_sol_drop": []})
            r["sample"] += 1
            r["astra_keep"] += a["keep"]
            r["sol_keep"] += sol[k]["keep"]
            r["both_keep"] += a["keep"] and sol[k]["keep"]
            if a["keep"] and not sol[k]["keep"]:
                r["astra_keep_sol_drop"].append(k)
        write(ARXIV / "screen-recall.json", by)
        for f, r in by.items():
            print(f, r["sample"], r["astra_keep"], r["sol_keep"], r["both_keep"], f"recall {r['both_keep'] / max(1, r['astra_keep']):.2f}")
    if "queue" in argv:
        sol = json.loads((ARXIV / "screen-sol.json").read_text())
        cs = {base_id(c["id"]): c for c in cands()}
        kept = [k for k in cs if sol.get(k, {}).get("keep") is not False]  # unanswered papers count as kept
        kept.sort(key=lambda k: (-(sol.get(k, {}).get("score") or 0), -FIELD_PRIOR.get(cs[k]["field"], 0), k))
        rng = random.Random(SEED)
        dropped_sample = []
        for f in FIELDS:
            pool = sorted(k for k in cs if cs[k]["field"] == f and sol.get(k, {}).get("keep") is False)
            dropped_sample += rng.sample(pool, min(DROPPED_SAMPLE_PER_FIELD, len(pool)))
        pool2 = json.loads((ARXIV / "tier2-pool.json").read_text())["ids"]
        # The papers GPT-6.2 Astra kept and GPT-6.1 Sol dropped in the recall sample are extracted too, and reported apart from the seeded sample.
        rec = json.loads((ARXIV / "screen-recall.json").read_text()) if (ARXIV / "screen-recall.json").exists() else {}
        disagree = sorted({k for r in rec.values() for k in r["astra_keep_sol_drop"]} - set(dropped_sample))
        write(ARXIV / "disagreement-sample.json", disagree)
        dropped_sample = dropped_sample + disagree
        write(ARXIV / "dropped-sample.json", dropped_sample)
        # Fetch: the dropped sample first (small, and needed for the screen's loss), then kept tier-1 papers in extraction order, with the tier-2 pool interleaved.
        mixed, k2 = [], list(pool2)
        for i, k in enumerate(kept):  # two kept tier-1 papers, then one tier-2 pool paper, so neither waits for the other
            mixed.append(k)
            if i % 2 == 1 and k2:
                mixed.append(k2.pop(0))
        write(ARXIV / "fetch-queue.json", dropped_sample + mixed + k2)
        write(ARXIV / "extract-queue.json", {"tier1_kept": kept, "dropped_sample": dropped_sample, "tier2_pool": pool2})
        print("kept", len(kept), "dropped sample", len(dropped_sample), "tier-2 pool", len(pool2))


if __name__ == "__main__":
    main(sys.argv[1:])
