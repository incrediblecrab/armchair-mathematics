#!/usr/bin/env python3
"""Phase A3 copy of ../extract.py (sha256 in source-sha256.txt); the prompt, header, cut and effort are unchanged. Changes: `run` is done by pipeline.py (extraction then triage per paper, rolling as texts arrive), and `report` also records, for each tier-1 paper, the first-pass screen's verdict (screen_keep) and whether it was extracted only as part of the seeded sample of screen-dropped papers.

Stage 2: one GPT-6.2 Astra call per candidate paper, with the first sweep's extraction prompt unchanged.

  python3 -I extract.py [--parallel N] [--tier 1|2] [--pool] run report

run     extract/<id>.md, one answer per candidate text on disk (cached)
report  statements.json: every extracted statement with its paper, field and a statement id

The prompt, the paper header line and the 600,000-character cut are byte-identical to ../arxiv-sweeps/run.py, so the answers are comparable with the 5,821 statements extracted there. That prompt calls the input "one mathematics paper"; it is kept as it is for comparability, though it may lead the model to skip empirical claims in papers from other fields. One difference: run.py used the default effort `high`; this harvest uses `xhigh`.

--pool restricts tier 2 to the papers in harvest.py's seeded tier-2 pool (arxiv/tier2-pool.json), so tier 2 is reported as a sampled rate per field.
"""
import concurrent.futures as cf
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import ARXIV, HERE, ask, base_id, first_json, text_path  # noqa: E402

# Verbatim from ../arxiv-sweeps/run.py.
EXTRACT = """You read one mathematics paper and list every conjecture, open question or open problem it states, whether the authors pose it or cite it. Skip statements the paper itself proves or refutes. For each, give:
- "statement": the exact mathematical statement, self-contained (define every object and parameter it uses, so a reader without the paper can test it),
- "label": the paper's label (e.g. "Conjecture 5.2") and "posed_by" ("this paper" or the cited source),
- "universal": true if it is a "for all ... holds" claim that one explicit object would refute,
- "small_cases": 0-3, how feasible an exact computer check of small cases is (3 = objects are finite and small instances are cheap to enumerate exactly),
- "counterexample_odds": 0-3, your honest estimate that it is false and a counterexample is findable by search (3 = the paper reports only limited evidence, or a neighbouring statement failed),
- "evidence": what checking the paper says has already been done (ranges, sizes), quoted briefly,
- "kill_test": one paragraph: exactly what to enumerate or compute, over which parameter range, and what output would refute it.
Output only JSON: a list of objects with those keys (an empty list if there are none)."""

OUT = HERE / "extract"


def out_path(p):
    return OUT / f"{base_id(p['id']).replace('/', '_')}.md"


def selected(argv):
    cands = json.loads((ARXIV / "candidates.json").read_text())
    tier = int(argv[argv.index("--tier") + 1]) if "--tier" in argv else None
    if tier:
        cands = [c for c in cands if c["tier"] == tier]
    if "--pool" in argv:
        cands = [c for c in cands if c["tier"] == 1 or c.get("in_pool")]
    return cands


def main(argv):
    par = int(argv[argv.index("--parallel") + 1]) if "--parallel" in argv else 12
    if "run" in argv:
        cands = selected(argv)

        def ex(p):
            t = text_path(p["id"])
            if not t.exists():
                return None
            body = t.read_text(errors="replace")[:600000]
            return ask(f"{EXTRACT}\n\n===== PAPER arXiv:{p['id']}: {p['title']} =====\n{body}", out_path(p), "extract", p["id"], effort="xhigh")
        with cf.ThreadPoolExecutor(par) as pool:
            fs = [pool.submit(ex, p) for p in cands]
            done = 0
            for f in cf.as_completed(fs):
                done += bool(f.result())
                if done % 25 == 0:
                    print("extracted", done, "of", len(fs), flush=True)
        print("extract", done, "of", len(fs), flush=True)
    if "report" in argv:
        cands = json.loads((ARXIV / "candidates.json").read_text())
        rows, parsed = [], 0
        scr = json.loads((ARXIV / "screen-sol.json").read_text()) if (ARXIV / "screen-sol.json").exists() else {}
        for p in cands:
            f = out_path(p)
            if not f.exists():
                continue
            items = first_json(f.read_text())
            if not isinstance(items, list):
                continue
            parsed += 1
            for k, it in enumerate(items):
                if isinstance(it, dict) and it.get("statement"):
                    rows.append({"sid": f"{base_id(p['id'])}#{k}", **it, "paper": p["id"], "title": p["title"], "field": p["field"], "primary": p.get("primary"), "tier": p["tier"],
                                 "screen_keep": scr.get(base_id(p["id"]), {}).get("keep") if p["tier"] == 1 else None, "in_pool": p.get("in_pool")})
        (HERE / "statements.json").write_text(json.dumps(rows, indent=1, ensure_ascii=False) + "\n")
        print(parsed, "papers parsed;", len(rows), "statements")


if __name__ == "__main__":
    main(sys.argv[1:])
