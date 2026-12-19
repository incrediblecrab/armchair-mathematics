#!/usr/bin/env python3
"""Phase A3: extraction and triage, rolling as texts arrive.

  python3 -I pipeline.py [--parallel N] [--reverse]

Takes papers in the order of arxiv/fetch-queue.json (screen.py): the seeded sample of screen-dropped tier-1 papers, then tier-1 papers the screen kept, by score and field, with the tier-2 pool interleaved. A tier-2 pool paper is extracted only if its body text before the references matches harvest.CUE_BODY, as in phase A. For each paper whose text is on disk: one GPT-6.2 Astra extraction call with extract.EXTRACT, header and cut unchanged (extract/<id>.md), then, if it listed any statement, one GPT-6.2 Astra triage call with triage.PROMPT (triage/<id>.md), both cached and logged by common.ask. `extract.py report` and `triage.py report` then build statements.json and triage.json exactly as in phase A.

Touch .state/stop-pipeline to stop submitting new papers; calls in flight finish.
"""
import concurrent.futures as cf
import json
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import extract  # noqa: E402
import triage  # noqa: E402
from common import ARXIV, HERE, ask, base_id, first_json, text_path  # noqa: E402
from harvest import CUE_BODY, body_before_refs  # noqa: E402

STOP = HERE / ".state" / "stop-pipeline"


def work(p):
    t = text_path(p["id"])
    body = t.read_text(errors="replace")[:600000]
    ans = ask(f"{extract.EXTRACT}\n\n===== PAPER arXiv:{p['id']}: {p['title']} =====\n{body}", extract.out_path(p), "extract", p["id"], effort="xhigh")
    items = first_json(ans) if ans else None
    if not isinstance(items, list):
        return "extract failed or unparsed"
    ss = [{"sid": f"{base_id(p['id'])}#{k}", **it, "paper": p["id"], "title": p["title"]} for k, it in enumerate(items) if isinstance(it, dict) and it.get("statement")]
    if not ss:
        return "no statements"
    return "triaged" if triage.triage_paper(base_id(p["id"]), ss) else "triage failed"


def main(argv):
    par = int(argv[argv.index("--parallel") + 1]) if "--parallel" in argv else 12
    papers = {base_id(p["id"]): p for p in json.loads((ARXIV / "papers.json").read_text())}
    pool2 = set(json.loads((ARXIV / "tier2-pool.json").read_text())["ids"])
    done, inflight, stats = set(), {}, {}
    with cf.ThreadPoolExecutor(par) as ex:
        while True:
            for fut in [f for f in inflight if f.done()]:
                k = inflight.pop(fut)
                try:
                    r = fut.result()
                except Exception as exc:
                    r = f"error {exc}"
                stats[r] = stats.get(r, 0) + 1
                done.add(k)
            queue = json.loads((ARXIV / "fetch-queue.json").read_text())
            if "--reverse" in argv:  # a second instance works from the end of the queue; the two meet once, where a few papers may be asked twice
                queue = queue[::-1]
            waiting = 0
            for k in queue:
                if STOP.exists() or len(inflight) >= par:
                    break
                if k in done or k in inflight.values():
                    continue
                t = text_path(k)
                if t.with_suffix(".missing").exists():
                    done.add(k)
                    stats["text missing"] = stats.get("text missing", 0) + 1
                    continue
                if not (t.exists() and t.stat().st_size > 1000):
                    waiting += 1
                    continue
                if k in pool2 and not papers[k]["cue_abstract"] and not CUE_BODY.search(body_before_refs(t.read_text(errors="replace"))):
                    done.add(k)
                    stats["tier-2 pool, no body cue"] = stats.get("tier-2 pool, no body cue", 0) + 1
                    continue
                inflight[ex.submit(work, papers[k])] = k
            print(time.strftime("%H:%M:%S"), "done", len(done), "in flight", len(inflight), "of", len(queue), stats, flush=True)
            if not inflight and (STOP.exists() or len(done) >= len(set(queue))):
                break
            time.sleep(60)


if __name__ == "__main__":
    main(sys.argv[1:])
