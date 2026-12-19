#!/usr/bin/env python3
"""Phase A3, stage 1: listings, candidates and texts for every arXiv archive and category not covered before. Adapted from ../harvest.py (sha256 in source-sha256.txt); the cues, the cut before the reference list, the text extraction and the polite rate are unchanged.

  python3 -I harvest.py list      the whole arXiv listing, October 1 to November 30, 2026, one submittedDate day at a time (arxiv/days/, cached per page)
  python3 -I harvest.py cands     arxiv/papers.json (every in-scope paper once, with its field and cues), arxiv/tier2-pool.json and arxiv/candidates.json
  python3 -I harvest.py fetch     paper texts into papers/ (git-ignored), in the order of arxiv/fetch-queue.json (written by screen.py)

What differs from phase A's harvester, and why:
- Listing: phase A asked the API for one category at a time. Phase A3 covers about a hundred categories, and cs.LG alone has over 12,000 papers in the window, past what deep API offsets return reliably. So it lists every paper submitted on each day (no category filter), checks each day against the API's totalResults, caches every page, and assigns fields locally from each paper's categories. On HTTP 429 it waits a minute or more before retrying, since other jobs on this machine also call arXiv.
- Scope and dedupe, by rule and by id. A paper is excluded if it is listed in any category already covered: phase A's eight (quant-ph, cond-mat.stat-mech, cond-mat.str-el, physics.chem-ph, econ.TH, cs.GT, q-bio.PE, q-bio.MN), phase A2's four (math.OC, cs.DS, econ.GN, eess.SY, with their aliases cs.SY and q-fin.EC), or the earlier sweeps' six (math.CO, math.NT, math.AC, math.GR, math.MG, cs.DM); or if its id is in ../arxiv/papers.json, ../a2/arxiv/listing-*.json, ../../arxiv-sweeps/arxiv/listing-*.json or ../../cited-open-conjectures/candidates.json. It is in scope if it is listed in at least one remaining category outside math.*, counting math-ph and the aliases below.
- Aliases: arXiv lists some categories under two names. math.IT is cs.IT, math.MP is math-ph and stat.TH is math.ST, so a paper whose primary is math.IT or math.ST counts under computer science (theory) or statistics, not mathematics. cs.NA is math.NA and counts as mathematics.
- Fields are arXiv archives (computer science split three ways, by subject). A paper counts under the field of its primary category; if that is mathematical (math.* other than math.ST and math.IT), in its own row, as in phase A.
- Tier-2 pool: 50 papers per field, not 100 per category (seed 20261204).
"""
import datetime
import json
import random
import re
import subprocess
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import ARXIV, HERE, PAPERS, base_id, text_path  # noqa: E402

PARENT = HERE.parent  # ../ : phase A
RESULTS = PARENT.parent
FROM, TO = datetime.date(2026, 10, 1), datetime.date(2026, 11, 30)
SAMPLE_N, SAMPLE_SEED = 50, 20261204
NS = {"a": "http://www.w3.org/2005/Atom", "x": "http://arxiv.org/schemas/atom", "o": "http://a9.com/-/spec/opensearch/1.1/"}
UA = {"User-Agent": "conjecture-harvest-pilot/0.1 (research; one request per 3 s)"}
# Unchanged from ../harvest.py.
CUE_SWEEP = re.compile(r"conjectur|open (question|problem)|we ask whether|remains open", re.I)
CUE_QUESTION = re.compile(r"\bquestions?\b", re.I)
CUE_BODY = re.compile(r"conjectur|open (question|problem)s?|remains? (an )?open|we ask whether|it is an open", re.I)
REFS = re.compile(r"^\s*(\d+\.?\s*|[IVX]+\.?\s*)?(references|bibliography|literature cited)\s*$", re.I | re.M)

ALIAS = {"math.IT": "cs.IT", "math.MP": "math-ph", "stat.TH": "math.ST", "cs.NA": "math.NA", "cs.SY": "eess.SY", "q-fin.EC": "econ.GN"}
COVERED = {"quant-ph", "cond-mat.stat-mech", "cond-mat.str-el", "physics.chem-ph", "econ.TH", "cs.GT", "q-bio.PE", "q-bio.MN",  # phase A
           "math.OC", "cs.DS", "econ.GN", "eess.SY",  # phase A2
           "math.CO", "math.NT", "math.AC", "math.GR", "math.MG", "cs.DM"}  # earlier sweeps
CS_THEORY = {"cs.CC", "cs.CG", "cs.FL", "cs.LO", "cs.IT", "cs.SC"}
CS_AI = {"cs.AI", "cs.LG", "cs.CL", "cs.CV", "cs.NE", "cs.IR", "cs.MA", "cs.RO", "cs.HC", "cs.MM", "cs.SD"}
FIELDS = ["Astrophysics", "Condensed matter (other)", "General relativity and quantum cosmology", "High-energy physics", "Nuclear physics",
          "Nonlinear sciences", "Mathematical physics", "Physics (other)", "Quantitative biology (other)", "Quantitative finance", "Statistics",
          "Economics (econometrics)", "Electrical engineering (other)", "Computer science (theory)", "Computer science (AI and learning)",
          "Computer science (other)", "Mathematics (cross-listed)"]


def canon(c):
    return ALIAS.get(c, c)


def is_math(c):
    c = canon(c)
    return c.startswith("math.") and c != "math.ST"


def in_scope_cat(c):
    c = canon(c)
    return c not in COVERED and not is_math(c)


def field_of(c):
    c = canon(c)
    if is_math(c):
        return "Mathematics (cross-listed)"
    arch = c.split(".")[0]
    if arch == "cs":
        return "Computer science (theory)" if c in CS_THEORY else "Computer science (AI and learning)" if c in CS_AI else "Computer science (other)"
    if arch == "stat" or c == "math.ST":
        return "Statistics"
    return {"astro-ph": "Astrophysics", "cond-mat": "Condensed matter (other)", "gr-qc": "General relativity and quantum cosmology",
            "hep-ex": "High-energy physics", "hep-lat": "High-energy physics", "hep-ph": "High-energy physics", "hep-th": "High-energy physics",
            "nucl-ex": "Nuclear physics", "nucl-th": "Nuclear physics", "nlin": "Nonlinear sciences", "math-ph": "Mathematical physics",
            "physics": "Physics (other)", "q-bio": "Quantitative biology (other)", "q-fin": "Quantitative finance", "econ": "Economics (econometrics)",
            "eess": "Electrical engineering (other)"}.get(arch, "Other: " + arch)


def get(url):
    for attempt in range(8):
        try:
            with urllib.request.urlopen(urllib.request.Request(url, headers=UA), timeout=180) as r:
                return r.read()
        except urllib.error.HTTPError as exc:
            wait = 60 * (attempt + 1) if exc.code in (429, 503) else 10 * (attempt + 1)
            print("  retry", attempt, exc, "waiting", wait, "s", flush=True)
            time.sleep(wait)
        except Exception as exc:
            print("  retry", attempt, exc, flush=True)
            time.sleep(10 * (attempt + 1))
    raise RuntimeError(f"failed: {url}")


def parse(e):
    pc = e.find("x:primary_category", NS)
    aid = e.find("a:id", NS).text.rsplit("/abs/", 1)[-1]
    return {"id": aid, "title": " ".join(e.find("a:title", NS).text.split()), "abstract": " ".join(e.find("a:summary", NS).text.split()),
            "published": e.find("a:published", NS).text, "primary": pc.get("term") if pc is not None else None,
            "categories": [c.get("term") for c in e.findall("a:category", NS)]}


def list_day(day):
    d = ARXIV / "days"
    d.mkdir(parents=True, exist_ok=True)
    f = d / f"{day:%Y%m%d}.json"
    if f.exists():
        return json.loads(f.read_text())
    q = f"submittedDate:[{day:%Y%m%d}0000 TO {day:%Y%m%d}2359]"
    out, start, total = {}, 0, None
    while total is None or start < total:
        pf = d / f"{day:%Y%m%d}-p{start:05d}.json"
        if pf.exists():
            page = json.loads(pf.read_text())
        else:
            url = "https://export.arxiv.org/api/query?" + urllib.parse.urlencode({"search_query": q, "start": start, "max_results": 500, "sortBy": "submittedDate", "sortOrder": "ascending"})
            for attempt in range(6):
                root = ET.fromstring(get(url))
                time.sleep(3)
                tot = int(root.find("o:totalResults", NS).text)
                entries = root.findall("a:entry", NS)
                if len(entries) == min(500, tot - start):
                    break
                print(f"  short page {day} at {start}: {len(entries)} of {min(500, tot - start)}, retrying", flush=True)
                time.sleep(10)
            else:
                raise RuntimeError(f"short pages for {day} at {start}")
            page = {"total": tot, "papers": [parse(e) for e in entries]}
            pf.write_text(json.dumps(page, ensure_ascii=False))
        total = page["total"]
        for p in page["papers"]:
            out[base_id(p["id"])] = p
        start += 500
    res = {"day": f"{day:%Y-%m-%d}", "total_results": total, "papers": list(out.values())}
    if len(out) != total:
        print(f"  WARNING {day}: {len(out)} distinct ids, totalResults {total}", flush=True)
        res["mismatch"] = True
    f.write_text(json.dumps(res, ensure_ascii=False))
    for pf in d.glob(f"{day:%Y%m%d}-p*.json"):
        pf.unlink()
    print(f"  {day}: {len(out)} of {total}", flush=True)
    return res


def days():
    d, out = FROM, []
    while d <= TO:
        out.append(d)
        d += datetime.timedelta(days=1)
    return out


def prior_ids():
    seen = set()
    for f in (RESULTS / "arxiv-sweeps" / "arxiv").glob("listing-*.json"):
        seen |= {base_id(p["id"]) for p in json.loads(f.read_text())}
    for c in json.loads((RESULTS / "cited-open-conjectures" / "candidates.json").read_text()):
        if c.get("paper"):
            seen.add(base_id(c["paper"]))
    seen |= {base_id(p["id"]) for p in json.loads((PARENT / "arxiv" / "papers.json").read_text())}
    for f in (PARENT / "a2" / "arxiv").glob("listing-*.json"):
        seen |= {base_id(p["id"]) for p in json.loads(f.read_text())["papers"]}
    return seen


def body_before_refs(t):
    ms = list(REFS.finditer(t))
    return t[:ms[-1].start()] if ms and ms[-1].start() > len(t) * 0.4 else t


def write(path, obj):
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(obj, indent=1, ensure_ascii=False))
    tmp.replace(path)


def papers():
    """Every listed paper of the window once, with scope, exclusion reason and field."""
    allp = {}
    for day in days():
        f = ARXIV / "days" / f"{day:%Y%m%d}.json"
        if not f.exists():
            raise SystemExit(f"listing missing for {day}: run `harvest.py list`")
        for p in json.loads(f.read_text())["papers"]:
            allp.setdefault(base_id(p["id"]), p)
    prior = prior_ids()
    out = []
    for k, p in allp.items():
        cats = [canon(c) for c in p["categories"]]
        prim = canon(p.get("primary") or cats[0])
        ours = [c for c in cats if in_scope_cat(c)]
        if not ours:
            p["scope"] = "out: only covered or mathematics categories"
        elif any(c in COVERED for c in cats):
            p["scope"] = "excluded: also listed in a covered category"
        elif k in prior:
            p["scope"] = "excluded: harvested before"
        else:
            p["scope"] = "in"
        p["field"] = field_of(prim) if in_scope_cat(prim) or is_math(prim) else field_of(ours[0]) if ours else None
        p["listed_in"] = ours
        out.append(p)
    return out


def sample_pool(fresh):
    f = ARXIV / "tier2-pool.json"
    if f.exists():
        return set(json.loads(f.read_text())["ids"])
    rng, ids = random.Random(SAMPLE_SEED), []
    for fld in FIELDS:
        pool = sorted(base_id(p["id"]) for p in fresh if p["field"] == fld and not p["cue_abstract"])
        ids += rng.sample(pool, min(SAMPLE_N, len(pool)))
    write(f, {"n_per_field": SAMPLE_N, "seed": SAMPLE_SEED, "ids": ids})
    return set(ids)


def fetch_one(aid):
    t = text_path(aid)
    if (t.exists() and t.stat().st_size > 1000) or t.with_suffix(".missing").exists():
        return False
    pdf = t.with_suffix(".pdf")
    try:
        try:
            pdf.write_bytes(get(f"https://export.arxiv.org/pdf/{aid}"))
        except RuntimeError:  # as in phase A: export.arxiv.org answered some PDFs with HTTP 406; the main site served them
            pdf.write_bytes(get(f"https://arxiv.org/pdf/{aid}"))
        subprocess.run(["pdftotext", "-layout", str(pdf), str(t)], check=True, capture_output=True, timeout=300)
    except Exception as exc:
        print("  skip", aid, exc, flush=True)
        t.with_suffix(".missing").write_text(str(exc)[:500])
    pdf.unlink(missing_ok=True)
    return True


def pause():
    """3 s between requests, as arXiv asks; 6 s while another job on this machine is fetching from arXiv (phase A2's `harvest fetch`, December 4, 2026), so the two together stay near one request every 2 s rather than one a second and a half."""
    r = subprocess.run(["pgrep", "-f", "harvest fetch"], capture_output=True, text=True)
    return 6 if r.stdout.strip() else 3


def main(argv):
    ARXIV.mkdir(exist_ok=True)
    if "list" in argv:
        for day in days():
            list_day(day)
    if "cands" in argv:
        ps = papers()
        for p in ps:
            if p["scope"] != "in":
                continue
            ta = p["title"] + " " + p["abstract"]
            p["cue_abstract"] = sorted({m.group(0).lower() for m in CUE_SWEEP.finditer(ta)} | ({"question"} if CUE_QUESTION.search(ta) else set()))
            t = text_path(p["id"])
            p["have_text"] = t.exists() and t.stat().st_size > 1000
            if p["have_text"]:
                p["cue_body"] = sorted({m.group(0).lower() for m in CUE_BODY.finditer(body_before_refs(t.read_text(errors="replace")))})
        fresh = [p for p in ps if p["scope"] == "in"]
        pool = sample_pool(fresh)
        cands = []
        for p in fresh:
            p["prior_sweep"] = False
            if p["cue_abstract"]:
                cands.append({**p, "tier": 1})
            elif p.get("cue_body"):
                cands.append({**p, "tier": 2, "in_pool": base_id(p["id"]) in pool})
        write(ARXIV / "papers.json", fresh)
        write(ARXIV / "candidates.json", cands)
        sc = {}
        for p in ps:
            sc[p["scope"]] = sc.get(p["scope"], 0) + 1
        write(ARXIV / "scope-counts.json", sc)
        print("scope:", sc)
        print("field | new in scope | tier1 | texts | pool texts | pool tier2")
        for f in FIELDS + sorted({p["field"] for p in fresh} - set(FIELDS)):
            ff = [p for p in fresh if p["field"] == f]
            print(f, "|", len(ff), "|", sum(bool(p["cue_abstract"]) for p in ff), "|", sum(p["have_text"] for p in ff), "|",
                  sum(base_id(p["id"]) in pool and p["have_text"] for p in ff), "|", sum(base_id(p["id"]) in pool and bool(p.get("cue_body")) for p in ff))
    if "fetch" in argv:
        PAPERS.mkdir(exist_ok=True)
        qf = ARXIV / "fetch-queue.json"
        done = set()
        while True:  # the queue file may grow while this runs (screen.py appends); re-read it after each pass
            queue = [a for a in json.loads(qf.read_text()) if a not in done]
            if not queue:
                break
            for i, aid in enumerate(queue):
                done.add(aid)
                if fetch_one(aid):
                    time.sleep(pause())
                if i % 50 == 0:
                    print(f"  fetched {i + 1}/{len(queue)} of this pass", flush=True)
                if (HERE / ".state" / "stop-fetch").exists():
                    return


if __name__ == "__main__":
    main(sys.argv[1:])
