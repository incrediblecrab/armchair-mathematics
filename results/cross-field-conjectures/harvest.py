#!/usr/bin/env python3
"""Stage 1: listings, candidates and texts for the cross-field harvest. Adapted from ../arxiv-sweeps/harvest.py.

  python3 -I harvest.py list      one arXiv API listing per category, October 1 to November 30, 2026 (arxiv/listing-<cat>.json, cached)
  python3 -I harvest.py fetch     fetch paper texts to papers/ (git-ignored): title/abstract candidates first, then whole fields, smallest first
  python3 -I harvest.py cands     write arxiv/papers.json (every paper once, with its field) and arxiv/candidates.json

Changes from the first sweep's harvester: HTTPS; each listing's length is checked against the API's totalResults and short pages are retried; each paper keeps its primary category and is counted once, under the field of its primary category; papers already in ../arxiv-sweeps/arxiv/listing-*.json or ../cited-open-conjectures/candidates.json are excluded (by arXiv id without version). Fetch order: tier-1 candidates, then a seeded sample of 100 other papers per field (the tier-2 pool), then the rest. Candidates come in two tiers, each paper recording which cue matched: tier 1 is the first sweep's title-and-abstract cue, widened to the word "question"; tier 2 is a stricter cue in the body text before the reference list, used for papers that tier 1 missed. Polite: one request every 3 seconds and a resumable cache.
"""
import json
import random
import re
import subprocess
import sys
import time
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import ARXIV, HERE, PAPERS, base_id, text_path  # noqa: E402

CATS = ["quant-ph", "cond-mat.stat-mech", "cond-mat.str-el", "physics.chem-ph", "econ.TH", "cs.GT", "q-bio.PE", "q-bio.MN"]
FIELD = {"quant-ph": "Physics", "cond-mat.stat-mech": "Physics", "cond-mat.str-el": "Physics", "physics.chem-ph": "Chemistry",
         "econ.TH": "Economics and game theory", "cs.GT": "Economics and game theory", "q-bio.PE": "Biology", "q-bio.MN": "Biology"}
FROM, TO = "20261001", "20261130"
SAMPLE_N, SAMPLE_SEED = 100, 20261204  # tier-2 pool: a seeded random sample of non-tier-1 papers per field, fetched first
NS = {"a": "http://www.w3.org/2005/Atom", "x": "http://arxiv.org/schemas/atom", "o": "http://a9.com/-/spec/opensearch/1.1/"}
UA = {"User-Agent": "conjecture-harvest-pilot/0.1 (research; one request per 3 s)"}
# Tier 1: the first sweep's cue (../arxiv-sweeps/harvest.py), plus the phrases this experiment names ("we conjecture", "it remains open", "question").
CUE_SWEEP = re.compile(r"conjectur|open (question|problem)|we ask whether|remains open", re.I)
CUE_QUESTION = re.compile(r"\bquestions?\b", re.I)
# Tier 2, body text before the references: no bare "question".
CUE_BODY = re.compile(r"conjectur|open (question|problem)s?|remains? (an )?open|we ask whether|it is an open", re.I)
REFS = re.compile(r"^\s*(\d+\.?\s*|[IVX]+\.?\s*)?(references|bibliography|literature cited)\s*$", re.I | re.M)


def is_math(cat):
    return cat.startswith("math.") or cat in ("math-ph", "cs.DM")


def get(url):
    for attempt in range(5):
        try:
            with urllib.request.urlopen(urllib.request.Request(url, headers=UA), timeout=120) as r:
                return r.read()
        except Exception as exc:
            print("  retry", attempt, exc, flush=True)
            time.sleep(10 * (attempt + 1))
    raise RuntimeError(f"failed: {url}")


def listing(cat):
    out, start, total = {}, 0, None
    while total is None or start < total:
        q = f"cat:{cat} AND submittedDate:[{FROM}0000 TO {TO}2359]"
        url = "https://export.arxiv.org/api/query?" + urllib.parse.urlencode({"search_query": q, "start": start, "max_results": 500, "sortBy": "submittedDate", "sortOrder": "ascending"})
        for attempt in range(6):
            root = ET.fromstring(get(url))
            time.sleep(3)
            total = int(root.find("o:totalResults", NS).text)
            entries = root.findall("a:entry", NS)
            if len(entries) == min(500, total - start):
                break
            print(f"  short page at {start}: {len(entries)} of {min(500, total - start)}, retrying", flush=True)
        for e in entries:
            pc = e.find("x:primary_category", NS)
            aid = e.find("a:id", NS).text.rsplit("/abs/", 1)[-1]
            out[base_id(aid)] = {"id": aid, "title": " ".join(e.find("a:title", NS).text.split()),
                                 "abstract": " ".join(e.find("a:summary", NS).text.split()),
                                 "published": e.find("a:published", NS).text,
                                 "primary": pc.get("term") if pc is not None else None,
                                 "categories": [c.get("term") for c in e.findall("a:category", NS)]}
        start += 500
        print(f"  {cat}: {len(out)} of {total}", flush=True)
    if len(out) != total:
        print(f"  WARNING {cat}: {len(out)} distinct ids, totalResults {total}", flush=True)
    return {"category": cat, "total_results": total, "papers": list(out.values())}


def prior_ids():
    seen = set()
    for f in (HERE.parent / "arxiv-sweeps" / "arxiv").glob("listing-*.json"):
        seen |= {base_id(p["id"]) for p in json.loads(f.read_text())}
    for c in json.loads((HERE.parent / "cited-open-conjectures" / "candidates.json").read_text()):
        if c.get("paper"):
            seen.add(base_id(c["paper"]))
    return seen


def body_before_refs(t):
    ms = list(REFS.finditer(t))
    return t[:ms[-1].start()] if ms and ms[-1].start() > len(t) * 0.4 else t


def papers():
    """Every listed paper once, with its field: the field of its primary category if that is one of ours, 'Mathematics (cross-listed)' if its primary is mathematical, else the field of the first of our categories it is listed in."""
    union = {}
    for cat in CATS:
        f = ARXIV / f"listing-{cat.lower().replace('.', '-')}.json"
        for p in json.loads(f.read_text())["papers"]:
            q = union.setdefault(base_id(p["id"]), {**p, "listed_in": []})
            q["listed_in"].append(cat)
    prior = prior_ids()
    out = []
    for k, p in union.items():
        prim = p.get("primary") or ""
        p["field"] = FIELD[prim] if prim in FIELD else "Mathematics (cross-listed)" if is_math(prim) else FIELD[p["listed_in"][0]]
        p["prior_sweep"] = k in prior
        out.append(p)
    return out


def sample_pool(fresh):
    """The tier-2 pool: SAMPLE_N papers per field drawn with SAMPLE_SEED from the new papers whose title and abstract match no cue (all of them if fewer). Fetching every text takes about 20 hours at arXiv's polite rate, so tier 2 is measured on this pool first; arxiv/tier2-pool.json records it."""
    f = ARXIV / "tier2-pool.json"
    if f.exists():
        return set(json.loads(f.read_text())["ids"])
    rng, ids = random.Random(SAMPLE_SEED), []
    for fld in sorted({p["field"] for p in fresh}):
        pool = sorted(base_id(p["id"]) for p in fresh if p["field"] == fld and not p["cue_abstract"])
        ids += rng.sample(pool, min(SAMPLE_N, len(pool)))
    f.write_text(json.dumps({"n_per_field": SAMPLE_N, "seed": SAMPLE_SEED, "ids": ids}, indent=1))
    return set(ids)


def write(path, obj):
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(obj, indent=1, ensure_ascii=False))
    tmp.replace(path)  # atomic, so a stage reading it concurrently never sees half a file


def main(argv):
    ARXIV.mkdir(exist_ok=True)
    if "list" in argv:
        for cat in CATS:
            f = ARXIV / f"listing-{cat.lower().replace('.', '-')}.json"
            if not f.exists():
                f.write_text(json.dumps(listing(cat), indent=1, ensure_ascii=False))
    ps = papers()
    for p in ps:
        ta = p["title"] + " " + p["abstract"]
        p["cue_abstract"] = sorted({m.group(0).lower() for m in CUE_SWEEP.finditer(ta)} | ({"question"} if CUE_QUESTION.search(ta) else set()))
        t = text_path(p["id"])
        p["have_text"] = t.exists() and t.stat().st_size > 1000
        if p["have_text"]:
            p["cue_body"] = sorted({m.group(0).lower() for m in CUE_BODY.finditer(body_before_refs(t.read_text(errors="replace")))})
    write(ARXIV / "papers.json", ps)
    fresh = [p for p in ps if not p["prior_sweep"]]
    pool = sample_pool(fresh)
    if "fetch" in argv:
        size = {}
        for p in fresh:
            size[p["field"]] = size.get(p["field"], 0) + 1
        order = sorted(fresh, key=lambda p: (0 if p["cue_abstract"] else 1 if base_id(p["id"]) in pool else 2, size[p["field"]], p["id"]))
        PAPERS.mkdir(exist_ok=True)
        for i, p in enumerate(order):
            t = text_path(p["id"])
            if (t.exists() and t.stat().st_size > 1000) or t.with_suffix(".missing").exists():
                continue
            pdf = t.with_suffix(".pdf")
            try:
                try:
                    pdf.write_bytes(get(f"https://export.arxiv.org/pdf/{p['id']}"))
                except RuntimeError:  # export.arxiv.org answered some PDFs with HTTP 406 for minutes on end (December 4, 2026); the main site served all but one
                    pdf.write_bytes(get(f"https://arxiv.org/pdf/{p['id']}"))
                subprocess.run(["pdftotext", "-layout", str(pdf), str(t)], check=True, capture_output=True, timeout=300)
            except Exception as exc:
                print("  skip", p["id"], exc, flush=True)
                t.with_suffix(".missing").write_text(str(exc)[:500])
            pdf.unlink(missing_ok=True)
            if i % 50 == 0:
                print(f"  fetched {i + 1}/{len(order)}", flush=True)
            time.sleep(3)
    if "cands" in argv:
        cands = []
        for p in fresh:
            if p["cue_abstract"]:
                cands.append({**p, "tier": 1})
            elif p.get("cue_body"):
                cands.append({**p, "tier": 2, "in_pool": base_id(p["id"]) in pool})
        write(ARXIV / "candidates.json", cands)
        by = {}
        for p in ps:
            r = by.setdefault(p["field"], [0, 0, 0, 0, 0, 0, 0])
            r[0] += 1
            if not p["prior_sweep"]:
                r[1] += 1
                r[2] += bool(p["cue_abstract"])
                r[3] += p["have_text"]
                r[4] += bool(not p["cue_abstract"] and p.get("cue_body"))
                inpool = base_id(p["id"]) in pool
                r[5] += bool(inpool and p["have_text"])
                r[6] += bool(inpool and p["have_text"] and p.get("cue_body"))
        print("field | listed | new | tier1 | texts | tier2 (all texts) | pool texts | pool tier2")
        for k, r in sorted(by.items()):
            print(k, "|", " | ".join(map(str, r)))


if __name__ == "__main__":
    main(sys.argv[1:])
