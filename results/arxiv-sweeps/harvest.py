#!/usr/bin/env python3
"""discovery/harvest.py, stage 1: list math.CO papers submitted in a date window through the official arXiv API, keep those whose title or abstract mentions a conjecture or open question, and download their PDF text.

  python3 -I pipeline/harvest.py [--from YYYYMMDD] [--to YYYYMMDD] [--cat math.CO]

Writes discovery/arxiv/listing-<cat>.json (every paper in the window, arXiv metadata) and discovery/arxiv/candidates.json, and fetches each candidate's text to local/discovery/papers/<id>.txt (private: the papers are their authors' copyright and are never committed). Candidates are fetched in priority order: papers that pose a conjecture or leave a question open, then papers that disprove something (their constructions may break a neighbouring conjecture), then the rest. Polite: one API or PDF request every 3 seconds, as arXiv asks of automated clients, and a resumable cache.
"""
import json
import re
import subprocess
import sys
import time
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ARXIV = ROOT / "arxiv"
PAPERS = ROOT / "papers"  # third-party paper texts, git-ignored
POSED = re.compile(r"\bwe conjecture|(pose|propose|state|formulate)[sd]? (a |the |several |two |three )?(new )?conjectur|open (problem|question)s? (remain|are|is)|we (ask|leave)", re.I)
DISPROVE = re.compile(r"disprov|counterexample|refut", re.I)
NS = {"a": "http://www.w3.org/2005/Atom"}
UA = {"User-Agent": "conjecture-harvest-pilot/0.1 (research; one request per 3 s)"}
CUE = re.compile(r"conjectur|open (question|problem)|we ask whether|remains open", re.I)


def get(url):
    for attempt in range(4):
        try:
            with urllib.request.urlopen(urllib.request.Request(url, headers=UA), timeout=120) as r:
                return r.read()
        except Exception as exc:
            print("  retry", attempt, exc, flush=True)
            time.sleep(10 * (attempt + 1))
    raise RuntimeError(f"failed: {url}")


def listing(cat, start_date, end_date):
    out, start = [], 0
    while True:
        q = f"cat:{cat} AND submittedDate:[{start_date}0000 TO {end_date}2359]"
        url = "http://export.arxiv.org/api/query?" + urllib.parse.urlencode({"search_query": q, "start": start, "max_results": 500, "sortBy": "submittedDate", "sortOrder": "descending"})
        root = ET.fromstring(get(url))
        entries = root.findall("a:entry", NS)
        for e in entries:
            out.append({
                "id": e.find("a:id", NS).text.rsplit("/abs/", 1)[-1],
                "title": " ".join(e.find("a:title", NS).text.split()),
                "abstract": " ".join(e.find("a:summary", NS).text.split()),
                "published": e.find("a:published", NS).text,
                "categories": [c.get("term") for c in e.findall("a:category", NS)],
            })
        print(f"  listed {len(out)}", flush=True)
        time.sleep(3)
        if len(entries) < 500:
            return out
        start += 500


def main(argv):
    args = dict(zip(argv[::2], argv[1::2]))
    cat, frm, to = args.get("--cat", "math.CO"), args.get("--from", "20261001"), args.get("--to", "20261130")
    # One listing per category (listing-<cat>.json, cached); candidates.json is the union over every listing, so harvesting a new category never drops an old one.
    lst_path = ARXIV / f"listing-{cat.lower().replace('.', '-')}.json"
    papers = json.loads(lst_path.read_text()) if lst_path.exists() else listing(cat, frm, to)
    lst_path.write_text(json.dumps(papers, indent=1))
    union = {}
    for f in sorted(ARXIV.glob("listing-*.json")):
        for p in json.loads(f.read_text()):
            union.setdefault(p["id"], p)
    papers = list(union.values())
    cands = [p for p in papers if CUE.search(p["title"] + " " + p["abstract"])]
    tier = lambda p: 0 if POSED.search(p["title"] + " " + p["abstract"]) else 1 if DISPROVE.search(p["title"] + " " + p["abstract"]) else 2
    cands.sort(key=tier)
    for p in cands:
        p["tier"] = ["posed", "disproof", "other"][tier(p)]
    PAPERS.mkdir(parents=True, exist_ok=True)
    print(f"{len(papers)} papers in {cat} {frm}-{to}; {len(cands)} mention a conjecture or open question", flush=True)
    (ARXIV / "candidates.json").write_text(json.dumps(cands, indent=1))
    for i, p in enumerate(cands):
        vid = p["id"]
        txt = PAPERS / (vid.replace("/", "_") + ".txt")
        if txt.exists() and txt.stat().st_size > 1000:
            continue
        pdf = txt.with_suffix(".pdf")
        try:
            pdf.write_bytes(get(f"https://export.arxiv.org/pdf/{vid}"))
            subprocess.run(["pdftotext", "-layout", str(pdf), str(txt)], check=True, capture_output=True)
            pdf.unlink()
        except Exception as exc:
            print("  skip", vid, exc, flush=True)
        if i % 20 == 0:
            print(f"  fetched {i + 1}/{len(cands)}", flush=True)
        time.sleep(3)
    have = sum(1 for p in cands if (PAPERS / (p["id"].replace("/", "_") + ".txt")).exists())
    print(f"done: {have} of {len(cands)} candidate texts on disk")


if __name__ == "__main__":
    main(sys.argv[1:])
