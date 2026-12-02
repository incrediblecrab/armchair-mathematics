#!/usr/bin/env python3
"""Stage 3: turn the triage shortlist into pipeline targets.

  python3 -I targets.py resolve [--top N]   origin.json: for the top N kept candidates, find the paper that first posed each on arXiv
  python3 -I targets.py make SLUG CID ARXIV_ID LABEL   create targets/SLUG/target.json by hand after reading origin.json

`resolve` asks the arXiv API (one request every 3 s), by the origin title the triage gave from memory, and keeps a match only when the titles agree word for word after normalising case and punctuation; otherwise the target stays the citing paper, whose label for the cited statement the reader then finds. Duplicates (the same origin cited by several papers) are grouped. A person reads origin.json and each target's statement.md before any run.
"""
import json
import re
import sys
import time
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from pathlib import Path

HERE = Path(__file__).resolve().parent
NS = {"a": "http://www.w3.org/2005/Atom"}
UA = {"User-Agent": "conjecture-research/0.1 (one request per 3 s)"}


def norm(s):
    return " ".join(re.sub(r"[^a-z0-9 ]", " ", (s or "").lower()).split())


def search_title(title):
    q = "ti:" + " AND ti:".join(w for w in norm(title).split() if len(w) > 3)[:300]
    url = "http://export.arxiv.org/api/query?" + urllib.parse.urlencode({"search_query": q, "max_results": 10})
    for attempt in range(3):
        try:
            with urllib.request.urlopen(urllib.request.Request(url, headers=UA), timeout=60) as r:
                root = ET.fromstring(r.read())
            break
        except Exception:
            time.sleep(10 * (attempt + 1))
    else:
        return None
    time.sleep(3)
    for e in root.findall("a:entry", NS):
        t = " ".join(e.find("a:title", NS).text.split())
        if norm(t) == norm(title):
            return {"id": e.find("a:id", NS).text.rsplit("/abs/", 1)[-1], "title": t, "published": e.find("a:published", NS).text[:10]}
    return None


def kept():
    rows = json.loads((HERE / "triage.json").read_text())
    def ok(r):
        t = r["triage"]
        return t.get("status") in ("open", "unknown") and t.get("one_object") is True and (t.get("famous") or 0) <= 2
    return sorted((r for r in rows if ok(r)), key=lambda r: (-(r["triage"].get("promise") or 0), -(r["triage"].get("decidable_check") or 0)))


def main(argv):
    if argv[0] == "resolve":
        top = int(argv[argv.index("--top") + 1]) if "--top" in argv else 80
        out, seen = [], {}
        cache = HERE / "origin.json"
        prev = {r["cid"]: r for r in json.loads(cache.read_text())} if cache.exists() else {}
        for r in kept()[:top]:
            o = r["triage"].get("origin") if isinstance(r["triage"].get("origin"), dict) else {}
            key = (norm(o.get("title"))[:80] or norm(r["posed_by"])[:80], norm(o.get("label") or r["label"]))
            if key in seen:
                seen[key]["also_cited_by"].append({"cid": r["cid"], "paper": r["paper"], "label": r["label"]})
                continue
            if r["cid"] in prev and "arxiv_match" in prev[r["cid"]]:
                match = prev[r["cid"]]["arxiv_match"]
            else:
                match = search_title(o.get("title")) if o.get("title") else None
            rec = {"cid": r["cid"], "promise": r["triage"].get("promise"), "famous": r["triage"].get("famous"), "origin": o, "arxiv_match": match,
                   "citing_paper": r["paper"], "citing_label": r["label"], "posed_by": r["posed_by"], "statement": r["statement"],
                   "near_misses": r["triage"].get("near_misses"), "where_to_look": r["triage"].get("where_to_look"), "sweep_verdict": r.get("sweep_verdict"), "also_cited_by": []}
            seen[key] = rec
            out.append(rec)
            cache.write_text(json.dumps(out, indent=1, ensure_ascii=False) + "\n")
        print(len(out), "distinct;", sum(1 for x in out if x["arxiv_match"]), "origins matched on arXiv")
    elif argv[0] == "make":
        slug, cid, aid, label = argv[1], int(argv[2]), argv[3], argv[4]
        d = HERE / "targets" / slug
        d.mkdir(parents=True, exist_ok=True)
        (d / "target.json").write_text(json.dumps({"arxiv_id": aid, "label": label, "cid": cid}, indent=1) + "\n")
        print(d)


if __name__ == "__main__":
    main(sys.argv[1:])
