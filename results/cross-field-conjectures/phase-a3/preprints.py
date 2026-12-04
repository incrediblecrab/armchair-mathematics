#!/usr/bin/env python3
"""Phase A3 beyond arXiv: bioRxiv, medRxiv and chemRxiv, title and abstract only.

  python3 -I preprints.py list      listings, October 1 to November 30, 2026 (preprints/listing-<server>.json, cached per page)
  python3 -I preprints.py cands     the tier-1 cue of harvest.py on title and abstract (preprints/candidates.json)
  python3 -I preprints.py screen    phase A3's first-pass screen (screen.py's prompt, GPT-6.1 Sol), on the candidates (preprints/screen-sol.json)
  python3 -I preprints.py probe     whether each server serves full texts to a script: one request per server, recorded in preprints/fulltext-probe.json

Sources: bioRxiv and medRxiv through api.biorxiv.org (`details`, 30 records a page, one request every 1.5 s). chemRxiv's own API (chemrxiv.org/engage/.../public-api) answered with a Cloudflare challenge on December 4, 2026, so chemRxiv is listed through Crossref, where its DOIs (prefix 10.26434) are registered with titles and, for most, abstracts (cursor paging, 500 a page, one request a second). A paper counts once, if its first version was posted in the window; the latest version's title and abstract in the window are used. SSRN has no public API and is not covered.
"""
import html
import json
import re
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import HERE  # noqa: E402
from harvest import CUE_QUESTION, CUE_SWEEP, write  # noqa: E402

OUT = HERE / "preprints"
UA = {"User-Agent": "conjecture-research/0.1 (one request per 1.5 s)"}
FROM, TO = "2026-10-01", "2026-11-30"


def get(url):
    for attempt in range(6):
        try:
            with urllib.request.urlopen(urllib.request.Request(url, headers=UA), timeout=120) as r:
                return r.read()
        except urllib.error.HTTPError as exc:
            print("  retry", attempt, exc, flush=True)
            time.sleep(30 * (attempt + 1) if exc.code in (429, 503) else 5 * (attempt + 1))
        except Exception as exc:
            print("  retry", attempt, exc, flush=True)
            time.sleep(5 * (attempt + 1))
    raise RuntimeError(f"failed: {url}")


def strip(s):
    return " ".join(html.unescape(re.sub(r"<[^>]+>", " ", s or "")).split())


def list_rxiv(server):
    d = OUT / server
    d.mkdir(parents=True, exist_ok=True)
    cursor, total, recs = 0, None, []
    while total is None or cursor < total:
        pf = d / f"p{cursor:06d}.json"
        if pf.exists():
            page = json.loads(pf.read_text())
        else:
            page = json.loads(get(f"https://api.biorxiv.org/details/{server}/{FROM}/{TO}/{cursor}"))
            pf.write_text(json.dumps(page, ensure_ascii=False))
            time.sleep(1.5)
        msg = page["messages"][0]
        total = int(msg["total"])
        coll = page.get("collection") or []
        if not coll:
            break
        recs += coll
        cursor += len(coll)
    by = {}
    for r in recs:
        by.setdefault(r["doi"], []).append(r)
    out = []
    for doi, rs in by.items():
        if not any(str(r.get("version")) == "1" for r in rs):
            continue  # a revision of a paper first posted before the window
        r = max(rs, key=lambda r: int(r.get("version") or 0))
        out.append({"id": doi, "server": server, "title": strip(r["title"]), "abstract": strip(r["abstract"]), "category": r.get("category"), "date": r.get("date"),
                    "version": r.get("version"), "field": f"{server}: {r.get('category')}"})
    return {"server": server, "records": len(recs), "total_reported": total, "papers": out}


def list_chemrxiv():
    d = OUT / "chemrxiv"
    d.mkdir(parents=True, exist_ok=True)
    cursor, recs, k = "*", [], 0
    while True:
        pf = d / f"p{k:04d}.json"
        if pf.exists():
            page = json.loads(pf.read_text())
        else:
            url = "https://api.crossref.org/works?" + urllib.parse.urlencode({"filter": f"prefix:10.26434,from-posted-date:{FROM},until-posted-date:{TO}", "rows": 500, "cursor": cursor,
                                                                              "select": "DOI,title,abstract,posted,group-title,link,URL,relation"})
            page = json.loads(get(url))["message"]
            pf.write_text(json.dumps(page, ensure_ascii=False))
            time.sleep(1)
        items = page.get("items") or []
        recs += items
        k += 1
        if not items or len(recs) >= page["total-results"]:
            break
        cursor = page["next-cursor"]
    by = {}
    for r in recs:
        m = re.match(r"(.*?)/v(\d+)$", r["DOI"])
        base, v = (m.group(1), int(m.group(2))) if m else (r["DOI"], 1)
        by.setdefault(base, []).append((v, r))
    out = []
    for base, rs in by.items():
        if not any(v == 1 for v, _ in rs):
            continue
        v, r = max(rs, key=lambda x: x[0])
        out.append({"id": base, "server": "chemrxiv", "title": strip((r.get("title") or [""])[0]), "abstract": strip(r.get("abstract")), "category": r.get("group-title"),
                    "date": "-".join(map(str, ((r.get("posted") or {}).get("date-parts") or [[]])[0])), "version": v, "field": "chemrxiv",
                    "links": [l.get("URL") for l in r.get("link") or []]})
    return {"server": "chemrxiv", "records": len(recs), "total_reported": len(recs), "papers": out}


def main(argv):
    OUT.mkdir(exist_ok=True)
    if "list" in argv:
        for server in ("biorxiv", "medrxiv"):
            f = OUT / f"listing-{server}.json"
            if not f.exists():
                write(f, list_rxiv(server))
            print(server, len(json.loads(f.read_text())["papers"]), "new papers", flush=True)
        f = OUT / "listing-chemrxiv.json"
        if not f.exists():
            write(f, list_chemrxiv())
        print("chemrxiv", len(json.loads(f.read_text())["papers"]), "new papers", flush=True)
    if "cands" in argv:
        cands = []
        for server in ("biorxiv", "medrxiv", "chemrxiv"):
            for p in json.loads((OUT / f"listing-{server}.json").read_text())["papers"]:
                ta = p["title"] + " " + p["abstract"]
                cue = sorted({m.group(0).lower() for m in CUE_SWEEP.finditer(ta)} | ({"question"} if CUE_QUESTION.search(ta) else set()))
                if cue:
                    cands.append({**p, "cue_abstract": cue, "tier": 1})
        write(OUT / "candidates.json", cands)
        print(len(cands), "candidates;", {s: sum(c["server"] == s for c in cands) for s in ("biorxiv", "medrxiv", "chemrxiv")})
    if "screen" in argv:
        import screen
        cands = json.loads((OUT / "candidates.json").read_text())
        res = screen.run(screen.SOL, cands, "pre-sol", "high", 8)
        write(OUT / "screen-sol.json", res)
        print("kept", sum(v["keep"] for v in res.values()), "of", len(res))
    if "probe" in argv:
        import subprocess
        cands = json.loads((OUT / "candidates.json").read_text())
        res = {}
        for server in ("biorxiv", "medrxiv", "chemrxiv"):
            c = next((c for c in cands if c["server"] == server), None)
            if not c:
                continue
            url = (f"https://www.{server}.org/content/{c['id']}v{c['version']}.full.pdf" if server != "chemrxiv" else (c.get("links") or [f"https://doi.org/{c['id']}"])[0])
            r = subprocess.run(["curl", "-sS", "-m", "60", "-o", "/dev/null", "-A", UA["User-Agent"], "-w", "%{http_code} %{content_type}", "-L", url], capture_output=True, text=True)
            res[server] = {"url": url, "result": r.stdout.strip() or r.stderr.strip()}
            time.sleep(3)
        write(OUT / "fulltext-probe.json", res)
        print(res)


if __name__ == "__main__":
    main(sys.argv[1:])
