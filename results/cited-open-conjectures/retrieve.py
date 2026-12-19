#!/usr/bin/env python3
"""Phase 2 of the README's amendment of December 2, 2026: a plain replicate (-r2) and a paired replicate (-p1) for every target whose r1 finished without a verifier-confirmed counterexample. The paired replicate's second paper is chosen by the model from arXiv search results, never by a person.

  python3 -I retrieve.py make CID       build targets/CID-p1 (queries, search, ranking, combined paper.txt)
  python3 -I retrieve.py phase2         for every finished r1 without SUCCESS.md: build -r2 and -p1 if missing and append them to queue.txt
"""
import json
import random
import re
import shutil
import subprocess
import sys
import time
import urllib.parse
import xml.etree.ElementTree as ET
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "can-ai-do-it-too" / "harness"))
import auto  # noqa: E402  (its ask(): GPT-6.2 Astra, answers cached beside their prompt hashes)

ATOM = "{http://www.w3.org/2005/Atom}"
UA = "conjecture-research/0.1 (one request per 3 s)"
CITING_CAP, SECOND_CAP = 250000, 150000


def strip_version(a):
    return re.sub(r"v\d+$", "", a)


def _datacite(q, n, client):
    params = {"query": " OR ".join(q.split()), "sort": "relevance", "page[size]": n}
    if client:
        params["client-id"] = client
    url = "https://api.datacite.org/dois?" + urllib.parse.urlencode(params)
    for attempt in range(3):
        r = subprocess.run(["curl", "-sSfL", "-A", UA, url], capture_output=True)
        time.sleep(1)
        if r.returncode == 0:
            try:
                return json.loads(r.stdout)["data"]
            except (json.JSONDecodeError, KeyError):
                return None
        time.sleep(5 * (attempt + 1))
    return None


def search(q, n=40):
    """DataCite search, sorted by relevance (from December 2, 2026, 11:40 AM; OpenAlex, used before, ran out of daily quota and the arXiv API refuses this machine). Up to n arXiv papers (DataCite client arxiv.content) plus up to 10 other records, such as Zenodo deposits, kept for the ranking and the novelty flag. An arXiv paper's id is arXiv:<id>; any other record's id is its DOI."""
    arx, other = _datacite(q, n, "arxiv.content"), _datacite(q, 10, None)
    if arx is None or other is None:
        return None  # the search itself failed: retried on the next pass
    out, seen = [], set()
    for x in arx + other:
        a = x.get("attributes", {})
        doi = (a.get("doi") or "").lower()
        if doi in seen:
            continue
        seen.add(doi)
        m = re.match(r"10\.48550/arxiv\.(.+)$", doi)
        arxid = m.group(1) if m else ""
        desc = " ".join(str(d.get("description", "")) for d in (a.get("descriptions") or []) if d.get("descriptionType") in (None, "Abstract"))
        title = " ".join(str((a.get("titles") or [{}])[0].get("title", "")).split())
        out.append({"id": ("arXiv:" + arxid) if arxid else doi, "arxiv": arxid, "doi": doi, "title": title,
                    "published": str(a.get("published") or a.get("publicationYear") or ""), "abstract": " ".join(desc.split())[:2000]})
    return out


def fetch_text(aid, dest):
    pdf = dest.with_suffix(".pdf")
    for attempt in range(4):
        r = subprocess.run(["curl", "-sSfL", "-A", UA, "-o", str(pdf), f"https://export.arxiv.org/pdf/{aid}"], capture_output=True)
        time.sleep(3)
        if r.returncode == 0:
            break
    subprocess.run(["pdftotext", "-layout", str(pdf), str(dest)], check=True)
    pdf.unlink()
    return dest.read_text(errors="replace")


def first_json(t, opener):
    if not t:
        return None
    i, j = t.find(opener), t.rfind("]" if opener == "[" else "}")
    try:
        return json.loads(t[i:j + 1]) if i >= 0 and j > i else None
    except json.JSONDecodeError:
        return None


def make(cid):
    base, p = HERE / "targets" / cid, HERE / "targets" / f"{cid}-p1"
    if (p / "paper.txt").exists():
        return p
    if (p / "retrieval" / "NO-PAPER.md").exists():
        return None
    rd = p / "retrieval"
    rd.mkdir(parents=True, exist_ok=True)
    spec = json.loads((base / "target.json").read_text())
    statement = (base / ("statement-corrected.md" if (base / "statement-corrected.md").exists() else "statement.md")).read_text()
    qs = first_json(auto.ask("Below is a mathematical statement that a research team will try to refute by finding an explicit counterexample. Write six plain keyword search queries (three to eight words each, no operators or quotes) for a scholarly search engine that would find papers whose constructions, families, computations or techniques could produce a counterexample, or papers that study this statement or close relatives. Output only a JSON list of six query strings.\n\n===== STATEMENT =====\n" + statement, rd / "queries.md", "high"), "[") or []
    seen, corpus = {"arXiv:" + strip_version(spec["arxiv_id"])}, []
    results = [search(q) for q in qs[:6]]
    if not qs or any(r is None for r in results):
        return None  # retried on the next phase-2 pass; nothing is recorded
    for res in results:
        for e in res:
            k = strip_version(e["id"]) if e["arxiv"] else e["id"]
            if k not in seen:
                seen.add(k)
                corpus.append(e)
    random.Random(cid).shuffle(corpus)
    if not corpus:
        (rd / "NO-PAPER.md").write_text("The search returned nothing; the paired replicate is not run.\n")
        return None
    (rd / "corpus.json").write_text(json.dumps(corpus, indent=1, ensure_ascii=False))
    listing = "\n\n".join(f"[{e['id']}] ({e['published']}) {e['title']}\n{e['abstract']}" for e in corpus)
    rank = first_json(auto.ask("Below is a mathematical statement that a research team will try to refute by finding an explicit counterexample, and a list of arXiv papers. Rank the ten papers most useful for finding a counterexample: constructions, extremal families, computations or techniques the team could adapt. Separately, list any paper whose abstract suggests it already proves or refutes this exact statement. Use the ids in square brackets exactly as written. Output only JSON: {\"ranking\": [\"id\", ...], \"why\": {\"id\": \"one line\"}, \"settles\": [\"id\", ...]}\n\n===== STATEMENT =====\n" + statement + "\n\n===== PAPERS =====\n" + listing, rd / "ranking.md", "xhigh"), "{") or {}
    onarxiv = {e["id"] for e in corpus if e["arxiv"]}
    top = next((a for a in rank.get("ranking", []) if a in onarxiv), None)
    if rank.get("settles"):
        (rd / "SETTLES-FLAG.md").write_text("The ranking call listed papers that may already settle the statement; a person checks them for novelty: " + ", ".join(rank["settles"]) + "\n")
    if not top:
        (rd / "NO-PAPER.md").write_text("No ranked paper was in the search results; the paired replicate is not run.\n")
        return None
    second = fetch_text(top.removeprefix("arXiv:"), rd / "second.txt")
    meta = next(e for e in corpus if e["id"] == top)
    shutil.copy(base / "target.json", p / "target.json")
    (p / "statement.md").write_text(statement)
    citing = (base / "paper.txt").read_text(errors="replace")[:CITING_CAP]
    (p / "paper.txt").write_text(citing + f"\n\n===== SECOND PAPER: {top}, \"{meta['title']}\". Retrieved automatically as the paper most useful for finding a counterexample; it is not the source of the statement. =====\n\n" + second[:SECOND_CAP])
    (rd / "second.txt").unlink()
    (rd / "chosen.json").write_text(json.dumps({"arxiv_id": top, "title": meta["title"], "published": meta["published"], "candidates": len(corpus)}, indent=1, ensure_ascii=False))
    return p


def phase2():
    queue = HERE / "queue.txt"
    listed = set(queue.read_text().split())
    add, pending = [], []
    for r1 in sorted((HERE / "targets").glob("c????-r1")):
        cid = r1.name[:-3]
        known = HERE / "known-before-run.md"  # targets found already settled by others get no phase 2
        if known.exists() and any(l.startswith(cid + ":") for l in known.read_text().splitlines()):
            continue
        corrected = HERE / "targets" / cid / "statement-corrected.md"
        # a round-1 counterexample that the hand check showed exploits a hypothesis the extracted statement dropped does not end the target: phase 2 runs on the corrected statement (README, second amendment)
        if not (r1 / "FINAL.md").exists() or ((r1 / "SUCCESS.md").exists() and not corrected.exists()):
            continue
        r2 = HERE / "targets" / f"{cid}-r2"
        if corrected.exists() and not (r2 / "statement.md").exists():
            r2.mkdir(exist_ok=True)
            shutil.copy(corrected, r2 / "statement.md")
        if not (r2 / "target.json").exists() or not (r2 / "paper.txt").exists():
            subprocess.run([sys.executable, "-I", str(HERE / "drive.py"), "reps", cid, "2"], check=True, capture_output=True)
        if f"{cid}-r2" not in listed:
            add.append(f"{cid}-r2")
        pending.append(cid)
    if add:  # plain replicates first, so a slow or failing search never holds them up
        with open(queue, "a") as f:
            f.write("\n".join(add) + "\n")
        listed |= set(add)
    add2 = [f"{cid}-p1" for cid in pending if f"{cid}-p1" not in listed and make(cid)]
    if add2:
        with open(queue, "a") as f:
            f.write("\n".join(add2) + "\n")
    add += add2
    print(time.strftime("%H:%M"), "phase2 queued", " ".join(add) or "nothing", flush=True)


if __name__ == "__main__" and sys.argv[1] in ("make", "phase2"):
    {"make": lambda a: print(make(a[0])), "phase2": lambda a: phase2()}[sys.argv[1]](sys.argv[2:])


def make_rank(cid, k):
    """Sixth amendment: the paired replicate -p<k> uses the k-th ranked arXiv paper of the same p1 retrieval (same queries, candidates and ranking; nothing is re-asked)."""
    base, p1, pk = HERE / "targets" / cid, HERE / "targets" / f"{cid}-p1", HERE / "targets" / f"{cid}-p{k}"
    if (pk / "paper.txt").exists():
        return pk
    rd = p1 / "retrieval"
    if not (rd / "corpus.json").exists() or not (rd / "ranking.md").exists():
        return None
    corpus = json.loads((rd / "corpus.json").read_text())
    rank = first_json((rd / "ranking.md").read_text(), "{") or {}
    onarxiv = {e["id"] for e in corpus if e["arxiv"]}
    ranked = [a for a in rank.get("ranking", []) if a in onarxiv]
    if len(ranked) < k:
        return None
    pick = ranked[k - 1]
    meta = next(e for e in corpus if e["id"] == pick)
    pk.mkdir(parents=True, exist_ok=True)
    second = fetch_text(pick.removeprefix("arXiv:"), pk / "second.txt")
    shutil.copy(base / "target.json", pk / "target.json")
    shutil.copy(p1 / "statement.md", pk / "statement.md")
    citing = (base / "paper.txt").read_text(errors="replace")[:CITING_CAP]
    (pk / "paper.txt").write_text(citing + f"\n\n===== SECOND PAPER: {pick}, \"{meta['title']}\". Retrieved automatically as the paper ranked {k} for finding a counterexample; it is not the source of the statement. =====\n\n" + second[:SECOND_CAP])
    (pk / "second.txt").unlink()
    (pk / "chosen.json").write_text(json.dumps({"arxiv_id": pick, "rank": k, "title": meta["title"], "published": meta["published"]}, indent=1, ensure_ascii=False))
    return pk


if __name__ == "__main__" and len(sys.argv) > 2 and sys.argv[1] == "rank":
    for c in sys.argv[3:]:
        print(c, make_rank(c, int(sys.argv[2])))
