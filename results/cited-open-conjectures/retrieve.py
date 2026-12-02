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
import auto  # noqa: E402  (its ask(): GPT-6.2 Astra through model-cli, answers cached beside their prompt hashes)

ATOM = "{http://www.w3.org/2005/Atom}"
UA = "conjecture-research/0.1 (one request per 3 s)"
CITING_CAP, SECOND_CAP = 250000, 150000


def strip_version(a):
    return re.sub(r"v\d+$", "", a)


def search(q, n=40):
    """OpenAlex keyword search (the arXiv API answered this machine with HTTP 403 on December 2, 2026). Every work is kept for ranking and the novelty flag; its id is its arXiv id when OpenAlex lists an arXiv copy, else its OpenAlex id."""
    url = "https://api.openalex.org/works?" + urllib.parse.urlencode({"search": q, "per-page": n, "select": "id,doi,title,publication_date,locations,abstract_inverted_index"})
    for attempt in range(5):
        r = subprocess.run(["curl", "-sSfL", "-A", UA, url], capture_output=True)
        time.sleep(1)
        if r.returncode == 0:
            break
        time.sleep(10 * (attempt + 1))
    else:
        return None  # the search itself failed (network or rate limit): not the same as no results
    try:
        works = json.loads(r.stdout)["results"]
    except (json.JSONDecodeError, KeyError):
        return None
    out = []
    for w in works:
        arx = ""
        for loc in w.get("locations") or []:
            m = re.search(r"arxiv\.org/(?:abs|pdf)/([^\s?#]+?)(?:\.pdf)?$", str(loc.get("landing_page_url") or "") + " " + str(loc.get("pdf_url") or ""))
            if m:
                arx = m.group(1)
                break
        m = re.search(r"10\.48550/arxiv\.(.+)$", str(w.get("doi") or ""), re.I)
        if not arx and m:
            arx = m.group(1)
        inv = w.get("abstract_inverted_index") or {}
        words = sorted((i, t) for t, idx in inv.items() for i in idx)
        out.append({"id": ("arXiv:" + arx) if arx else w["id"].rsplit("/", 1)[-1], "arxiv": arx, "doi": w.get("doi") or "", "title": " ".join(str(w.get("title") or "").split()),
                    "published": w.get("publication_date") or "", "abstract": " ".join(t for _, t in words)[:2000]})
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
    add = []
    for r1 in sorted((HERE / "targets").glob("c????-r1")):
        cid = r1.name[:-3]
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
        if f"{cid}-p1" not in listed and make(cid):
            add.append(f"{cid}-p1")
    if add:
        with open(queue, "a") as f:
            f.write("\n".join(add) + "\n")
    print(time.strftime("%H:%M"), "phase2 queued", " ".join(add) or "nothing", flush=True)


if __name__ == "__main__":
    {"make": lambda a: print(make(a[0])), "phase2": lambda a: phase2()}[sys.argv[1]](sys.argv[2:])
