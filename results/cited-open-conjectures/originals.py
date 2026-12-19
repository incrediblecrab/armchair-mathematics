#!/usr/bin/env python3
"""Fifth amendment (README): compare every target's extracted statement with the conjecture as its original authors posed it.

1. locate: GPT-6.2 Astra, given the statement, the citing paper's attribution and DataCite search results for it, names the arXiv paper that first posed the conjecture (or none).
2. compare: Astra, given the extracted statement and that paper's full text, quotes the original statement and its standing hypotheses verbatim, lists every difference, and drafts a corrected statement.
3. A quote check confirms that every quoted passage occurs in the original's text (whitespace-insensitive); unmatched quotes are flagged.
Nothing here changes a run. A person reads each proposed correction against the rendered pages before it becomes targets/<cid>/statement-corrected.md.

  python3 -I originals.py run [PARALLEL]     writes originals/<cid>/ (cached per step)
  python3 -I originals.py report             writes originals.md
"""
import json
import re
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import retrieve  # noqa: E402  (DataCite search, arXiv text fetch, auto.ask with prompt hashes)

auto = retrieve.auto
OUT = HERE / "originals"


def norm(s):
    return re.sub(r"\s+", " ", re.sub(r"[^\w]+", " ", s.lower())).strip()


def known():
    f = HERE / "known-before-run.md"
    return {l.split(":", 1)[0] for l in f.read_text().splitlines() if ":" in l} if f.exists() else set()


def one(cid):
    base, d = HERE / "targets" / cid, OUT / cid
    d.mkdir(parents=True, exist_ok=True)
    spec = json.loads((base / "target.json").read_text())
    statement = (base / "statement.md").read_text()
    fid = HERE / "fidelity" / f"{cid}.md"
    attribution = fid.read_text()[:4000] if fid.exists() else ""
    # 1. locate
    loc = d / "locate.json"
    if not loc.exists():
        qs = auto.first_json(auto.ask("Below is a mathematical conjecture as a recent paper states it, with that paper's attribution of where it was first posed. Write four plain keyword queries (three to eight words, no operators) that would find the ORIGINAL paper that first posed it: use its authors' surnames, its title words and its distinctive terms. Output only a JSON list of strings.\n\n===== STATEMENT =====\n" + statement + "\n\n===== ATTRIBUTION (from the citing paper) =====\n" + attribution + f"\n\nCiting paper: arXiv:{spec['arxiv_id']}, posed by: {spec.get('posed_by', '')}", d / "queries.md", "high"), "[") or []
        cands, seen = [], set()
        for q in qs[:4]:
            res = retrieve.search(q, 25)
            if res is None:
                return cid, "search failed"
            for e in res:
                if e["arxiv"] and e["id"] not in seen and retrieve.strip_version(e["arxiv"]) != retrieve.strip_version(spec["arxiv_id"]):
                    seen.add(e["id"])
                    cands.append(e)
        listing = "\n\n".join(f"[{e['id']}] ({e['published'][:10]}) {e['title']}\n{e['abstract'][:1200]}" for e in cands)
        pick = auto.first_json(auto.ask("Which paper below FIRST POSED the conjecture below (not a later paper that cites, extends or restates it)? Use the attribution. If none of them is the original, say so. Output only JSON: {\"id\": \"id exactly as in square brackets, or empty\", \"confidence\": \"high|medium|low\", \"why\": \"one line\"}\n\n===== STATEMENT =====\n" + statement + "\n\n===== ATTRIBUTION =====\n" + attribution + f"\nposed by: {spec.get('posed_by', '')}\n\n===== PAPERS =====\n" + (listing or "(none)"), d / "pick.md", "xhigh"), "{") or {}
        loc.write_text(json.dumps({"pick": pick, "candidates": len(cands)}, indent=1))
    pick = json.loads(loc.read_text())["pick"]
    if not pick.get("id", "").startswith("arXiv:"):
        return cid, "original not found on arXiv"
    aid = pick["id"].removeprefix("arXiv:")
    txt = d / "original.txt"
    if not txt.exists():
        retrieve.fetch_text(aid, txt)
    original = txt.read_text(errors="replace")
    # 2. compare
    cmp_ = auto.first_json(auto.ask("Below is (A) a conjecture as a recent paper restated it, with the definitions it uses, and (B) the full text of the paper that first posed it. Find the original statement in (B). Quote it verbatim, and quote verbatim every standing hypothesis, convention or definition in (B) that it depends on (number of variables, connectedness, genericity, ranges of parameters, normalizations, the class of objects). Then list every difference between (A) and the original, and say for each whether a counterexample to (A) could fail to refute the original. Output only JSON: {\"found\": true|false, \"label\": \"the original's label\", \"original_statement\": \"verbatim quote\", \"hypotheses\": [\"verbatim quote\", ...], \"differences\": [{\"what\": \"...\", \"matters\": true|false, \"why\": \"...\"}], \"corrected_statement\": \"the conjecture as the original authors meant it, in the restatement's notation, or empty if (A) is faithful\"}\n\n===== (A) RESTATED =====\n" + statement + "\n\n===== (B) ORIGINAL PAPER, arXiv:" + aid + " =====\n" + original[:600000], d / "compare.md", "xhigh"), "{") or {}
    quotes = ([cmp_.get("original_statement", "")] if cmp_.get("original_statement") else []) + list(cmp_.get("hypotheses", []))
    body = norm(original)
    unmatched = [q for q in quotes if q and norm(q)[:120] not in body]
    (d / "result.json").write_text(json.dumps({"arxiv": aid, "pick": pick, "compare": cmp_, "unmatched_quotes": unmatched}, indent=1, ensure_ascii=False))
    n = sum(1 for x in cmp_.get("differences", []) if x.get("matters"))
    return cid, f"original arXiv:{aid}; {n} differences that matter; {len(unmatched)} unmatched quotes"


def main(argv):
    OUT.mkdir(exist_ok=True)
    k = known()
    cids = sorted(p.name for p in (HERE / "targets").iterdir() if re.fullmatch(r"c\d{4}", p.name) and p.name not in k and (p / "statement.md").exists())
    if argv[0] == "run":
        with ThreadPoolExecutor(int(argv[1]) if len(argv) > 1 else 16) as ex:
            for cid, st in ex.map(one, cids):
                print(cid, st, flush=True)
    elif argv[0] == "report":
        rows = []
        for cid in cids:
            f = OUT / cid / "result.json"
            if not f.exists():
                rows.append(f"| {cid} | not compared | | | |")
                continue
            r = json.loads(f.read_text()); c = r["compare"]
            diffs = "; ".join(x["what"] for x in c.get("differences", []) if x.get("matters"))[:300].replace("|", "/")
            rows.append(f"| {cid} | arXiv:{r['arxiv']} | {'yes' if c.get('found') else 'no'} | {len(r['unmatched_quotes'])} | {diffs} |")
        (HERE / "originals.md").write_text("# Extracted statements against their original sources\n\nMade by `originals.py` (fifth amendment). Differences are the model's; a person checks each against the rendered original before any run uses a corrected statement.\n\n| Target | Original | Statement found | Unmatched quotes | Differences that could matter |\n|---|---|---|---:|---|\n" + "\n".join(rows) + "\n")
        print(len(rows), "rows")


if __name__ == "__main__":
    main(sys.argv[1:])
