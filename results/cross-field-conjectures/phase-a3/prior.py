#!/usr/bin/env python3
"""Phase A3 copy of ../prior.py (sha256 in source-sha256.txt); prompts and searches unchanged, except that GitHub issue searches include pull requests (INCLUDE_PRS), as phase A2's do, because lefttosolve2/open-math-agents files each problem as a pull request, and that the Semantic Scholar citer search is tried twice, not four times (a failure is still recorded as failed).

Stage 4: prior work for the statements that survive triage, before any compute.

  python3 -I prior.py [--stage K | --sids FILE] [--redo-datacite] queries search judge report

queries  GPT-6.2 Astra, given the verbatim statement and its definitions, names the object and writes search phrases for the object and the claim, not only the paper (prior/<sid>/queries.md)
search   runs them (prior/<sid>/hits.json): GitHub code and issue/pull-request search in the AI-result repositories (and the paper's arXiv id there); DataCite, every client (Zenodo included); OpenAlex and Semantic Scholar citers of the paper; arXiv, through DataCite's arXiv client. A search that fails is recorded as failed, never as zero hits.
judge    GPT-6.2 Astra, given the statement and every hit's title and abstract or snippet, flags hits that appear to settle it or to contain it (prior/<sid>/judge.md). Flags go to a person; a flag is not a verdict.
report   prior.json

--stage K takes statements at triage stage K or later (default 4, the Lean-feasible survivors). --sids FILE takes the statement ids listed in FILE instead (used for location-gate.txt: statements dropped only because a quote could not be located in the text extraction).
"""
import json
import re
import subprocess
import sys
import time
import urllib.parse
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import HERE, ask, base_id, first_json  # noqa: E402

OUT = HERE / "prior"
UA = "conjecture-research/0.1 (one request per 3 s)"
REPOS = ["Javiops/conjeturas-resultados", "mxym/math", "1337isnot1337/solved-conjectures", "the-omega-institute/trureturing",
         "lefttosolve2/open-math-agents", "kolinhuang0427/open-math-results"]

QUERIES = """Below is an open statement (a conjecture or open question) quoted from a recent paper, with its definitions. We will search the literature, preprint servers, data repositories and code repositories to find out whether anyone has already proved, refuted or studied it. Searching only for the paper's title misses work that never cites it, so search for the mathematical OBJECT and the CLAIM.

Output only JSON: {{"object": "<the class of objects in a few words>", "names": ["<names this object or invariant goes by in any field>", ...], "queries": ["<six keyword queries, three to eight words each, from specific to general, that would find a paper or note settling this statement>"], "code_terms": ["<three short distinctive terms (identifiers, names of invariants) that would appear in a file or issue about it>"]}}

Statement ({label}, arXiv:{paper}): {statement}

Definitions quoted from the paper:
{definitions}"""

JUDGE = """Below is an open statement quoted from a recent paper, and the results of searches for prior work on it: preprints, data-repository records, papers citing the source, and files or issues in public repositories where AI groups post solved conjectures. For each hit that is relevant, say whether it appears to (a) settle the statement (prove or refute it, in full or in the stated generality), (b) contain the same statement or a special case, or (c) be related only. Judge only from what is written here; do not guess at content you cannot see.

Output only JSON: {{"verdict": "no hit settles it" | "possibly settled" | "settled", "flags": [{{"id": "<hit id>", "kind": "settles" | "same or special case" | "related", "why": "<one sentence>"}}], "note": "<one sentence>"}}

Statement ({label}, arXiv:{paper}): {statement}

===== {n} HITS =====
{hits}"""


def curl(url, accept_fail=False, tries=4):
    for attempt in range(tries):
        r = subprocess.run(["curl", "-sSL", "-A", UA, "-w", "\n%{http_code}", url], capture_output=True, text=True)
        body, _, code = r.stdout.rpartition("\n")
        if code == "200":
            return body
        if attempt < tries - 1:
            time.sleep(5 * (attempt + 1) if code != "429" else 20 * (attempt + 1))
    return None


def plain(q):
    """Issue search and DataCite read parentheses, carets and similar as query syntax; a search for an object name keeps its words."""
    return " ".join(re.sub(r"[^\w\s.\-]", " ", q).split())


INCLUDE_PRS = True  # phase A3 copy: on, as in phase A2. Was: False  # phase A ran with this off: `gh search issues` then returns issues only, never pull requests. Phase A2 (a2.py) turns it on, since lefttosolve2/open-math-agents files each problem as a pull request titled by arXiv id (checked December 4, 2026: "2611.19371" finds three such PRs only with --include-prs).


def gh_search(kind, q):
    if kind != "code":
        q = plain(q)
    args = ["gh", "search", kind, q, "--limit", "20", "--json", "repository,path,url" if kind == "code" else "repository,title,url,number,body"]
    if kind == "issues" and INCLUDE_PRS:
        args.append("--include-prs")
    for r_ in REPOS:
        args += ["--repo", r_]
    for attempt in range(3):
        r = subprocess.run(args, capture_output=True, text=True)
        time.sleep(7 if kind == "code" else 3)
        if r.returncode == 0:
            try:
                return json.loads(r.stdout)
            except ValueError:
                return None
        if "rate limit" in r.stderr.lower():
            time.sleep(60)
    return None


def any_word(q):
    """DataCite requires every word by default, which returned nothing for most five-to-eight-word queries (December 4, 2026); like ../cited-open-conjectures/retrieve.py, ask for any word and rely on the relevance sort."""
    return " OR ".join(plain(q).split())


def datacite(q):
    t = curl("https://api.datacite.org/dois?" + urllib.parse.urlencode({"query": any_word(q), "sort": "relevance", "page[size]": 20}))
    time.sleep(1)
    if t is None:
        return None
    out = []
    for x in json.loads(t).get("data", []):
        a = x.get("attributes", {})
        desc = " ".join(str(d.get("description", "")) for d in (a.get("descriptions") or []))
        out.append({"id": a.get("doi"), "title": " ".join(str((a.get("titles") or [{}])[0].get("title", "")).split()),
                    "published": str(a.get("published") or a.get("publicationYear") or ""), "publisher": a.get("publisher"), "abstract": " ".join(desc.split())[:1200]})
    return out


def openalex_citers(aid):
    t = curl(f"https://api.openalex.org/works/doi:10.48550/arXiv.{base_id(aid)}")
    if t is None:
        return None
    wid = json.loads(t)["id"].rsplit("/", 1)[-1]
    t = curl(f"https://api.openalex.org/works?filter=cites:{wid}&per-page=50")
    if t is None:
        return None
    return [{"id": w.get("doi") or w.get("id"), "title": w.get("title"), "published": w.get("publication_date"), "abstract": ""} for w in json.loads(t).get("results", [])]


def s2_citers(aid):
    t = curl(f"https://api.semanticscholar.org/graph/v1/paper/arXiv:{base_id(aid)}/citations?fields=title,externalIds,abstract,publicationDate&limit=100", tries=2)  # phase A3: two tries, not four; Semantic Scholar answered most requests with HTTP 429, and four tries cost over three minutes per statement
    time.sleep(3)
    if t is None:
        return None
    return [{"id": (c["citingPaper"].get("externalIds") or {}).get("ArXiv") or c["citingPaper"].get("paperId"), "title": c["citingPaper"].get("title"),
             "published": c["citingPaper"].get("publicationDate"), "abstract": (c["citingPaper"].get("abstract") or "")[:1200]} for c in json.loads(t).get("data", [])]


def arxiv_search(q):
    """arXiv papers by relevance through DataCite's arXiv client (arxiv.content), as ../cited-open-conjectures/retrieve.py does, so these searches never add to the requests the text fetch is sending to arXiv."""
    t = curl("https://api.datacite.org/dois?" + urllib.parse.urlencode({"query": any_word(q), "sort": "relevance", "page[size]": 25, "client-id": "arxiv.content"}))
    time.sleep(1)
    if t is None:
        return None
    out = []
    for x in json.loads(t).get("data", []):
        a = x.get("attributes", {})
        doi = (a.get("doi") or "").lower()
        desc = " ".join(str(d.get("description", "")) for d in (a.get("descriptions") or []))
        out.append({"id": "arXiv:" + doi.split("arxiv.", 1)[-1] if "arxiv." in doi else doi, "title": " ".join(str((a.get("titles") or [{}])[0].get("title", "")).split()),
                    "published": str(a.get("published") or a.get("publicationYear") or ""), "abstract": " ".join(desc.split())[:1200]})
    return out


def survivors(k, sids=None):
    rows = json.loads((HERE / "triage.json").read_text())
    if sids is not None:
        return [r for r in rows if r["sid"] in sids]
    return [r for r in rows if r["stage"] >= k]


def defs(r):
    return "\n".join(f"- {d}" for d in (r["triage"].get("definition_quotes") or [])) or "(none quoted)"


def sdir(r):
    return OUT / r["sid"].replace("#", "-").replace("/", "_")


def main(argv):
    k = int(argv[argv.index("--stage") + 1]) if "--stage" in argv else 4
    sids = set(Path(argv[argv.index("--sids") + 1]).read_text().split()) if "--sids" in argv else None
    rows = survivors(k, sids)
    if "queries" in argv:
        import concurrent.futures as cf
        with cf.ThreadPoolExecutor(8) as pool:
            list(pool.map(lambda r: ask(QUERIES.format(label=r.get("label", ""), paper=r["paper"], statement=r["triage"].get("statement_quote") or r["statement"], definitions=defs(r)),
                                        sdir(r) / "queries.md", "prior-queries", r["sid"]), rows))
    if "search" in argv:
        srows = rows
        if "--shard" in argv:  # phase A3: --shard i/n searches only the statements whose sid hashes to i mod n, so n processes can search side by side
            import zlib
            i, n = map(int, argv[argv.index("--shard") + 1].split("/"))
            srows = [r for r in rows if zlib.crc32(r["sid"].encode()) % n == i]
        for r in srows:
            d = sdir(r)
            if (d / "hits.json").exists() and "--redo-datacite" in argv:
                h = json.loads((d / "hits.json").read_text())
                if not h.get("datacite_any_word"):
                    for src in [k for k in h["hits"] if k.split(":")[0] in ("datacite", "arxiv")] + [k for k in h["failed"] if k.split(":")[0] in ("datacite", "arxiv")]:
                        kind, _, q = src.partition(":")
                        res = datacite(q) if kind == "datacite" else arxiv_search(q)
                        h["hits"].pop(src, None)
                        h["failed"] = [x for x in h["failed"] if x != src]
                        if res is None:
                            h["failed"].append(src)
                        else:
                            h["hits"][src] = res
                    h["datacite_any_word"] = True
                    (d / "hits.json").write_text(json.dumps(h, indent=1, ensure_ascii=False))
                    print(r["sid"], "DataCite and arXiv searches redone with any-word queries", flush=True)
            if (d / "hits.json").exists():
                h = json.loads((d / "hits.json").read_text())
                if h["failed"] and "--no-retry" not in argv:  # retry only the searches that failed (phase A3: --no-retry skips this; the rolling loop used it, and no final retry pass ran)
                    still = []
                    for src in h["failed"]:
                        kind, _, q = src.partition(":")
                        aid = base_id(r["paper"])
                        res = {"github-code": lambda: gh_search("code", q), "github-issues": lambda: gh_search("issues", q), "datacite": lambda: datacite(q),
                               "arxiv": lambda: arxiv_search(q), "openalex-citers": lambda: openalex_citers(aid), "s2-citers": lambda: s2_citers(aid)}[kind]()
                        if res is None:
                            still.append(src)
                        else:
                            h["hits"][src] = res
                    h["failed"] = still
                    (d / "hits.json").write_text(json.dumps(h, indent=1, ensure_ascii=False))
                    print(r["sid"], "retried;", len(still), "searches still failed", flush=True)
                continue
            q = first_json((d / "queries.md").read_text(), "{") if (d / "queries.md").exists() else None
            if not isinstance(q, dict):
                continue
            hits, failed = {}, []

            def put(src, items):
                if items is None:
                    failed.append(src)
                    return
                hits[src] = items
            aid = base_id(r["paper"])
            put("github-code:" + aid, gh_search("code", aid))
            put("github-issues:" + aid, gh_search("issues", aid))
            for t in (q.get("code_terms") or [])[:3]:
                put("github-code:" + t, gh_search("code", t))
                put("github-issues:" + t, gh_search("issues", t))
            for t in (q.get("queries") or [])[:6]:
                put("datacite:" + t, datacite(t))
            for t in (q.get("queries") or [])[:3]:
                put("arxiv:" + t, arxiv_search(t))
            put("openalex-citers", openalex_citers(aid))
            put("s2-citers", s2_citers(aid))
            d.mkdir(parents=True, exist_ok=True)
            (d / "hits.json").write_text(json.dumps({"sid": r["sid"], "queries": q, "failed": failed, "hits": hits}, indent=1, ensure_ascii=False))
            print(r["sid"], sum(len(v) for v in hits.values()), "hits;", len(failed), "searches failed", flush=True)
    if "judge" in argv:
        import concurrent.futures as cf

        def jd(r):
            d = sdir(r)
            if not (d / "hits.json").exists():
                return
            h = json.loads((d / "hits.json").read_text())
            lines, seen = [], set()
            for src, items in h["hits"].items():
                for it in items or []:
                    if "path" in it:
                        hid, txt = it.get("url"), f"file {it.get('repository', {}).get('nameWithOwner', '')}/{it.get('path')}"
                    elif "number" in it:
                        hid, txt = it.get("url"), f"issue/PR {it.get('repository', {}).get('nameWithOwner', '')}#{it.get('number')}: {it.get('title')}\n{(it.get('body') or '')[:800]}"
                    else:
                        hid, txt = it.get("id"), f"{it.get('title')} ({it.get('published', '')}; {it.get('publisher') or ''})\n{it.get('abstract', '')}"
                    if hid and hid not in seen and base_id(str(hid)) != base_id(r["paper"]):
                        seen.add(hid)
                        lines.append(f"[{hid}] (via {src.split(':')[0]})\n{txt}")
            return ask(JUDGE.format(label=r.get("label", ""), paper=r["paper"], statement=r["triage"].get("statement_quote") or r["statement"], n=len(lines), hits="\n\n".join(lines)[:900000]),
                       d / "judge.md", "prior-judge", r["sid"])
        with cf.ThreadPoolExecutor(8) as pool:
            list(pool.map(jd, rows))
    if "report" in argv:
        out = []
        for r in rows:
            d = sdir(r)
            h = json.loads((d / "hits.json").read_text()) if (d / "hits.json").exists() else {}
            j = first_json((d / "judge.md").read_text(), "{") if (d / "judge.md").exists() else None
            out.append({"sid": r["sid"], "paper": r["paper"], "label": r.get("label"), "field": r["field"], "n_hits": sum(len(v or []) for v in h.get("hits", {}).values()),
                        "failed": h.get("failed"), "judge": j})
        (HERE / "prior.json").write_text(json.dumps(out, indent=1, ensure_ascii=False) + "\n")
        print(len(out), "statements;", sum(1 for o in out if (o["judge"] or {}).get("verdict") == "no hit settles it"), "with no settling hit flagged")


if __name__ == "__main__":
    main(sys.argv[1:])
