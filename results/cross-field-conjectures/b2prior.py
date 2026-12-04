#!/usr/bin/env python3
"""Phase B2: the full prior-work searches for the pilot candidates, before any compute (prior-b2.md).

  python3 -I b2prior.py search [KEY...]     scripted searches into b2/prior/KEY/hits.json (resumable; failed searches are recorded as failed and retried on a rerun)
  python3 -I b2prior.py judge [KEY...]      GPT-6.2 Astra flags hits that may settle the statement (b2/prior/KEY/judge.md); a flag goes to a person, it is not a verdict
  python3 -I b2prior.py review yNNN...      GPT-6.2 Astra compares each person-added paragraph of targets/yNNN/statement-corrected.md with the paper (statement-review/yNNN.md), told not to judge truth or propose counterexamples
  python3 -I b2prior.py jung                every DataCite record under the creator "Jung, Henry Chan", matched against each candidate's patterns (b2/prior/jung.json)

It reuses phase A3's search functions and prompts (phase-a3/prior.py) unchanged, with three differences, all required for phase B2:
  1. GitHub searches cover ten AI-result repositories, not six (REPOS below), with pull requests included;
  2. citers are searched for the ORIGIN paper that first posed the question (Semantic Scholar and OpenAlex, by arXiv id or DOI), not only for the paper the statement was extracted from;
  3. DataCite is also searched within the records of the high-volume depositors "He, Zixuan" and "Jung, Henry Chan", by object and phrasing, and by the source's author surnames in descriptions since the source was posted, because such deposits cite a source by author and section rather than by arXiv id (prior-pilot.md).
Every model call is logged with its model in b2/calls.jsonl, never in phase A's, A2's or A3's call logs.
"""
import json
import sys
import time
import urllib.parse
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / "phase-a3"))
import common  # noqa: E402  (phase A3's ask(), with a model argument)
import prior  # noqa: E402  (phase A3's search functions and prompts)

B2 = HERE / "b2"
OUT = B2 / "prior"
common.CALLS = B2 / "calls.jsonl"  # every B2 model call is logged here, with its model
prior.REPOS = ["the-omega-institute/trureturing", "lefttosolve2/open-math-agents", "Javiops/conjeturas-resultados", "mxym/math", "1337isnot1337/solved-conjectures",
               "kolinhuang0427/open-math-results", "s66lem/conjectures", "andyst-dev/conjecture-hunting", "rainwangphy/aftd-platform", "openai/math"]
prior.INCLUDE_PRS = True
DEPOSITORS = ["He, Zixuan", "Jung, Henry Chan"]


def cands():
    return json.loads((B2 / "candidates.json").read_text())


def s2_citers(ref):
    """Semantic Scholar citers of one paper, ref = 'arXiv:ID' or 'DOI:...', every page up to 1,000."""
    out, off = [], 0
    while True:
        t = prior.curl(f"https://api.semanticscholar.org/graph/v1/paper/{urllib.parse.quote(ref, safe=':/')}/citations?fields=title,externalIds,abstract,publicationDate&limit=100&offset={off}", tries=1)
        time.sleep(3)
        if t is None:
            return None if not out else out
        d = json.loads(t)
        out += [{"id": (c["citingPaper"].get("externalIds") or {}).get("ArXiv") or (c["citingPaper"].get("externalIds") or {}).get("DOI") or c["citingPaper"].get("paperId"),
                 "title": c["citingPaper"].get("title"), "published": c["citingPaper"].get("publicationDate"), "abstract": (c["citingPaper"].get("abstract") or "")[:1200]} for c in d.get("data", [])]
        if d.get("next") is None or off >= 900:
            return out
        off = d["next"]


def s2_search(q):
    t = prior.curl("https://api.semanticscholar.org/graph/v1/paper/search?" + urllib.parse.urlencode({"query": q, "fields": "title,externalIds,abstract,publicationDate", "limit": 25}), tries=1)
    time.sleep(3)
    if t is None:
        return None
    return [{"id": (p.get("externalIds") or {}).get("ArXiv") or (p.get("externalIds") or {}).get("DOI") or p.get("paperId"), "title": p.get("title"),
             "published": p.get("publicationDate"), "abstract": (p.get("abstract") or "")[:1200]} for p in json.loads(t).get("data", [])]


OPENALEX_SPENT = False


def openalex_once(url):
    """One OpenAlex request. Its keyless daily budget ran out on December 4, 2026 (HTTP 429 "daily_budget", with a retry-after of about an hour); once that answer is seen, later OpenAlex searches in this process are recorded as failed at once instead of waiting through retries."""
    global OPENALEX_SPENT
    if OPENALEX_SPENT:
        return None
    t = prior.curl(url, tries=1)
    if t is None:
        import subprocess
        r = subprocess.run(["curl", "-sS", "-A", prior.UA, url], capture_output=True, text=True)
        if "daily_budget" in r.stdout:
            OPENALEX_SPENT = True
    return t


def openalex_citers(ref):
    """OpenAlex citers of one paper (ref = 'arXiv:ID' or 'DOI:...'), up to 200."""
    doi = "10.48550/arXiv." + ref[6:] if ref.startswith("arXiv:") else ref[4:]
    t = openalex_once(f"https://api.openalex.org/works/doi:{doi}")
    if t is None:
        return None
    wid = json.loads(t)["id"].rsplit("/", 1)[-1]
    t = openalex_once(f"https://api.openalex.org/works?filter=cites:{wid}&per-page=200")
    if t is None:
        return None
    return [{"id": w.get("doi") or w.get("id"), "title": w.get("title"), "published": w.get("publication_date"), "abstract": ""} for w in json.loads(t).get("results", [])]


def datacite_raw(params):
    t = prior.curl("https://api.datacite.org/dois?" + urllib.parse.urlencode(params))
    time.sleep(1)
    if t is None:
        return None
    out = []
    for x in json.loads(t).get("data", []):
        a = x.get("attributes", {})
        desc = " ".join(str(d.get("description", "")) for d in (a.get("descriptions") or []))
        out.append({"id": a.get("doi"), "title": " ".join(str((a.get("titles") or [{}])[0].get("title", "")).split()), "published": str(a.get("published") or a.get("publicationYear") or ""),
                    "created": a.get("created"), "publisher": a.get("publisher"), "creators": [c.get("name") for c in (a.get("creators") or [])][:5], "abstract": " ".join(desc.split())[:1200]})
    return out


def depositor(name, q):
    return datacite_raw({"query": f'creators.name:"{name}" AND ({prior.any_word(q)})', "sort": "relevance", "page[size]": 25})


def described_since(term, since):
    return datacite_raw({"query": f"descriptions.description:({term}) AND created:[{since} TO *]", "sort": "-created", "page[size]": 100})


def zenodo(q):
    t = prior.curl("https://zenodo.org/api/records?" + urllib.parse.urlencode({"q": q, "size": 25, "sort": "bestmatch"}))
    time.sleep(2)
    if t is None:
        return None
    return [{"id": "10.5281/zenodo." + str(h.get("id")), "title": h["metadata"].get("title"), "published": h["metadata"].get("publication_date"),
             "creators": [c.get("name") for c in h["metadata"].get("creators", [])][:5], "abstract": " ".join(str(h["metadata"].get("description", "")).split())[:1200]} for h in json.loads(t).get("hits", {}).get("hits", [])]


def search(c):
    d = OUT / c["key"]
    d.mkdir(parents=True, exist_ok=True)
    f = d / "hits.json"
    h = json.loads(f.read_text()) if f.exists() else {"key": c["key"], "sid": c["sid"], "failed": [], "hits": {}}
    jobs = []
    aid = c["source"]
    for q in [aid, aid + c.get("version", "v1")] + c["issue_terms"]:
        jobs.append(("github-issues:" + q, lambda q=q: prior.gh_search("issues", q)))
    for q in [aid] + c["code_terms"]:
        jobs.append(("github-code:" + q, lambda q=q: prior.gh_search("code", q)))
    for q in c["phrases"]:
        jobs.append(("datacite:" + q, lambda q=q: prior.datacite(q)))
        jobs.append(("zenodo:" + q, lambda q=q: zenodo(q)))
    for q in c["phrases"][:4]:
        jobs.append(("arxiv:" + q, lambda q=q: prior.arxiv_search(q)))
        jobs.append(("s2-search:" + q, lambda q=q: s2_search(q)))
    for name in DEPOSITORS:
        for q in c["phrases"][:3]:
            jobs.append((f"depositor:{name}:{q}", lambda name=name, q=q: depositor(name, q)))
    for term in c["described"]:
        jobs.append(("described-since:" + term, lambda term=term: described_since(term, c["since"])))
    for ref in ["arXiv:" + aid] + c["origins"]:
        jobs.append(("s2-citers:" + ref, lambda ref=ref: s2_citers(ref)))
        jobs.append(("openalex-citers:" + ref, lambda ref=ref: openalex_citers(ref)))
    for src, fn in jobs:
        if src in h["hits"]:
            continue
        res = fn()
        h["failed"] = [x for x in h["failed"] if x != src]
        if res is None:
            h["failed"].append(src)
        else:
            h["hits"][src] = res
        f.write_text(json.dumps(h, indent=1, ensure_ascii=False))
    print(c["key"], sum(len(v) for v in h["hits"].values()), "hits;", len(h["failed"]), "searches failed:", h["failed"], flush=True)


def jung():
    """Every record under 'Jung, Henry Chan' (paged), then each candidate's patterns matched in titles and descriptions."""
    import re
    recs, url = [], "https://api.datacite.org/dois?" + urllib.parse.urlencode({"query": 'creators.name:"Jung, Henry Chan"', "page[size]": 1000, "page[cursor]": 1})
    while url:
        t = prior.curl(url)
        if t is None:
            print("jung: a page failed; recorded as failed")
            break
        d = json.loads(t)
        for x in d.get("data", []):
            a = x["attributes"]
            recs.append({"id": a.get("doi"), "created": a.get("created"), "title": " ".join(str((a.get("titles") or [{}])[0].get("title", "")).split()),
                         "abstract": " ".join(" ".join(str(z.get("description", "")) for z in (a.get("descriptions") or [])).split())[:3000]})
        url = (d.get("links") or {}).get("next")
        time.sleep(1)
    match = {}
    for c in cands():
        pat = re.compile("|".join(c["patterns"]), re.I)
        match[c["key"]] = [r for r in recs if pat.search(r["title"] + " " + r["abstract"])]
    (OUT / "jung.json").write_text(json.dumps({"records": len(recs), "complete": url is None, "matches": match}, indent=1, ensure_ascii=False))
    print("jung:", len(recs), "records;", {k: len(v) for k, v in match.items()})


def judge(c):
    d = OUT / c["key"]
    h = json.loads((d / "hits.json").read_text())
    lines, seen = [], set()
    for src, items in h["hits"].items():
        for it in items or []:
            if "path" in it:
                hid, txt = it.get("url"), f"file {it.get('repository', {}).get('nameWithOwner', '')}/{it.get('path')}"
            elif "number" in it:
                hid, txt = it.get("url"), f"issue/PR {it.get('repository', {}).get('nameWithOwner', '')}#{it.get('number')}: {it.get('title')}\n{(it.get('body') or '')[:800]}"
            else:
                hid, txt = it.get("id"), f"{it.get('title')} ({it.get('published', '')}; {it.get('publisher') or ''}; {', '.join(it.get('creators') or [])})\n{it.get('abstract', '')}"
            if hid and hid not in seen and common.base_id(str(hid)).lower() not in (c["source"].lower(), "10.48550/arxiv." + c["source"].lower()):
                seen.add(hid)
                lines.append(f"[{hid}] (via {src.split(':')[0]})\n{txt}")
    return common.ask(prior.JUDGE.format(label=c["label"], paper=c["source"], statement=c["statement"], n=len(lines), hits="\n\n".join(lines)[:900000]),
                      d / "judge.md", "b2-prior-judge", c["key"], model="gpt-6.2-astra")


REVIEW = """Below is a research paper and a statement taken from it. The statement consists of the passage a reader extracted from the paper, with the definitions it quoted, followed by one paragraph marked as added by a person, which gives the reading of the statement that will be tested and what would count as a counterexample. Compare the added paragraph with the paper, carefully.

1. Quotations and references: is anything misquoted, or attributed to the wrong place?
2. Hypotheses and scope: does the reading match what the paper states or asks? Is any hypothesis, convention or definition of the paper dropped, added or changed, and does any change make the tested statement weaker, stronger, or different from the paper's?
3. Counterexample criterion: would an object meeting the stated criterion refute the statement as the paper poses it? Is anything missing from the criterion?

Do not judge whether the statement is true, and do not propose or look for counterexamples. Output a numbered list with one item per point above, plus any other error you find; be specific and cite pages.

===== STATEMENT =====
{statement}

===== PAPER (arXiv:{aid}) =====
{paper}"""


def review(slug):
    import json as _j
    d = HERE / "targets" / slug
    spec = _j.loads((d / "target.json").read_text())
    paper = (d / "paper.txt").read_text(errors="replace")[:400000]
    return common.ask(REVIEW.format(statement=(d / "statement-corrected.md").read_text(), aid=spec["arxiv_id"], paper=paper),
                      HERE / "statement-review" / f"{slug}.md", "b2-statement-review", slug, model="gpt-6.2-astra")


def main(argv):
    keys = [a for a in argv[1:]]
    cs = [c for c in cands() if not keys or c["key"] in keys] if argv[0] in ("search", "judge") else []
    if argv[0] == "search":
        for c in cs:
            search(c)
    elif argv[0] == "jung":
        jung()
    elif argv[0] == "review":
        import concurrent.futures as cf
        with cf.ThreadPoolExecutor(9) as pool:
            for slug, r in zip(argv[1:], pool.map(review, argv[1:])):
                print(slug, "reviewed" if r else "review FAILED", flush=True)
    elif argv[0] == "judge":
        import concurrent.futures as cf
        with cf.ThreadPoolExecutor(7) as pool:
            for c, r in zip(cs, pool.map(judge, cs)):
                print(c["key"], "judged" if r else "judge FAILED", flush=True)


if __name__ == "__main__":
    main(sys.argv[1:])
