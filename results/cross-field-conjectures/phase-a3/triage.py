#!/usr/bin/env python3
"""Phase A3 copy of ../triage.py (sha256 in source-sha256.txt); the prompt, the keep rules and the quote location are unchanged. `run` is normally done by pipeline.py, which calls triage_paper() below as each extraction finishes; triage_paper() is the body of the original `run` loop, moved into a function.

Stage 3: triage every extracted statement with GPT-6.2 Astra, one call per paper, with the paper's text attached.

  python3 -I triage.py [--parallel N] run report

run     triage/<paper>.md (cached)
report  triage.json (every statement with its triage and quote checks) and the funnel columns used by funnel.py

The fields of ../cited-open-conjectures/triage.py (origin, status, famous, one_object, decidable_check, near_misses, where_to_look, promise) are kept, and six are added: (a) mathematical or empirical claim; (b) universal or existential; (c) the exact domain a witness would live in; (d) whether every definition is given in the paper, with verbatim quotes; (e) witness size and Lean feasibility; (f) numerical, asymptotic, generic, large-N or approximate hedges. Unlike the memory-only triage there, the paper is attached, because (d) and the verbatim statement cannot come from memory. Each quote is then located in the paper's text by script (common.locate: contiguous, or for two-column pages at least 90% of its words in order within a bounded window) and given its PDF page; a quote that cannot be located is marked so, never accepted silently. Status and origin remain model judgments; "still open" in the funnel comes only from the prior-work searches (prior.py).

Keep rules, applied in this order so that each funnel column is a subset of the one before:
1. mathematical: kind == "mathematical";
2. universal: quantifier == "universal" and one_object is true;
3. exact and defined: domain is not "needs floating point", hedges is empty, definitions == "quoted", and the statement quote and every definition quote are located in the text;
4. Lean-feasible: lean is "small decide" or "certificate" or "plausible".
"""
import concurrent.futures as cf
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import HERE, ask, base_id, first_json, locate, text_path  # noqa: E402

OUT = HERE / "triage"

PROMPT = """Below is a paper posted on arXiv in October or November 2026 and a list of statements extracted from it: conjectures, open questions or open problems that the paper poses or cites. We want only statements that a single explicit finite object, checked by exact arithmetic and then by a proof assistant's kernel, could refute. Judge each statement strictly, from the paper and your memory. Be honest about what you do not know; never invent a reference.

For each statement give:
1. "sid": as given.
2. "statement_quote": the statement exactly as the paper prints it, copied verbatim from the paper text below (a contiguous passage; keep the paper's words, do not paraphrase or fill in symbols), and "page_hint": where it is (section or label).
3. "kind": "mathematical" if it is a precise claim about mathematical objects that holds or fails by proof or computation alone; "empirical" if it is a claim about physical systems, experiments, data, simulations or real-world behaviour, or depends on a physical model not fully specified as mathematics.
4. "quantifier": "universal" if it says something holds for every object in a class (so one object refutes it); "existential" if it asserts existence, attainment, sharpness or optimality of something; "other" for anything else (a request for a characterisation, a classification, a "how" or "why" question).
5. "domain": the exact-arithmetic domain a refuting witness and its check would live in: "Z", "Q", "finite field", "Q(i)", "number field: <which>", "algebraic numbers", or "needs floating point" if deciding it needs real-number approximation, continuous optimisation, limits or integrals without closed form.
6. "definitions": "quoted" if every object, parameter and condition the statement uses is defined in the paper text; "standard, unstated" if it relies on definitions the paper treats as standard and does not state; "partly unstated" otherwise. "definition_quotes": verbatim quotes from the paper text of each definition the statement uses (empty list if none are given in the paper).
7. "witness_size": a short estimate of the smallest plausible refuting object (e.g. "graph on ~10 vertices", "4x4 integer matrix", "game with 3 players and 3 strategies each", "Hamiltonian on 6 qubits: 64x64 rational matrix").
8. "lean": "small decide" if a kernel check by decide on a small object looks feasible; "certificate" if a checkable certificate (exact eigenvector, rational sum-of-squares, explicit inverse) would make it feasible; "plausible" if probably feasible with more work; "heavy" if the check is a large computation; "infeasible" if no finite certificate exists.
9. "hedges": a list drawn from "numerical", "asymptotic", "generic", "for large N", "approximately", "thermodynamic limit", "with high probability", "in expectation" naming every such qualifier in the statement (empty list if none).
10. The fields of our earlier triage: "origin" (who first posed it and where, or "this paper"), "status" ("open", "proved", "disproved" or "unknown", from memory; only proved or disproved if you are confident), "status_note" (one sentence), "famous" (0-3), "one_object" (true if one explicit finite object with an exact computation would refute it), "decidable_check" (0-3, how cheaply the deciding quantity of a candidate object can be computed exactly), "near_misses" (one or two sentences, or "none known"), "where_to_look" (one sentence), "promise" (0-10).

Output only JSON: a list with one object per statement, with exactly those keys.

===== STATEMENTS =====
{statements}

===== PAPER arXiv:{paper}: {title} =====
{body}"""

LEAN_OK = {"small decide", "certificate", "plausible"}


def stage(row):
    """The last funnel column a statement reaches (0 = extracted only)."""
    t = row.get("triage") or {}
    if t.get("kind") != "mathematical":
        return 0
    if not (t.get("quantifier") == "universal" and t.get("one_object") is True):
        return 1
    q = row.get("quotes") or {}
    if not (t.get("domain") and t.get("domain") != "needs floating point" and not t.get("hedges") and t.get("definitions") == "quoted"
            and q.get("statement_page") and q.get("definitions_located") == q.get("definitions_total") and (q.get("definitions_total") or 0) > 0):
        return 2
    if t.get("lean") not in LEAN_OK:
        return 3
    return 4


def triage_paper(pid, ss):
    body = text_path(pid).read_text(errors="replace")[:600000]
    lst = "\n\n".join(f"[{s['sid']}] {s.get('label', '')} (posed by {s.get('posed_by', '')})\n{s['statement']}" for s in ss)
    return ask(PROMPT.format(statements=lst, paper=ss[0]["paper"], title=ss[0]["title"], body=body), OUT / f"{pid.replace('/', '_')}.md", "triage", pid, effort="xhigh")


def main(argv):
    par = int(argv[argv.index("--parallel") + 1]) if "--parallel" in argv else 12
    st = json.loads((HERE / "statements.json").read_text())
    by = {}
    for s in st:
        by.setdefault(base_id(s["paper"]), []).append(s)
    if "run" in argv:
        def one(pid):
            return triage_paper(pid, by[pid])
        with cf.ThreadPoolExecutor(par) as pool:
            fs = [pool.submit(one, pid) for pid in by]
            done = 0
            for f in cf.as_completed(fs):
                done += bool(f.result())
                if done % 25 == 0:
                    print("triaged", done, "of", len(fs), flush=True)
        print("triage", done, "of", len(fs), flush=True)
    if "report" in argv:
        rows = []
        for pid, ss in by.items():
            f = OUT / f"{pid.replace('/', '_')}.md"
            ans = first_json(f.read_text()) if f.exists() else None
            ans = {a.get("sid"): a for a in ans if isinstance(a, dict)} if isinstance(ans, list) else {}
            text = text_path(pid).read_text(errors="replace") if text_path(pid).exists() else ""
            for s in ss:
                t = ans.get(s["sid"])
                row = {**s, "triage": t}
                if t:
                    dq = [d for d in (t.get("definition_quotes") or []) if isinstance(d, str) and d.strip()]
                    found = [locate(d, text, mode=True) for d in dq]
                    sp, sm = locate(t.get("statement_quote") or "", text, mode=True)
                    row["quotes"] = {"statement_page": sp, "statement_match": sm, "definitions_total": len(dq),
                                     "definitions_located": sum(f[0] is not None for f in found), "definition_pages": [f[0] for f in found],
                                     "all_exact": sm == "exact" and all(f[1] == "exact" for f in found)}
                row["stage"] = stage(row)
                rows.append(row)
        (HERE / "triage.json").write_text(json.dumps(rows, indent=1, ensure_ascii=False) + "\n")
        print(len(rows), "statements;", sum(bool(r["triage"]) for r in rows), "triaged;", "by stage:", {k: sum(r["stage"] >= k for r in rows) for k in range(5)})


if __name__ == "__main__":
    main(sys.argv[1:])
