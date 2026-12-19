#!/usr/bin/env python3
"""Phase A3: reading packets for the statements that reach the Lean-feasible column, so each can be read on the rendered page.

  python3 -I reading.py packets     reading/<sid>.json: the statement and definition quotes with their PDF pages, the triage, and the prior-work judge's flags
  python3 -I reading.py pdfs        the PDF of each such paper into papers/pdf/ (git-ignored), one request every 3 s, for rendering pages with pdftoppm

The verdicts are written by hand (here, by the agent that read each page) into prior-verdicts.tsv: sid, "open" or "settled", "yes" or "no" for kept after reading, and a note. That file, not this script, decides the last two funnel columns.
"""
import json
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import HERE, PAPERS, base_id, first_json  # noqa: E402
from harvest import get  # noqa: E402

OUT = HERE / "reading"


def rows():
    return [r for r in json.loads((HERE / "triage.json").read_text()) if r["stage"] >= 4]


def main(argv):
    rs = rows()
    if "packets" in argv:
        OUT.mkdir(exist_ok=True)
        for r in rs:
            d = HERE / "prior" / r["sid"].replace("#", "-").replace("/", "_")
            j = first_json((d / "judge.md").read_text(), "{") if (d / "judge.md").exists() else None
            t = r["triage"]
            pk = {"sid": r["sid"], "paper": r["paper"], "title": r["title"], "field": r["field"], "primary": r.get("primary"), "tier": r["tier"], "label": r.get("label"),
                  "extracted_statement": r["statement"], "statement_quote": t.get("statement_quote"), "page_hint": t.get("page_hint"),
                  "statement_pdf_page": (r.get("quotes") or {}).get("statement_page"), "statement_match": (r.get("quotes") or {}).get("statement_match"),
                  "definition_quotes": t.get("definition_quotes"), "definition_pdf_pages": (r.get("quotes") or {}).get("definition_pages"),
                  "triage": {k: t.get(k) for k in ("kind", "quantifier", "domain", "definitions", "witness_size", "lean", "hedges", "origin", "status", "status_note", "famous", "one_object", "decidable_check", "near_misses", "where_to_look", "promise")},
                  "prior_judge": j, "prior_hits_file": str((d / "hits.json").relative_to(HERE)) if (d / "hits.json").exists() else None,
                  "pdf": str((PAPERS / "pdf" / (base_id(r["paper"]).replace("/", "_") + ".pdf")).relative_to(HERE))}
            (OUT / (r["sid"].replace("#", "-").replace("/", "_") + ".json")).write_text(json.dumps(pk, indent=1, ensure_ascii=False))
        print(len(rs), "packets")
    if "pdfs" in argv:
        (PAPERS / "pdf").mkdir(parents=True, exist_ok=True)
        for aid in sorted({r["paper"] for r in rs}):
            f = PAPERS / "pdf" / (base_id(aid).replace("/", "_") + ".pdf")
            if f.exists() and f.stat().st_size > 1000:
                continue
            try:
                f.write_bytes(get(f"https://export.arxiv.org/pdf/{aid}"))
            except RuntimeError:
                f.write_bytes(get(f"https://arxiv.org/pdf/{aid}"))
            time.sleep(3)
        print("pdfs on disk:", len(list((PAPERS / "pdf").glob("*.pdf"))))


if __name__ == "__main__":
    main(sys.argv[1:])
