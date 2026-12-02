#!/usr/bin/env python3
"""Statement fidelity check: one GPT-6.2 Astra call per target, given the citing paper's text and the reader's statement.md, asking whether the statement is the original conjecture or the citing paper's paraphrase of it, and what could make a counterexample to the extracted statement miss the original.

Added December 2, 2026, after the first hand checks: of the first four verifier-confirmed runs, one refuted only the citing paper's paraphrase (c0061, Stanley) and one only the citing paper's printed wording (c0110, Saegusa). It changes no run; it tells a person which statements to compare with the original source before or after a run. c0061 is the planted case: a check that does not flag it is not working.

  python3 -I fidelity.py run [PARALLEL]     writes fidelity/<cid>.md for every target folder (cached)
  python3 -I fidelity.py report             writes fidelity.md
"""
import json
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE / "fidelity"
MODEL = "gpt-6.2-astra"

PROMPT = """You are checking the input of an automated counterexample search, not doing the search.

A recent paper (full text below) cites a conjecture that was posed earlier, by other authors or in an earlier paper. A reader model extracted the statement and its definitions from this paper (below, STATEMENT). A search will try to refute STATEMENT. A refutation only matters if it refutes the conjecture as its original authors posed it.

Using only the paper text and what you know, answer in one JSON object, no other text:
{{
 "label_in_paper": "the label or location the paper gives it",
 "original_source": "who first posed it and where, as the paper cites it (authors, year, title or arXiv id if given; 'unknown' if the paper does not say)",
 "original_on_arxiv": "arXiv id of the original source if you are confident, else ''",
 "paper_quotes_verbatim": true/false (does the paper reproduce the original statement, or does it restate, specialize, generalize or summarize it?),
 "extracted_matches_paper": true/false (does STATEMENT match what this paper says, quantifiers and definitions included?),
 "risks": ["each concrete way a counterexample to STATEMENT could fail to refute the original: dropped hypotheses, changed quantifiers or ranges, a stronger form than the original, undefined normalizations, finite vs infinite variables, different conventions; be specific"],
 "what_to_check_in_original": "the exact point a person must read in the original source",
 "verdict": "faithful" | "paraphrase-risk" | "unfaithful"
}}
Use "paraphrase-risk" whenever the paper does not quote the original and the restatement could plausibly be stronger or differently quantified; "unfaithful" if STATEMENT is clearly not what this paper or the original says.

STATEMENT:
{statement}

PAPER TEXT:
{paper}
"""


def model_cli():
    """The command that sends one prompt to the model (`<cli> ask --model M --effort E --timeout S --text -`): $ARMCHAIR_MODEL_CLI, else the first line of a .model-cli file in this or a parent directory (not tracked)."""
    import os
    from pathlib import Path as _P
    if os.environ.get("ARMCHAIR_MODEL_CLI"):
        return os.environ["ARMCHAIR_MODEL_CLI"]
    for d in _P(__file__).resolve().parents:
        if (d / ".model-cli").exists():
            return (d / ".model-cli").read_text().split()[0]
    raise SystemExit("set ARMCHAIR_MODEL_CLI to the model command-line tool")


def ask(cid, folder):
    out = OUT / f"{cid}.md"
    if out.exists() and out.read_text().strip():
        return cid, "cached"
    prompt = PROMPT.format(statement=(folder / "statement.md").read_text(), paper=(folder / "paper.txt").read_text())
    for _ in range(3):
        r = subprocess.run([model_cli(), "ask", "--model", MODEL, "--effort", "xhigh", "--timeout", "1800", "--text", "-"], input=prompt, capture_output=True, text=True)
        if r.returncode == 0 and "{" in r.stdout:
            out.write_text(r.stdout)
            return cid, "ok"
    return cid, "failed"


def targets():
    for d in sorted((HERE / "targets").iterdir()):
        if re.fullmatch(r"c\d{4}", d.name) and (d / "statement.md").exists() and (d / "paper.txt").exists():
            yield d.name, d


def parse(text):
    m = re.search(r"\{.*\}", text, re.S)
    try:
        return json.loads(m.group(0)) if m else None
    except json.JSONDecodeError:
        return None


def main(argv):
    OUT.mkdir(exist_ok=True)
    if argv[0] == "run":
        par = int(argv[1]) if len(argv) > 1 else 16
        with ThreadPoolExecutor(par) as ex:
            for cid, st in ex.map(lambda t: ask(*t), list(targets())):
                print(cid, st, flush=True)
    elif argv[0] == "report":
        rows, counts = [], {}
        for cid, _ in targets():
            f = OUT / f"{cid}.md"
            j = parse(f.read_text()) if f.exists() else None
            if not j:
                rows.append(f"| {cid} | no answer | | | |")
                continue
            v = j.get("verdict", "?")
            counts[v] = counts.get(v, 0) + 1
            risks = "; ".join(j.get("risks", []))[:400].replace("|", "/").replace("\n", " ")
            rows.append(f"| {cid} | {v} | {str(j.get('original_source', ''))[:120].replace('|', '/')} | {j.get('original_on_arxiv', '')} | {risks} |")
        head = ["# Statement fidelity", "", "One GPT-6.2 Astra call per target (`fidelity.py`): is the extracted statement the original conjecture, or the citing paper's restatement of it? The verdicts are the model's and only say which originals a person reads first.", "",
                "Verdicts: " + ", ".join(f"{k} {v}" for k, v in sorted(counts.items())) + ".", "",
                "| Target | Verdict | Original source (as cited) | Original on arXiv | Risks |", "|---|---|---|---|---|"]
        (HERE / "fidelity.md").write_text("\n".join(head + rows) + "\n")
        print("\n".join(head[4:5]))


if __name__ == "__main__":
    main(sys.argv[1:])
