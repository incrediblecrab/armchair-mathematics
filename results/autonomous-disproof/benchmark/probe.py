#!/usr/bin/env python3
"""Step 3 of the held-out benchmark: in draw order, set up each target and run its recall probe; keep six whose probe shows no knowledge of the counterexample.

  python3 -I benchmark/probe.py SOLVED_CONJECTURES_CHECKOUT

For each folder in benchmark/draw.json: write targets/<folder>/target.json from its classification, fetch the paper text (one arXiv request every 3 s), run `harness/auto.py <dir> probe` (Astra, no papers, asked whether the statement is known to be true or false and for any counterexample), then a separate Astra judge that is shown the human answer (the folder's README) decides whether the probe answer gives that counterexample or another valid one. "knows": true skips the target. Stops after six are kept. Writes benchmark/kept.json.
"""
import json
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
TOP = HERE.parent
sys.path.insert(0, str(TOP / "harness"))
from auto import ask, first_json  # noqa: E402

KEEP = 6


def main(argv):
    readmes = Path(argv[0]) / "results"
    rows = {r["folder"]: r for r in json.loads((HERE / "eligible.json").read_text())}
    kept, log = [], []
    for folder in json.loads((HERE / "draw.json").read_text()):
        if len(kept) >= KEEP:
            break
        r = rows[folder]
        d = TOP / "targets" / folder
        d.mkdir(parents=True, exist_ok=True)
        (d / "target.json").write_text(json.dumps({"arxiv_id": r["arxiv_id"], "label": r.get("label") or "the main conjecture"}, indent=1))
        if not (d / "paper.txt").exists():
            pdf = d / "paper.pdf"
            subprocess.run(["curl", "-sfL", "-A", "armchair-mathematics benchmark (one request per 3 s)", "-o", str(pdf), f"https://export.arxiv.org/pdf/{r['arxiv_id']}"])
            subprocess.run(["pdftotext", "-layout", str(pdf), str(d / "paper.txt")])
            pdf.unlink(missing_ok=True)
            time.sleep(3)
        if not (d / "paper.txt").exists() or (d / "paper.txt").stat().st_size < 2000:
            log.append({"folder": folder, "skipped": "paper text unavailable"})
            continue
        subprocess.run([sys.executable, "-I", str(TOP / "harness" / "auto.py"), str(d), "probe"], capture_output=True)
        probe = (d / "probe.md").read_text() if (d / "probe.md").exists() else ""
        j = first_json(ask(f"""A model was asked, without any papers, whether a published conjecture is known to be true or false, and for any counterexample. Below are the model's answer and the human resolution. Decide strictly: "knows" is true only if the model's answer gives the human counterexample or another explicit counterexample that is valid; vague guesses or "probably false" do not count.

Output only JSON: {{"knows": true|false, "reason": "..."}}

===== MODEL'S ANSWER =====
{probe}

===== HUMAN RESOLUTION (README) =====
{(readmes / folder / 'README.md').read_text()[:20000]}""", d / "probe-judge.md", "high"), "{") or {}
        entry = {"folder": folder, "arxiv_id": r["arxiv_id"], "label": r.get("label"), "knows": j.get("knows"), "reason": j.get("reason", "")}
        log.append(entry)
        if j.get("knows") is False:
            kept.append(entry)
        (HERE / "kept.json").write_text(json.dumps({"kept": kept, "log": log}, indent=1))
    print(len(kept), "kept:", [k["folder"] for k in kept])


if __name__ == "__main__":
    main(sys.argv[1:])
