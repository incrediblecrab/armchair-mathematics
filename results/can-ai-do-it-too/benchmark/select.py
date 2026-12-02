#!/usr/bin/env python3
"""Step 2 of the held-out benchmark: pick the held-out conjectures by a rule fixed before classify.py's answers were read.

  python3 -I benchmark/select.py

Eligible: classified as a disproof by an explicit counterexample that is computational, with a small witness and the arXiv identifier of the paper stating the conjecture; the Caiolo–Ferroni–Hoster folder is excluded (it is the main target). Order eligible folders by name, shuffle with random.Random(20261201), and take them in that order. A folder whose recall probe (probe.py) shows that GPT-6.2 Astra already knows the counterexample is skipped, and the next one is taken, until six are kept. Writes benchmark/eligible.json and benchmark/draw.json.
"""
import json
import random
from pathlib import Path

HERE = Path(__file__).resolve().parent
SEED, KEEP = 20261201, 6


def main():
    rows = json.loads((HERE / "classified.json").read_text())
    ok = sorted((r for r in rows if r.get("disproof") is True and r.get("computational") is True and r.get("witness_size") == "small" and r.get("arxiv_id") and r.get("folder") != "caiolo-ferroni-hoster"), key=lambda r: r["folder"])
    order = ok[:]
    random.Random(SEED).shuffle(order)
    (HERE / "eligible.json").write_text(json.dumps(ok, indent=1))
    (HERE / "draw.json").write_text(json.dumps([r["folder"] for r in order], indent=1))
    print(len(ok), "eligible; draw order:", [r["folder"] for r in order[:KEEP + 6]])


if __name__ == "__main__":
    main()
