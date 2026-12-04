#!/usr/bin/env python3
"""Deep-think track for version 3 (December 3, 2026): one long-context GPT-6.2 Astra researcher per unsettled target, reading the whole record.

  python3 -I harness/think_v3.py RUN_DIR      RUN_DIR (runs/<slug>-think) holds target.json like a replicate's

Each attempt gives one GPT-6.2 Astra call (xhigh, one prompt, no tools, web or files) the packet and everything the target's replicates have
produced so far (their research logs, candidate arguments and the largest verified Lean library), and asks for a complete Lean proof of either
answer or, failing that, the most valuable next lemma; it then repairs against the Lean compiler for up to five turns. Lean is the only judge,
through prove.py's gate (no sorry, no forbidden construct, only propext, Classical.choice and Quot.sound). The record it reads is the system's
own earlier work, with no human input, as in version 3.1's relay. Attempts repeat until the target is settled in Lean.
"""
import importlib.util
import json
import re
import sys
import time
from pathlib import Path

_spec = importlib.util.spec_from_file_location("prove", Path(__file__).with_name("prove.py"))
prove = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(prove)

CORPUS_CHARS = 600000
REPAIR_TURNS = 5


def siblings(d):
    slug = re.sub(r"-think\d*$", "", d.name)
    return sorted(d.parent.glob(f"{slug}-v3-r*"), key=lambda p: int(re.search(r"r(\d+)$", p.name).group(1)))


def think_dirs(d):
    slug = re.sub(r"-think\d*$", "", d.name)
    return sorted(d.parent.glob(f"{slug}-think*"))


def settled(d):
    return any((r / "SUCCESS.md").exists() for r in siblings(d) + think_dirs(d))


def corpus(d):
    parts = []
    for r in reversed(siblings(d)):
        for name in ("log.md", "FINAL.md"):
            f = r / name
            if f.exists():
                parts.append(f"===== {r.name}/{name} =====\n{f.read_text(errors='replace')[:30000]}")
        for c in sorted((r / "candidates").glob("*.json")) if (r / "candidates").exists() else []:
            parts.append(f"===== {r.name}/candidates/{c.name} =====\n{c.read_text(errors='replace')[:20000]}")
    for t in think_dirs(d):  # the latest attempts of this loop and of its sibling deep-think loops on the same target
        for a in sorted(t.glob("a*/transcript.json"))[-3:]:
            tr = json.loads(a.read_text() or "[]")
            if tr and tr[-1].get("final"):
                parts.append(f"===== deep-think {t.name}/{a.parent.name} (final report) =====\n{tr[-1]['reply'][:15000]}")
    return "\n\n".join(parts)[:CORPUS_CHARS]


def best_library(d):
    libs = [r / "library.lean" for r in siblings(d) if (r / "library.lean").exists()]
    return max(libs, key=lambda f: f.read_text().count("\n-- from"), default=None)


def main(argv):
    d = Path(argv[0]).resolve()
    while not settled(d):
        lib = best_library(d)
        if lib is not None:
            (d / "library.lean").write_text(f"-- library carried over from {lib.parent.name}\n" + lib.read_text())
        t = prove.Target(d)
        done = sorted(d.glob("a[0-9][0-9][0-9]"))
        last = done[-1] if done else None
        unfinished = last is not None and not ((last / "transcript.json").exists() and json.loads((last / "transcript.json").read_text() or "[]")[-1:] and json.loads((last / "transcript.json").read_text())[-1].get("final"))
        a = last if unfinished else d / f"a{len(done) + 1:03d}"
        floor = " For this target, a bound counts only with an explicit κ > 0." if t.kind == "bound" else ""
        if t.kind == "decide":  # attempts alternate direction, offset between sibling loops, so both sides are always being worked on
            m = re.search(r"-think(\d*)$", d.name)
            side = (len(sorted(d.glob("a[0-9][0-9][0-9]"))) + int(m.group(1) or 1)) % 2
            floor += (" In this attempt, work on proving not-P: construct the explicit object that refutes P and prove in Lean that it does." if side else " In this attempt, work on proving P.")
        base = (t.goal() + "\n\n" + prove.SANDBOX + "\n\nYou are a single deep-thinking researcher. Below is the complete record of everything the research team has produced on this question so far. "
                "Study all of it, find what the team has missed or failed to combine, and think as long as you need. Then, in your first turn, reply with EXACTLY ONE ```lean block: "
                "preferably a complete proof of `answer_P` or `answer_notP` (or `answer`), and otherwise the single most valuable next lemma, stated and proved in full. "
                "Later turns show you the compiler's output; repair your block, or reply with a line starting REPORT: giving what you established, the exact remaining gap, and the most promising next step." + floor +
                f" At most {REPAIR_TURNS} turns; the last must be REPORT.\n\n===== THE TEAM'S RECORD =====\n" + corpus(d))
        t.loop(base, a, REPAIR_TURNS, "REPORT")
        for name in ("SUCCESS.md",):
            if (d / name).exists():
                (a / "SETTLED").write_text("settled in Lean in this attempt\n")
        time.sleep(5)
    print("settled")


if __name__ == "__main__":
    main(sys.argv[1:])
