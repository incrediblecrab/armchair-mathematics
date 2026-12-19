#!/usr/bin/env python3
"""Build a registered Lean project at its pinned commit and check the axioms of its main theorems.

  python3 external-checks/check.py --matrix [NAMES]   print the GitHub Actions matrix (all checks, or the comma-separated NAMES)
  python3 external-checks/check.py --run NAME         fetch, build and axiom-check one entry of external-checks/external.json
  python3 external-checks/check.py --axioms NAME DIR  axiom-check an already built checkout of NAME in DIR (no fetch, no build)

An entry either names a folder of this repository (`path`) or a public repository (`repo`, `commit`, optional `dir`). `build` lists Lake targets (empty: the default targets). `imports` and `theorems` drive the axiom check; every axiom must be in `permitted` (default: propext, Classical.choice, Quot.sound). The check fails on a missing theorem, on any other axiom (including sorryAx), and on a failed build.

A project that publishes one self-contained file instead of buildable modules names it in `standalone` (a path inside the project): the Lake build step is skipped unless `build_first` is true (for a file that imports the project's own modules), and the file is compiled in the project's own environment (its toolchain and pinned Mathlib) with the `#print axioms` lines appended, so `imports` is not used. `replace`, a list of [old, new] pairs each occurring exactly once in that file, plants a defect, and `expect_fail: true` turns the entry into a planted-defect control: it passes only if the patched file fails to compile or fails the axiom check.
"""
import json
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
STANDARD = ["propext", "Classical.choice", "Quot.sound"]


def registry():
    return json.loads((ROOT / "external-checks" / "external.json").read_text())["checks"]


def entry(name):
    for e in registry():
        if e["name"] == name:
            return e
    sys.exit(f"no check named {name!r} in external-checks/external.json")


def sh(cmd, cwd):
    print("+", " ".join(cmd), f"(in {cwd})", flush=True)
    subprocess.run(cmd, cwd=cwd, check=True)


def fetch(e):
    if "path" in e:
        return ROOT / e["path"]
    work = ROOT / "work" / e["name"]
    if not (work / ".git").exists():
        work.mkdir(parents=True, exist_ok=True)
        sh(["git", "init", "-q"], work)
        sh(["git", "remote", "add", "origin", f"https://github.com/{e['repo']}.git"], work)
        if e.get("dir"):
            sh(["git", "sparse-checkout", "set", "--no-cone", f"/{e['dir']}/"], work)
    sh(["git", "fetch", "-q", "--depth", "1", "origin", e["commit"]], work)
    sh(["git", "checkout", "-q", "--detach", "FETCH_HEAD"], work)
    return work / e["dir"] if e.get("dir") else work


def probe_source(e, project):
    if not e.get("standalone"):
        return "".join(f"import {m}\n" for m in e["imports"])
    src = (project / e["standalone"]).read_text()
    for old, new in e.get("replace", []):
        if src.count(old) != 1:
            sys.exit(f"replace pattern occurs {src.count(old)} times, not once: {old[:80]!r}")
        src = src.replace(old, new)
    return src


def axioms(e, project):
    if not e.get("theorems"):
        print("no theorems listed; axiom check skipped")
        return True
    permitted = set(e.get("permitted", STANDARD))
    probe = project / "ArmchairAxiomCheck.lean"
    probe.write_text(probe_source(e, project) + "\n" + "".join(f"#print axioms {t}\n" for t in e["theorems"]))
    try:
        r = subprocess.run(["lake", "env", "lean", probe.name], cwd=project, capture_output=True, text=True)
    finally:
        probe.unlink()
    out = r.stdout + r.stderr
    print(out)
    ok = r.returncode == 0
    for t in e["theorems"]:
        m = re.search(rf"'{re.escape(t)}' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", out)
        if not m:
            print(f"FAIL {t}: no axiom report")
            ok = False
            continue
        used = {a.strip() for a in (m.group(2) or "").split(",") if a.strip()}
        bad = used - permitted
        print(("FAIL" if bad else "OK  "), t, sorted(used), ("non-permitted: " + ", ".join(sorted(bad))) if bad else "")
        ok &= not bad
    return ok


def run(name):
    e = entry(name)
    project = fetch(e)
    sh(["lake", "exe", "cache", "get"], project)
    if not e.get("standalone") or e.get("build_first"):
        sh(["lake", "build", *e.get("build", [])], project)
    ok = axioms(e, project)
    if e.get("expect_fail"):
        if ok:
            print(f"FAIL {name}: the planted defect was accepted")
            sys.exit(1)
        print(f"PASS {name}: the planted defect was rejected, as it should be")
        return
    if not ok:
        sys.exit(1)
    print(f"PASS {name}")


def main(argv):
    if argv[:1] == ["--matrix"]:
        names = [n for n in (argv[1] if len(argv) > 1 else "").split(",") if n.strip()]
        sel = [e["name"] for e in registry() if not names or e["name"] in names]
        print("matrix=" + json.dumps(sel))
    elif argv[:1] == ["--run"] and len(argv) == 2:
        run(argv[1])
    elif argv[:1] == ["--axioms"] and len(argv) == 3:
        sys.exit(0 if axioms(entry(argv[1]), Path(argv[2]).resolve()) else 1)
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
