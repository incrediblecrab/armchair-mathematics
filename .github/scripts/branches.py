#!/usr/bin/env python3
"""Write the "In progress" table in README.md: one row per problem branch not yet merged into main, read from that branch's results/<branch>/problem.toml.

  python3 .github/scripts/branches.py      fetches the branches, rewrites the table between the markers

A problem lives on its own branch, named after its folder, until it is finished with a Lean proof that builds on that branch; then it merges into main and appears in the table above instead. Run by hand when a branch changes; CI does not check this table.
"""
import subprocess
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
START, END = "<!-- branches:start -->", "<!-- branches:end -->"
REPO = "https://github.com/incrediblecrab/armchair-mathematics"
STATUS = {"disproved": "disproved (Lean)", "answered": "answered (Lean)", "known": "already known (credited)", "counterexample-lean-pending": "Lean pending", "open": "open"}


def git(*a):
    return subprocess.run(["git", "-C", str(ROOT), *a], capture_output=True, text=True, check=True).stdout


def rows():
    git("fetch", "-q", "origin")
    on_main = {p.parent.name for p in ROOT.glob("results/*/problem.toml")}
    out = []
    for ref in git("for-each-ref", "--format=%(refname:short)", "refs/remotes/origin").split():
        b = ref.removeprefix("origin/")
        if b in ("main", "HEAD") or b in on_main:
            continue
        try:
            d = tomllib.loads(git("show", f"{ref}:results/{b}/problem.toml"))
        except subprocess.CalledProcessError:
            continue
        cell = lambda k: " ".join(str(d.get(k, "")).split()).replace("|", "\\|")
        status = STATUS.get(d.get("status", ""), d.get("status", "")) or "experiment, running"
        lean = {"full": "full", "partial": "partial"}.get(d.get("lean", ""), "none")
        rank = {"disproved": 0, "answered": 0, "counterexample-lean-pending": 1, "open": 2, "known": 3}.get(d.get("status", ""), 2)
        out.append(((rank, b), f"| [{d.get('title', b)}]({REPO}/tree/{b}/results/{b}) | {status} | {lean} | {cell('insight')} |"))
    return [r for _, r in sorted(out)]


def main():
    readme = ROOT / "README.md"
    s = readme.read_text()
    table = "\n".join(["| Problem (its branch) | Status | Lean | Current insight |", "|---|---|---|---|"] + rows())
    block = f"{START}\n{table}\n{END}"
    if START in s:
        i, j = s.index(START), s.index(END) + len(END)
        s = s[:i] + block + s[j:]
    else:
        anchor = "<!-- problems:end -->"
        intro = "\n\n## In progress\n\nEach of these problems is on its own branch, named after its folder. It moves into the table above when it is finished with a Lean proof that builds on its branch; a problem that never gets one stays here. Statuses are each branch's own, as of the last refresh.\n\n"
        k = s.index(anchor) + len(anchor)
        s = s[:k] + intro + block + s[k:]
    readme.write_text(s)
    print(len(table.splitlines()) - 2, "branches listed")


if __name__ == "__main__":
    main()
