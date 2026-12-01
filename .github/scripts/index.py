#!/usr/bin/env python3
"""Write the problem table in README.md from every results/*/problem.toml (the single source of each folder's status).

  python3 .github/scripts/index.py          rewrite the table between the markers
  python3 .github/scripts/index.py --check  exit 1 if README.md is out of date (CI runs this)
"""
import sys
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
START, END = "<!-- problems:start -->", "<!-- problems:end -->"


def table():
    rows = ["| Problem | Source | Status | Lean | What this folder establishes |", "|---|---|---|---|---|"]
    for f in sorted(ROOT.glob("results/*/problem.toml"), key=lambda p: (p.parent.name.rstrip("0123456789"), int("".join(c for c in p.parent.name if c.isdigit()) or 0))):
        d = tomllib.loads(f.read_text())
        rel = f.parent.relative_to(ROOT).as_posix()
        est = " ".join(str(d.get("established", "")).split()).replace("|", "\\|")
        rows.append(f"| [{d.get('title', rel)}]({rel}/) | {d.get('source', '')} | {d.get('status', '')} | {d.get('lean', '')} | {est} |")
    return "\n".join(rows)


def main(argv):
    readme = ROOT / "README.md"
    s = readme.read_text()
    i, j = s.index(START) + len(START), s.index(END)
    new = s[:i] + "\n" + table() + "\n" + s[j:]
    if "--check" in argv:
        if new != s:
            print("README.md problem table is out of date: run python3 .github/scripts/index.py")
            return 1
        print("README.md problem table is current")
        return 0
    readme.write_text(new)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
