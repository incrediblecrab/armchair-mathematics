#!/usr/bin/env python3
"""Write the problem table in README.md from every results/*/problem.toml (the single source of each folder's question and current insight).

  python3 .github/scripts/index.py          rewrite the table between the markers
  python3 .github/scripts/index.py --check  exit 1 if README.md is out of date (CI runs this)
"""
import sys
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
START, END = "<!-- problems:start -->", "<!-- problems:end -->"


def table():
    rows = ["| Problem | Base problem | Current insight |", "|---|---|---|"]
    def key(f):
        name = f.parent.name
        num = "".join(c for c in name if c.isdigit())
        return (not name.startswith("erdos-"), name.rstrip("0123456789"), int(num or 0))
    for f in sorted(ROOT.glob("results/*/problem.toml"), key=key):
        d = tomllib.loads(f.read_text())
        rel = f.parent.relative_to(ROOT).as_posix()
        name = f.parent.name
        label = f"Erdős #{name.removeprefix('erdos-')}: " if name.startswith("erdos-") else ""
        cell = lambda k: " ".join(str(d.get(k, "")).split()).replace("|", "\\|")
        rows.append(f"| {label}[{d.get('title', rel)}]({rel}/) | {cell('question')} | {cell('insight')} |")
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
