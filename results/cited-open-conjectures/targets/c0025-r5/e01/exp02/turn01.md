```python
from fractions import Fraction
from pathlib import Path
import shutil
import subprocess
import sys

gap = shutil.which("gap")
sage = shutil.which("sage")
if gap or sage:
    cmd = [gap] if gap else [sage, "--gap"]
    query = r'''
if LoadPackage("ctbllib") = fail then Error("missing CTblLib"); fi;
for name in ["Ly", "Th"] do
    t := CharacterTable(name);;
    c := SizesCentralizers(t);;
    o := OrdersClassRepresentatives(t);;
    labels := ClassNames(t);;
    for i in [1..Length(c)] do
        Print("CLASS ", name, " ", labels[i], " ", o[i], " ", c[i], "\n");
    od;
od;
QUIT;
'''
    run = subprocess.run(cmd + ["-q", "-b", "-r"], input=query, text=True,
                         capture_output=True, timeout=180)
    rows = [line.split()[1:] for line in run.stdout.splitlines()
            if line.startswith("CLASS ")]
    for name in ("Ly", "Th"):
        table = [(label, int(o), int(c)) for group, label, o, c in rows
                 if group == name]
        if not table:
            print(name, "table unavailable:", (run.stderr or run.stdout)[-1500:])
            continue
        size = next(c for _, o, c in table if o == 1)
        assert all(size % c == 0 and c % o == 0 for _, o, c in table)
        assert sum(size // c for _, _, c in table) == size
        involutions = [size // c for _, o, c in table if o == 2]
        assert len(involutions) == 1 and involutions[0] > 1
        odd = [(label, c) for label, _, c in table if c % 2]
        count = sum(size // c for _, c in odd)
        delta = Fraction(count, size)
        assert delta == sum(Fraction(1, c) for _, c in odd)
        print(name, "degree", involutions[0], "odd-centralizer classes", odd)
        print("derangements", count, "group order", size, "delta", delta,
              "delta - 89/325", delta - Fraction(89, 325))
else:
    roots = [Path(p) for p in ("/usr/share/gap", "/usr/local/share/gap",
                               "/opt/homebrew/opt/gap", "/usr/local/opt/gap",
                               "/opt/sagemath/local/share/gap")]
    roots += [Path(sys.prefix) / "share/gap", Path.cwd()]
    tables = set()
    for root in set(roots):
        if root.is_dir():
            for pattern in ("**/ctosp*.tbl*", "**/ctprimar.tbl*", "**/ctbllib*/PackageInfo.g"):
                tables.update(root.glob(pattern))
    print("No GAP or Sage executable. Local character-table resources:",
          [str(p) for p in sorted(tables)])
```
