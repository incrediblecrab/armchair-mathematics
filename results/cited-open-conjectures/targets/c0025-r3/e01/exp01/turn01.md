```python
from pathlib import Path
from shutil import which
from importlib.util import find_spec
import subprocess
import sys

gap = which("gap")
sage = which("sage")
if gap or sage:
    program = r'''
if LoadPackage("ctbllib") = fail then
    Print("CTblLib unavailable\n");
else
    for name in ["Ly", "Th"] do
        t := CharacterTable(name);;
        c := SizesCentralizers(t);;
        s := SizesConjugacyClasses(t);;
        o := OrdersClassRepresentatives(t);;
        labels := ClassNames(t);;
        inv := Positions(o, 2);;
        if Length(inv) <> 1 or Sum(s) <> Size(t) then
            Error("unexpected involution classes or class sizes");
        fi;
        odd := Filtered([1..Length(c)], i -> IsOddInt(c[i]));;
        count := Sum(odd, i -> s[i]);;
        d := Sum(odd, i -> 1/c[i]);;
        if d <> count/Size(t) then Error("class sums disagree"); fi;
        Print(name, " order=", Size(t), " degree=", s[inv[1]], "\n");
        Print("derangement classes [label, centralizer order]: ",
              List(odd, i -> [labels[i], c[i]]), "\n");
        Print("count=", count, " delta=", d, " delta-89/325=", d-89/325, "\n");
    od;
fi;
QUIT;
'''
    cmd = [gap] if gap else [sage, "-gap"]
    r = subprocess.run(cmd + ["-q", "-b"], input=program, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=160)
    print(r.stdout, end="")
else:
    print("No GAP or Sage executable")
    print("Python interfaces:", [m for m in ("libgap", "gappy", "sage")
                                 if find_spec(m) is not None])
    candidates = []
    for base in (Path.cwd(), Path(sys.prefix) / "share", Path("/usr/share"),
                 Path("/usr/local/share"), Path("/opt/homebrew/share")):
        for pattern in ("ctbllib*", "gap/pkg/[Cc][Tt][Bb][Ll][Ll][Ii][Bb]*",
                        "gap*/share/gap/pkg/ctbllib*", "ctosp*.tbl*"):
            candidates.extend(base.glob(pattern))
    print("Local character-table data:", sorted({str(p) for p in candidates}))
```
