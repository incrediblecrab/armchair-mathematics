```python
from pathlib import Path
from shutil import which
from subprocess import run
from importlib.util import find_spec
from ctypes.util import find_library
import sys

query = r'''
if LoadPackage("ctbllib") = fail then
  Print("CTblLib unavailable\n"); QUIT_GAP(1);
fi;
for nm in ["Ly", "Th"] do
  t := CharacterTable(nm);;
  if t = fail then Error("missing ordinary table ", nm); fi;
  labels := ClassNames(t);;
  orders := OrdersClassRepresentatives(t);;
  c := SizesCentralizers(t);;
  s := SizesConjugacyClasses(t);;
  n := Size(t);;
  inv := Positions(orders, 2);;
  if Length(inv) <> 1 then Error("not one involution class in ", nm); fi;
  if Sum(s) <> n or not ForAll([1..Length(c)], i -> s[i]*c[i] = n)
    then Error("class equation failed for ", nm); fi;
  odd := Filtered([1..Length(c)], i -> c[i] mod 2 = 1);;
  d := Sum(odd, i -> 1/c[i]);;
  count := Sum(s{odd});;
  if count <> n*d then Error("derangement count mismatch"); fi;
  Print(nm, " order=", n, " classes=", Length(c), " involution=",
        labels[inv[1]], " degree=", s[inv[1]], "\n");
  for i in odd do Print(labels[i], " ", c[i], "\n"); od;
  Print("derangements=", count, " delta=", d, " delta-target=", d-89/325, "\n");
od;
Print("DONE\n");
QUIT_GAP(0);
'''

gap = which("gap")
sage = which("sage")
cmd = [gap, "-q", "-b", "-T"] if gap else (
    [sage, "-gap", "-q", "-b", "-T"] if sage else None
)
if cmd:
    p = run(cmd, input=query, capture_output=True, text=True, timeout=100)
    print(p.stdout, end="")
    if p.stderr:
        print(p.stderr)
    if p.returncode == 0 and "DONE" in p.stdout.splitlines():
        sys.exit(0)

print("Local GAP interfaces:", {k: find_spec(k) is not None
                                for k in ("sage", "libgap", "gappy")})
print("libgap:", find_library("gap"))
roots = {Path.cwd(), Path(sys.prefix), Path("/usr"), Path("/usr/local"),
         Path("/opt/homebrew")}
for root in sorted(roots):
    for pattern in ("ctbllib*", "share/gap/pkg/[Cc][Tt][Bb][Ll]*",
                    "lib/gap/pkg/[Cc][Tt][Bb][Ll]*", "ctospora.tbl*"):
        for path in sorted(root.glob(pattern)):
            print("Local table source:", path)
```
