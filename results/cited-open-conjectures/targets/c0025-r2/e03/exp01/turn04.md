```python
from fractions import Fraction as F
from pathlib import Path
from shutil import which
import subprocess
import sys

N, H = 8292375, 501397585920
G = N*H
D = 2340281638782500864

# A short exclusion certificate from just four projection classes in M24.
# Each row gives the projection, its rational-class size, and the histogram
# of fixed frames among its 2048 signed lifts from the two lattice counts.
rows = [
    ("1.2.7.14", 34974720, {2:1024, 6:1024}),
    ("1.3.5.15", 32643072, {2:1024, 6:1024}),
    ("3.21",     23316480, {2:2048}),
    ("12.12",    20401920, {3:2048}),
]
bound = F(0)
for shape, mass, hist in rows:
    assert sum(hist.values()) == 2048
    contribution = mass * sum(n*F(k-1,k) for k,n in hist.items()) / H
    print(shape, "stabilizer mass", F(2048*mass,H),
          "contribution to delta", contribution)
    bound += contribution
assert bound == F(181,630) and F(89,325) < bound <= F(D,G)
print("four-stratum lower bound:", bound, "excess:", bound-F(89,325), flush=True)

# Try public math-package installation layouts not covered by the PATH check,
# specifically to recover ATLAS names and sizes for the zero classes.
roots = [Path(sys.prefix), Path("/usr"), Path("/usr/local"), Path("/opt/homebrew")]
roots += [p for pattern in ("gap*", "sage*", "SageMath*")
          for p in Path("/opt").glob(pattern) if p.is_dir()]
gapcmd = next((str(p) for r in roots for p in
               (r/"bin/gap", r/"local/bin/gap", r/"gap", r/"lib/gap/bin/gap.sh")
               if p.is_file() and __import__("os").access(p, __import__("os").X_OK)), None)
cmd = ([gapcmd or which("gap")] if gapcmd or which("gap") else
       [which("sage"), "--gap"] if which("sage") else None)
if cmd:
    src = r'''
SizeScreen([240,40]);;
fcheck := function()
  local t,h,f,i,s,c,z,cs,m;
  if LoadPackage("ctbllib") = fail then return "no ctbllib"; fi;
  t := CharacterTable("Co1");
  for m in Maxes(t) do
    h := CharacterTable(m);
    if h <> fail and Size(h)*8292375 = Size(t) then
      f := GetFusionMap(h,t);
      if f = fail then return "no stored fusion"; fi;
      s := SizesConjugacyClasses(t); c := SizesCentralizers(t);
      cs := ClassNames(t); z := Difference([1..Length(s)],Set(f));
      if Sum(s{z}) <> 2340281638782500864 then Error("count disagrees"); fi;
      Print("actual fusion from ",Identifier(h)," to ",Identifier(t),"\n");
      for i in z do Print(cs[i]," ",c[i]," ",s[i],"\n"); od;
      return "zero-class list complete";
    fi;
  od;
  return "frame stabilizer not found";
end;;
Print(fcheck(),"\n");
QUIT;
'''
    r = subprocess.run(cmd+["-q","-b","-T"],input=src,text=True,
                       capture_output=True,timeout=120)
    print(r.stdout, r.stderr, flush=True)
else:
    layouts = ("share/gap/pkg", "lib/gap/pkg", "local/share/gap/pkg", "pkg",
               "share/sagemath/gap/pkg", "opt/gap/share/gap/pkg")
    tables = sorted({str(p) for r in roots for d in layouts
                     for pat in ("[Cc][Tt][Bb][Ll][Ll][Ii][Bb]*", "ctbl*")
                     for p in (r/d).glob(pat)})
    debs = sorted(str(p) for p in Path("/var/cache/apt/archives").glob(
        "gap-character-tables*.deb"))
    print("CTblLib installations or cached data packages:", tables+debs)
    print("No executable GAP or Sage found; no ATLAS labels inferred.")
```
