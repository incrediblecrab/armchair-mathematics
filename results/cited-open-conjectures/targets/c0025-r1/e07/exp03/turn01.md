```python
from pathlib import Path
from shutil import which
from importlib.util import find_spec
from fractions import Fraction
import subprocess
import sys

gap_code = r'''
if LoadPackage("ctbllib") = fail then
  Print("CTblLib unavailable\n");
else
  g := CharacterTable("Co1");; h := CharacterTable("Co3");;
  f := GetFusionMap(h,g);;
  if f = fail then
    Print("No stored fusion\n");
  else
    c := SizesCentralizers(g);; ch := SizesCentralizers(h);;
    fixed := List(c, x -> 0);;
    for j in [1..Length(f)] do
      fixed[f[j]] := fixed[f[j]] + c[f[j]]/ch[j];
    od;
    if fixed[1] <> 8386560 or not ForAll(fixed, IsInt)
       or Sum([1..Length(c)], i -> fixed[i]/c[i]) <> 1 then
      Error("Invalid fixed-coset counts");
    fi;
    m := Filtered([1..Length(c)], i -> fixed[i]=0);;
    d := Sum(m,i->1/c[i]);;
    Print("MISSED ",List(m,i->[ClassNames(g)[i],c[i]]),"\n");
    Print("ORDER 23 ",List(Filtered([1..Length(c)],
      i->OrdersClassRepresentatives(g)[i]=23),
      i->[ClassNames(g)[i],fixed[i]]),"\n");
    Print("DELTA ",d," GAP ",d-89/325," COUNT ",Size(g)*d,"\n");
  fi;
fi;
QUIT;
'''
if which("gap"):
    r = subprocess.run([which("gap"), "-q", "-b"], input=gap_code,
                       text=True, capture_output=True, timeout=100)
    print(r.stdout, r.stderr)
else:
    print("No GAP executable on PATH.")

print("Other computational resources:",
      {p: bool(find_spec(p)) for p in
       ("sage", "libgap", "gappy", "mmgroup", "pynauty", "igraph", "numba")})
roots = [Path(p) for p in ("/usr/share/gap", "/usr/local/share/gap",
         "/opt/homebrew/share/gap", "/usr/share/sagemath",
         sys.prefix + "/share/gap")]
for root in set(roots):
    if root.is_dir():
        print("Installed GAP table directories:", list(root.glob("pkg/*[Tt]bl*")))
print("Order-23 fixed-point check: degree mod 23 =", 8386560 % 23,
      "; ord_23(2) =", next(i for i in range(1,23) if pow(2,i,23)==1))
```
