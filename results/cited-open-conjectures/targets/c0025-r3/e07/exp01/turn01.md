```python
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from shutil import which
import subprocess
import sys

v, k, lam, mu = 306936, 31671, 3510, 3240
disc = (lam - mu)**2 + 4*(k - mu)
assert isqrt(disc)**2 == disc
r, s = ((lam - mu + e*isqrt(disc)) // 2 for e in (1, -1))
m = F(-k - (v-1)*s, r-s)
print("eigenvalue/multiplicity:", (r, m), (s, v-1-m))
known = F(2, 33) + F(2, 117) + F(2, 29)
print("supplied subtotal:", known, "remaining threshold:", F(89, 325)-known)

gap = which("gap")
sage = which("sage")
cmd = [gap] if gap else ([sage, "-gap"] if sage else None)
if cmd:
    script = r'''
if LoadPackage("ctbllib") = fail then
  Print("CTblLib unavailable\n");
  QUIT;
fi;
t := CharacterTable("Fi24'");;
if t = fail then Print("Fi24' table unavailable\n"); QUIT; fi;
ir := Irr(t);; c := SizesCentralizers(t);; o := OrdersClassRepresentatives(t);;
ix := [1..Length(c)];; names := ClassNames(t);;
aa := Filtered(ix, i -> ir[i][1] = 57477);;
bb := Filtered(ix, i -> ir[i][1] = 249458);;
Print("table=",Identifier(t)," order=",Size(t)," classes=",Length(ix),
      " degree-row indices=",aa,", ",bb,"\n");
h := CharacterTable("Fi23");;
indvals := fail;;
if h <> fail then
  fus := GetFusionMap(h,t);
  if fus <> fail then
    hc := SizesCentralizers(h);
    indvals := List(ix,i -> c[i]*Sum(Filtered([1..Length(fus)],
                                  j -> fus[j]=i),j -> 1/hc[j]));
    Print("fusion gives degree ",indvals[1],"\n");
  fi;
fi;
for a in aa do
  for b in bb do
    vals := List(ix,i -> 1+ir[a][i]+ir[b][i]);
    good := ForAll(vals,x -> IsInt(x) and x >= 0);
    special := Filtered(ix,i -> o[i] in [17,23]);
    Print("rows ",[a,b]," order 17/23 values ",vals{special},
          " nonnegative integral=",good);
    if indvals <> fail then Print(" agrees with Fi23 fusion=",vals=indvals); fi;
    Print("\n");
    if good and ForAll(special,i -> vals[i]=1) and
       (indvals=fail or vals=indvals) then
      z := Filtered(ix,i -> vals[i]=0);
      big := Filtered(z,i -> GcdInt(o[i],11*13*17*23*29)>1);
      d := Sum(z,i -> 1/c[i]); sub := Sum(big,i -> 1/c[i]);
      Print("zero classes [name,order,centralizer]=",
            List(z,i -> [names[i],o[i],c[i]]),"\n");
      Print("mean=",Sum(ix,i->vals[i]/c[i]),
            " second moment=",Sum(ix,i->vals[i]^2/c[i]),"\n");
      Print("large-prime subtotal=",sub," matches log=",sub=5474/37323,
            " remaining=",d-sub," delta=",d," delta-89/325=",d-89/325,"\n");
    fi;
  od;
od;
QUIT;
'''
    p = subprocess.run(cmd + ["-q", "-b", "-T"], input=script, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=90)
    print(p.stdout, "exit:", p.returncode)
else:
    print("No GAP or Sage executable on PATH.")

from importlib.util import find_spec
print("Python interfaces:", [x for x in ("sage", "libgap", "gappy", "juliacall")
                             if find_spec(x) is not None])
roots = {Path.cwd(), Path(sys.prefix), Path("/usr"), Path("/usr/local"),
         Path("/opt"), Path("/opt/homebrew")}
patterns = ("*ctbllib*", "*CTblLib*", "*Fi24*", "*fi24*", "share/gap/pkg/ctbllib*",
            "share/gap*/pkg/ctbllib*", "gap*/pkg/ctbllib*", "gap*/bin/gap*",
            "Cellar/gap/*/bin/gap", "cache/apt/archives/gap-character-tables*.deb")
hits = {str(p) for root in roots for pat in patterns for p in root.glob(pat)}
hits.update(str(p) for p in Path("/var/cache/apt/archives").glob("gap-character-tables*.deb"))
print("local table/package leads:", sorted(hits))
```
