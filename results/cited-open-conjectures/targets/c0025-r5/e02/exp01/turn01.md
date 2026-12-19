```python
from math import prod
from pathlib import Path
from shutil import which
import subprocess
import sys

G = 2**24 * prod(2**d - 1 for d in (2, 6, 8, 12))
H = 2**16 * prod(2**d - 1 for d in (2, 4, 6, 8))
assert divmod(G, H) == (69888, 0)
print("F4(2) order, Sp8(2) order, index:", G, H, G // H, flush=True)

program = r'''
if LoadPackage("ctbllib") = fail then
  Print("CTblLib unavailable\n"); QUIT_GAP(1);
fi;
cert := function(h,g,f)
  local miss,sizes,names,d;
  if f = fail then Print("No stored fusion for ",Identifier(h)," -> ",Identifier(g),"\n"); return fail; fi;
  if OrdersClassRepresentatives(g){f} <> OrdersClassRepresentatives(h) then Error("order mismatch"); fi;
  miss := Difference([1..NrConjugacyClasses(g)],Set(f));
  sizes := SizesConjugacyClasses(g);
  names := ClassNames(g);
  d := Sum(sizes{miss});
  Print(Identifier(h)," -> ",Identifier(g),"; index=",Size(g)/Size(h),
        "; missing (label,size)=",List(miss,i->[names[i],sizes[i]]),
        "; D=",d,"; delta=",d/Size(g),"; signed margin=",325*d-89*Size(g),"\n");
  return d;
end;;
g := CharacterTable("F4(2)");; h := CharacterTable("S8(2)");;
if g <> fail and h <> fail then
  f := GetFusionMap(h,g);;
  if f <> fail then
    if Size(g)/Size(h) <> 69888 or not IsSubset(Difference([1..NrConjugacyClasses(g)],Set(f)),Positions(OrdersClassRepresentatives(g),13)) then Error("F4 check"); fi;
    d := cert(h,g,f);;
  else
    Print("No stored S8(2) fusion; F4 maximal tables: ",Maxes(g),"\n");
  fi;
fi;
t := CharacterTable("2F4(2)'");;
if t <> fail then
  for s in Set(Concatenation(Maxes(t),NamesOfFusionSources(t))) do
    u := CharacterTable(s);;
    if u <> fail and Size(t)=2925*Size(u) then
      d := cert(u,t,GetFusionMap(u,t));;
      if d <> fail and d <> 4921344 then Error("Tits control failed"); fi;
    fi;
  od;
fi;
QUIT_GAP(0);
'''
gap = which("gap")
sage = which("sage")
if gap or sage:
    run = subprocess.run([gap, "-q", "-b"] if gap else [sage, "-gap", "-q", "-b"],
                         input=program, text=True, capture_output=True, timeout=220)
    print(run.stdout, run.stderr, "exit:", run.returncode)
else:
    print("No GAP or Sage executable on PATH.")

roots = [Path.cwd(), Path(sys.prefix) / "share", Path("/usr/share"), Path("/usr/local/share")]
for root in dict.fromkeys(roots):
    if root.is_dir():
        for pattern in ("gap*/pkg/[cC][tT]*", "[cC][tT][bB][lL]*", "gap*/lib/init.g", "gap*/tbl/ctprimar.tbl", "*ctbllib*.deb"):
            for p in root.glob(pattern):
                print("Local GAP data:", p)
```
