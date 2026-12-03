```python
from pathlib import Path
from importlib.util import find_spec
from shutil import which
import subprocess
import sys

gap = which("gap")
sage = which("sage")
program = r'''
SizeScreen([4096,100]);;
if LoadPackage("ctbllib") = fail then
  Print("CTblLib unavailable\n");
else
  Print("GAP ", GAPInfo.Version, "; CTblLib ", PackageInfo("ctbllib")[1].Version, "\n");
  test := function(gn, hn, degree)
    local g,h,f,z,s,t,d,hit,fix,i;
    g := CharacterTable(gn);
    if g = fail then Print("Missing G: ",gn,"\n"); return; fi;
    h := CharacterTable(hn);
    if h = fail then Print("Missing H: ",hn,"; Maxes: ",Maxes(g),"\n"); return; fi;
    if Size(g) <> degree*Size(h) then Error("wrong subgroup index"); fi;
    f := GetFusionMap(h,g);
    if f = fail then Print("Missing stored fusion: ",hn," -> ",gn,"; Maxes: ",Maxes(g),"\n"); return; fi;
    s := SizesConjugacyClasses(g);
    t := SizesConjugacyClasses(h);
    if Sum(s) <> Size(g) or Sum(t) <> Size(h) or Length(f) <> Length(t) then Error("table size mismatch"); fi;
    hit := List(s,x->0);
    for i in [1..Length(t)] do hit[f[i]] := hit[f[i]]+t[i]; od;
    fix := List([1..Length(s)],i->degree*hit[i]/s[i]);
    if not ForAll(fix,IsInt) or fix[1] <> degree or Sum([1..Length(s)],i->s[i]*fix[i]) <> Size(g) then Error("invalid fixed-point counts"); fi;
    z := Difference([1..Length(s)],Set(f));
    if z <> Positions(fix,0) then Error("inconsistent zero set"); fi;
    d := Sum(s{z});
    Print(Identifier(g),"/",Identifier(h)," degree=",degree,"\nomitted=",ClassNames(g){z},
          "\nD=",d," |G|=",Size(g)," delta=",d/Size(g)," 325D-89|G|=",325*d-89*Size(g),"\n");
  end;;
  test("Fi22","2.U6(2)",3510);
  test("Fi23","2.Fi22",31671);
  test("Fi24'","Fi23",306936);
fi;
QUIT;
'''
if gap or sage:
    p = subprocess.run(([gap] if gap else [sage, "-gap"]) + ["-q", "-b"],
                       input=program, text=True, capture_output=True, timeout=220)
    print(p.stdout, p.stderr, sep="\n")
else:
    print("No GAP or Sage executable on PATH.")

print("Python interfaces/data packages:",
      {m: find_spec(m) is not None for m in ("sage", "libgap", "gappy", "mmgroup", "ctbllib")})
roots = {Path.cwd(), Path(sys.prefix), Path("/usr"), Path("/usr/local"), Path("/opt/homebrew")}
for root in sorted(roots):
    for pat in ("share/gap", "share/gap/pkg/ctbl*", "share/sagemath/gap",
                "lib/gap", "lib/libgap*", "opt/gap", "gap*/pkg/ctbl*",
                "ctbllib*", "ctblfisc*", "*Fi22*", "*Fi23*", "*Fi24*"):
        for path in sorted(root.glob(pat)):
            print("Local data candidate:", path)
```
