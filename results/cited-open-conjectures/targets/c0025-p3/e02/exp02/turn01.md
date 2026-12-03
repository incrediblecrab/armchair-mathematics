```python
from pathlib import Path
from importlib.util import find_spec
import shutil
import subprocess
import sys

gap = shutil.which("gap") or shutil.which("gap.sh")
print("GAP:", gap)
if gap:
    program = r'''
if LoadPackage("ctbllib") = fail then
  Print("CTblLib unavailable\n");
  QUIT_GAP(1);
fi;
SizeScreen([250, 80]);;
g := CharacterTable("Co1");;
s := SizesConjugacyClasses(g);;
n := Size(g);;
if Sum(s) <> n then Error("ambient class sizes"); fi;
Print("|Co1|=", n, " columns=", Length(s), "\n");
for idx in [98280,8386560,8292375] do
  names := Filtered(Maxes(g), x -> Size(CharacterTable(x))*idx = n);
  if Length(names) <> 1 then Error("stabilizer identification: ", names); fi;
  h := CharacterTable(names[1]);
  f := GetFusionMap(h,g);
  if f = fail then Error("missing stored fusion: ", names[1]); fi;
  if Length(f) <> NrConjugacyClasses(h) or
     OrdersClassRepresentatives(g){f} <> OrdersClassRepresentatives(h) then
    Error("invalid fusion columns");
  fi;
  z := Difference([1..Length(s)],Set(f));
  d := Sum(s{z});
  Print(Identifier(h), " index=",idx, " D=",d," delta=",d/n,
        " margin=",325*d-89*n," missed=",z,"\n");
od;
QUIT_GAP(0);
'''
    r = subprocess.run([gap, "-q", "-b"], input=program, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=100)
    print(r.stdout)
else:
    for m in ("sage", "libgap", "gappy", "mmgroup", "cypari2", "numba"):
        print(m, bool(find_spec(m)))
    for base in (Path.cwd(), Path(sys.prefix) / "share", Path("/usr/share"),
                 Path("/usr/local/share"), Path("/opt/homebrew/share")):
        if base.is_dir():
            for pattern in ("*ctbllib*", "gap*", "sage*/gap*", "*Co1*", "*co1*"):
                for p in base.glob(pattern):
                    print("possible local table resource:", p)
```
