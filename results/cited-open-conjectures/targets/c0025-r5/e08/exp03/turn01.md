```python
from pathlib import Path
from shutil import which
from importlib.util import find_spec
from ctypes.util import find_library
import subprocess

gap = which("gap") or which("gap.sh")
sage = which("sage")
program = r'''
if LoadPackage("ctbllib") = fail then Error("CTblLib unavailable"); fi;
g := CharacterTable("Ru");;
hs := List(Maxes(g), CharacterTable);;
h := First(hs, t -> Size(g) = 4060 * Size(t));;
if h = fail then Error("no full stabilizer of index 4060"); fi;
f := GetFusionMap(h,g);;
if f = fail then Error("no stored fusion"); fi;
c := SizesCentralizers(g);; b := SizesCentralizers(h);;
p := List([1..Length(c)], i -> c[i]*Sum(Filtered([1..Length(f)], j -> f[j]=i), j -> 1/b[j]));;
irr := Irr(g);;
m := List(irr, x -> ScalarProduct(g,x,p));;
k := Filtered([1..Length(m)], i -> m[i]<>0);;
if p <> Sum(k, i -> m[i]*ValuesOfClassFunction(irr[i])) then Error("decomposition mismatch"); fi;
z := Filtered([1..Length(c)], i -> p[i]=0);;
d := Sum(z, i -> Size(g)/c[i]);;
Print("tables/orders: ",[Identifier(g),Size(g),Identifier(h),Size(h)],"\n");
Print("fusion: ",f,"\nfixed counts: ",p,"\n");
Print("constituents [position,degree,multiplicity]: ",List(k,i->[i,irr[i][1],m[i]]),"\n");
Print("rank: ",ScalarProduct(g,p,p),"\n");
Print("zero classes [label,centralizer,size]:\n");
for i in z do Print(ClassNames(g)[i]," ",c[i]," ",Size(g)/c[i],"\n"); od;
Print("D, delta, signed difference: ",[d,d/Size(g),325*d-89*Size(g)],"\n");
QUIT;
'''
if gap or sage:
    cmd = [gap, "-q", "-b"] if gap else [sage, "-gap", "-q", "-b"]
    r = subprocess.run(cmd, input=program, text=True, capture_output=True, timeout=180)
    print(r.stdout, r.stderr)
else:
    print("GAP/Sage executable unavailable; libgap:", find_library("gap"))
    print("Python backends:", {s: bool(find_spec(s)) for s in ("sage","libgap","gappy","juliacall")})
    roots = [Path.cwd(), Path("/usr/share/gap"), Path("/usr/local/share/gap"),
             Path("/opt/homebrew/share/gap"), Path("/usr/share/sagemath"),
             Path("/usr/local/gap"), Path("/opt/gap")]
    patterns = ("**/ctbllib*", "**/ctospora.tbl*", "**/ctoext*.tbl*",
                "**/RuG1*", "**/primgrp*", "**/atlasrep*")
    for root in roots:
        if root.is_dir():
            hits = sorted({str(p) for pat in patterns for p in root.glob(pat)})
            print("Local group data:", root, hits[:60])
```
