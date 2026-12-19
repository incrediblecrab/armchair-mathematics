```python
from pathlib import Path
from shutil import which
from subprocess import run
from importlib.util import find_spec

q = 4
H = q**6 * (q**6 - 1) * (q**2 - 1)
G = 1782 * H
print("G2(4) order, Suz order, threshold D:", H, G, divmod(89*G, 325))

gap = which("gap")
if gap:
    script = r'''
if LoadPackage("ctbllib") = fail then Error("no CTblLib"); fi;
s := CharacterTable("Suz");; h := CharacterTable("G2(4)");;
f := GetFusionMap(h,s);;
if f = fail then Error("no stored G2(4) -> Suz fusion"); fi;
a := SizesConjugacyClasses(s);; b := SizesConjugacyClasses(h);;
p := List([1..Length(a)],i->Size(s)*Sum(b{Positions(f,i)})/(a[i]*Size(h)));;
if not ForAll(p,x->IsInt(x) and x>=0) or p[1]<>1782
   or Sum(a)<>Size(s) or a*p<>Size(s)
   or Sum([1..Length(a)],i->a[i]*p[i]^2)<>3*Size(s)
then Error("degree, class mass, or rank check failed"); fi;
z := Positions(p,0);; d := Sum(a{z});;
Print("degree, first moment numerator, rank: ",p[1]," ",a*p," ",3,"\n");
Print("permutation character: ",p,"\n");
Print("zero classes and sizes: ",List(z,i->[ClassNames(s)[i],a[i]]),"\n");
Print("D, delta, comparison: ",d," ",d/Size(s)," ",325*d-89*Size(s),"\n");
QUIT;
'''
    r = run([gap, "-q", "-b", "-T"], input=script, text=True,
            capture_output=True, timeout=100)
    print(r.stdout, r.stderr)
else:
    print("GAP not on PATH")

print("Other offline group tools:", {k: which(k) for k in ("sage","magma","g++")})
print("Python group packages:", {k: find_spec(k) is not None
                                 for k in ("sage","libgap","gappy","mmgroup")})
for root in (Path.cwd(), Path("/usr/share/gap"), Path("/usr/local/share/gap"),
             Path("/opt/homebrew/share/gap"), Path("/usr/share/sagemath")):
    if root.is_dir():
        for pat in ("ctospora.tbl*", "ctomaxi*.tbl*", "ctbllib*", "SuzG1-p1782*"):
            for p in root.rglob(pat):
                print("Offline data:", p)
```
