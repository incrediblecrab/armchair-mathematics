```python
from pathlib import Path
from importlib.util import find_spec
from shutil import which
import subprocess

gap = which("gap") or which("gap.sh")
print("GAP:", gap, flush=True)
if gap:
    program = r'''
if LoadPackage("ctbllib") = fail then
    Print("CTblLib unavailable\n"); QUIT_GAP(1);
fi;
g := CharacterTable("Fi24'");;
a := CharacterTable("Fi24'.2");;
if a = fail then a := CharacterTable("Fi24"); fi;
if g = fail or a = fail then Print("Missing Fischer table\n"); QUIT_GAP(1); fi;
f := GetFusionMap(g,a);;
if f = fail then Print("Missing simple-to-full fusion\n"); QUIT_GAP(1); fi;
sz := SizesConjugacyClasses(g);;
n := Size(g);;
if Sum(sz) <> n or Size(a) <> 2*n then Error("group orders"); fi;
rs := List([57477,249458], d -> Set(List(Filtered(Irr(a), x -> x[1]=d),
                                        x -> List(f,i -> x[i]))));;
Print("distinct restrictions by degree: ", List(rs,Length), "\n");
pis := [];;
for u in rs[1] do for v in rs[2] do
    p := List([1..Length(f)], i -> 1+u[i]+v[i]);;
    if ForAll(p, x -> IsInt(x) and x >= 0) and
       Sum([1..Length(f)], i -> sz[i]*p[i]) = n and
       Sum([1..Length(f)], i -> sz[i]*p[i]^2) = 3*n then
        AddSet(pis,p);
    fi;
od; od;
Print("candidate count: ",Length(pis),"\n");
for p in pis do
    z := Filtered([1..Length(f)],i -> p[i]=0);;
    d := Sum(sz{z});;
    Print("zero classes: ",ClassNames(g){z},"\n");
    Print("centralizers: ",SizesCentralizers(g){z},"\n");
    Print("D=",d," |G|=",n," delta=",d/n," 325D-89|G|=",325*d-89*n,"\n");
od;
QUIT;
'''
    result = subprocess.run([gap, "-q", "-b", "-T"], input=program,
                            text=True, capture_output=True, timeout=220)
    print(result.stdout, result.stderr, "exit:", result.returncode)
else:
    print("Other algebra tools:", {s: which(s) for s in ("sage", "magma", "julia")})
    print("Python backends:", {s: find_spec(s) is not None
                               for s in ("libgap", "sage", "gappy", "mmgroup")})
    roots = [Path(p) for p in ("/usr/share/gap/pkg", "/usr/local/share/gap/pkg",
                               "/opt/homebrew/share/gap/pkg", "/var/cache/apt/archives")]
    for root in roots:
        if root.is_dir():
            print(root, [p.name for p in root.iterdir()
                         if any(k in p.name.lower() for k in ("ctbl", "atlasrep", "gap"))])
    keys = ("fi24", "f24", "fischer", "ctbl", "atlasrep", "ctofisc", "ctospor", "306936")
    print("Workspace data:", [str(p) for p in Path(".").rglob("*")
                              if any(k in p.name.lower() for k in keys)][:60])
```
