```python
from pathlib import Path
from shutil import which
import subprocess

gap = which("gap")
if gap:
    script = r'''
if LoadPackage("ctbllib") = fail then
  Print("CTblLib unavailable\n");
else
  for pair in [["HS","M22"],["McL","M22"],["Co2","M23"],["Co3","M23"],
               ["Fi22","2.U6(2)"],["Fi23","2.Fi22"],["Fi24'","Fi23"]] do
    g := CharacterTable(pair[1]);;
    h := CharacterTable(pair[2]);;
    if g = fail or h = fail then
      Print("Missing table: ",pair,"\n"); continue;
    fi;
    f := GetFusionMap(h,g);;
    if f = fail then
      Print("Missing stored fusion: ",pair,"; maximal tables: ",Maxes(g),"\n");
      continue;
    fi;
    s := SizesConjugacyClasses(g);;
    labels := ClassNames(g);;
    j := Difference([1..Length(s)],Set(f));;
    d := Sum(s{j});;
    hit := List(s,x->0);;
    for i in [1..Length(f)] do
      hit[f[i]] := hit[f[i]] + SizesConjugacyClasses(h)[i];
    od;
    n := Size(g)/Size(h);;
    fix := List([1..Length(s)],i->n*hit[i]/s[i]);;
    if not ForAll(fix,IsInt) or fix[1] <> n or Sum(List([1..Length(s)],i->s[i]*fix[i])) <> Size(g) then
      Error("Invalid fixed-point counts");
    fi;
    Print(pair," degree=",n," order=",Size(g)," D=",d," delta=",d/Size(g),
          " margin=",325*d-89*Size(g),"\n");
    Print("Omitted: ",List(j,i->[labels[i],s[i]]),"\n");
  od;
fi;
QUIT;
'''
    r = subprocess.run([gap, "-q", "-b"], input=script, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
    print(r.stdout)
    if r.returncode == 0 and r.stdout.count(" margin=") == 7:
        raise SystemExit

import importlib.util
print("Optional backends:", {s: bool(importlib.util.find_spec(s))
      for s in ("sage", "libgap", "mmgroup", "pynauty")})
for root in (Path.cwd(), Path("/usr/share/gap/pkg"), Path("/usr/local/share/gap/pkg"),
             Path("/opt/homebrew/share/gap/pkg")):
    if root.is_dir():
        print("Local table data:", [str(p) for pat in ("*ctbl*", "*CTbl*", "cto*.tbl*")
                                    for p in root.glob(pat)])

# Independent HS computation. The 100 vertices of the Higman-Sims graph,
# relative to one vertex, are that vertex, 22 points, and 77 Witt hexads.
from fractions import Fraction
from itertools import islice
from collections import Counter
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

cycles = [(3,17,10,7,9),(4,13,14,19,5),(8,18,11,12,23),(15,20,22,21,16)]
a = Permutation(list(range(1,23)) + [0])
b = Permutation([[i-1 for i in c] for c in cycles], size=23)
M = PermutationGroup(a,b)
assert M.order() == 10200960
H = M.stabilizer(22)
assert H.order() == 443520
T = H.pointwise_stabilizer([0,1,2])
small = [o for o in T.orbits() if len(o) == 3]
assert len(small) == 1
hexad = tuple(sorted({0,1,2} | small[0]))
blocks = sorted({tuple(sorted(x)) for x in H.orbit(hexad, action="sets")})
assert len(blocks) == 77
from itertools import combinations
assert len({t for B in blocks for t in combinations(B,3)}) == 1540

B = np.asarray(blocks)
member = np.zeros((77,22), dtype=bool)
rows = np.arange(77)
member[rows[:,None], B] = True
hist = Counter()
it = H.generate_schreier_sims(af=True)
while batch := list(islice(it, 2048)):
    p = np.asarray(batch, dtype=np.uint8)[:, :22]
    keep = member[rows, p[:, B[:,0]]] & member[rows, p[:, B[:,1]]] & member[rows, p[:, B[:,2]]]
    fixed = 1 + (p == np.arange(22)).sum(axis=1) + keep.sum(axis=1)
    for k,v in zip(*np.unique(fixed, return_counts=True)):
        hist[int(k)] += int(v)
assert sum(hist.values()) == 443520 and hist[100] == 1
# Each nonderangement with k fixed vertices occurs in k point stabilizers.
non = sum(Fraction(100*v,k) for k,v in hist.items())
assert non.denominator == 1
order = 100 * 443520
D = order - int(non)
print("HS/M22 stabilizer histogram (fixed vertices: elements):", dict(sorted(hist.items())))
print("HS/M22 order=",order,"D=",D,"delta=",Fraction(D,order),"margin=",325*D-89*order)
```
