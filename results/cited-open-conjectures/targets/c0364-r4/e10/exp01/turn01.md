```python
from pathlib import Path
from itertools import combinations
from functools import lru_cache
from fractions import Fraction
from collections import Counter
from ctypes.util import find_library
from importlib.util import find_spec
from shutil import which

root = Path.cwd()
patterns = ("*project*", "*record*", "*unresolved*", "*triang*", "*hive*",
            "*ktt*", "*.npz", "*.jsonl", "*.pkl", "*.csv", "*.json",
            "data/*", "artifacts/*", "files/*")
paths = sorted({str(p.relative_to(root)) for pat in patterns for p in root.glob(pat)
                if p.is_file()})
print("Possible supplied record files:", len(paths), paths[:100])
print("Exact solver modules:", {k: bool(find_spec(k)) for k in
      ("z3", "islpy", "ppl", "cdd", "pysmt", "pysat", "swiglpk")})
print("Solver libraries:", {k: find_library(k) for k in ("z3", "isl", "ppl", "glpk")})
print("Solver commands:", {k: bool(which(k)) for k in ("z3", "cvc5", "isl_polyhedron_sample")})

n = 8
grid = {(i,j) for i in range(n+1) for j in range(n+1-i)}
interior = sorted((i,j) for i,j in grid if i*j and i+j<n)
rows = []
for p,q in [((1,0),(0,1)), ((0,1),(-1,1)), ((-1,1),(-1,0))]:
    for i,j in sorted(grid):
        x = (i,j)
        a = (i+p[0],j+p[1])
        b = (i+q[0],j+q[1])
        c = (i+p[0]+q[0],j+p[1]+q[1])
        if {a,b,c} <= grid:
            rows.append({x:-1, c:-1, a:1, b:1})
assert (len(rows), len(interior)) == (84,21)

@lru_cache(None)
def screen(normals):
    # Offset a*U+b*V. The minimum formal slack of a row (h,k) is max(0,-h,-k).
    cons = [(h,k,max(0,-h,-k)) for h,k in normals if h or k]
    verts = set()
    for (h,k,s),(l,m,t) in combinations(cons,2):
        d = h*m-k*l
        if not d:
            continue
        a,b = Fraction(k*t-m*s,d), Fraction(l*s-h*t,d)
        if all(x*a+y*b+z>=0 for x,y,z in cons):
            verts.add((a,b))
    assert verts
    if all(a>=0 and b>=0 and a+b<=1 for a,b in verts):
        return "triangle in planted plane"
    from math import floor, ceil
    for a in range(ceil(min(a for a,b in verts)),floor(max(a for a,b in verts))+1):
        for b in range(ceil(min(b for a,b in verts)),floor(max(b for a,b in verts))+1):
            if (a,b) not in ((0,0),(1,0),(0,1)) and all(x*a+y*b+z>=0 for x,y,z in cons):
                return "forced fourth in plane"
    return "rational excess only in plane"

counts = Counter()
examples = {}
for i,j in combinations(interior,2):
    for o,u,v in combinations(((0,0),(0,1),(1,0),(1,1)),3):
        U = (u[0]-o[0],u[1]-o[1])
        V = (v[0]-o[0],v[1]-o[1])
        normals = tuple(sorted({(r.get(i,0)*U[0]+r.get(j,0)*U[1],
                                 r.get(i,0)*V[0]+r.get(j,0)*V[1]) for r in rows}))
        result = screen(normals)
        counts[result] += 1
        examples.setdefault(result, (i,j,U,V))
print("Rank-8 reconstruction, two varying sites, all binary triangles:", dict(counts))
print("First example of each outcome (sites and offset pairs):", examples)
print("This preliminary screen is at minimum formal slacks, restricted to the planted plane; it does not exclude anchors with larger slacks or transverse witnesses.")
```
