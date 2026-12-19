```python
from pathlib import Path
from itertools import combinations
from shutil import which
from hashlib import sha256
from pysat.solvers import Solver

print("Local resources:", [(x, which(x)) for x in ("plantri", "geng", "gcc", "g++", "clang++")])
print("Working directory entries:", sorted(p.name for p in Path.cwd().iterdir())[:100])

# First order-16 parent: the bipyramid over C14. Its faces form one orbit.
n, k = 16, 14
faces = [(a, i, (i+1) % k) for a in (14, 15) for i in range(k)]
outer = 0
N = [set() for _ in range(n)]
for f in faces:
    for a, b in combinations(f, 2):
        N[a].add(b)
        N[b].add(a)

def x(v, c): return 4*v+c+1
def r(i): return 4*n+i+1
def h(v): return 4*n+len(faces)+v+1
def u(v): return v+1
def m(i): return n+i+1

with Solver(name="g3") as master, Solver(name="g3") as paint:
    for v in range(n):
        paint.add_clause([x(v,c) for c in range(4)])
        for a,b in combinations(range(4),2):
            paint.add_clause([-x(v,a), -x(v,b)])
            paint.add_clause([-h(v)] + [x(w,c) for w in N[v] for c in (a,b)])
        master.add_clause([u(v)] + [m(i) for i,f in enumerate(faces) if i!=outer and v in f])
    for i,f in enumerate(faces):
        if i!=outer:
            for v in f:
                master.add_clause([-m(i), -u(v)])
            master.add_clause([m(i)] + [u(v) for v in f])
        for a,b in combinations(f,2):
            for c in range(4):
                paint.add_clause([-r(i), -x(a,c), -x(b,c)])
    for c,v in enumerate(faces[outer]):
        paint.add_clause([x(v,c)])
    seen = set()
    digest = sha256()
    nonproper = 0
    while master.solve():
        model = set(master.get_model())
        U = {v for v in range(n) if u(v) in model}
        M = {i for i,f in enumerate(faces) if i!=outer and U.isdisjoint(f)}
        assert U == set(range(n)).difference(v for i in M for v in faces[i])
        must = [r(outer)] + [r(i) for i in sorted(M)] + [h(v) for v in sorted(U)]
        if not paint.solve(assumptions=must):
            print("PATCH INTERFACE FAILURE:", n, faces[outer], sorted(U), sorted(M))
            break
        # Broaden the witness, first favoring rainbow faces, then good neighborhoods.
        for lit in [r(i) for i in range(len(faces))] + [h(v) for v in range(n)]:
            if lit not in must and paint.solve(assumptions=must+[lit]):
                must.append(lit)
        assert paint.solve(assumptions=must)
        p = set(paint.get_model())
        col = tuple(next(c for c in range(4) if x(v,c) in p) for v in range(n))
        bad = {i for i,f in enumerate(faces) if len({col[v] for v in f})<3}
        defect = {v for v in range(n) if len({col[w] for w in N[v]})<3}
        assert outer not in bad and not bad & M and not defect & U and col not in seen
        # Independently test the actual stellated patch, including all three corners.
        full = list(col)
        adj = [s.copy() for s in N]
        for i in sorted(M):
            f = faces[i]
            center = len(full)
            full.append((set(range(4)) - {col[v] for v in f}).pop())
            adj.append(set(f))
            for v in f:
                adj[v].add(center)
        assert all(len({full[w] for w in s}) >= min(3,len(s)) for s in adj)
        seen.add(col)
        nonproper += bool(bad)
        digest.update(bytes(col))
        # A still-uncovered case must mark a bad face or leave a defect untouched.
        master.add_clause([m(i) for i in sorted(bad)] + [u(v) for v in sorted(defect)])
    else:
        print("PASS: all", 2**(len(faces)-1), "markings per outer face;",
              len(faces), "outer choices, one orbit;",
              len(seen), "covering witnesses,", nonproper, "nonproper; SHA256", digest.hexdigest())
```
