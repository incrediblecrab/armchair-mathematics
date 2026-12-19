```python
from itertools import combinations, product
from collections import Counter
import os, shutil, tempfile
from pysat.solvers import Solver

print("tools", {s: shutil.which(s) for s in
                ("g++", "clang++", "geng", "nauty-geng", "genreg", "dreadnaut", "cadical")})
for s in ("cadical195", "glucose42", "minisat22"):
    try:
        with Solver(name=s) as t:
            print("solver", s, t.solve())
    except Exception as e:
        print(type(e).__name__, str(e))

def oddparts(n, r, m=1):
    if not r:
        if not n:
            yield ()
        return
    for a in range(m, n//r+1, 2):
        for p in oddparts(n-a, r-1, a):
            yield (a,)+p

for k in range(6):
    print("barrier size", k, list(oddparts(12-k, k+2)))

# Tabulate the exact S-side four-colour states modulo global palette
# permutations. At a port, record the colour of the opposite (marked) end.
Sedges = [(0,1),(0,4),(2,4),(0,5),(3,5),(1,6),(2,6),
          (1,7),(3,7),(2,8),(3,8)]
N = [sorted(v if u==i else u for u,v in Sedges if i in (u,v)) for i in range(9)]
T = set()
for c in product(range(4), repeat=9):
    if c[:2] != (0,1) or any(c[a]==c[b] for a,b in Sedges):
        continue
    if any(len({c[j] for j in N[i]})!=2 for i in range(4)):
        continue
    D = [[x for x in range(4) if x!=c[i] and len({x,*(c[j] for j in N[i])})==2]
         for i in range(4,9)]
    for ext in product(*D):
        row = tuple(z for i,x in zip(range(4,9),ext) for z in (c[i],x))
        names={}
        T.add(tuple(names.setdefault(x,len(names)) for x in row))
print("S boundary orbits",len(T),"by number of colours",dict(Counter(max(t)+1 for t in T)))
print("cwd",os.getcwd(),"writable",os.access(".",os.W_OK))
```

