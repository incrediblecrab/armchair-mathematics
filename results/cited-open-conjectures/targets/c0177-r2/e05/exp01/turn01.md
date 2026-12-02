```python
import itertools as it
import importlib.util
import shutil
import numpy as np
from pathlib import Path

print("Executables:", {s: shutil.which(s) for s in
      ("nauty-geng", "geng", "genreg", "nauty-labelg", "labelg", "g++", "clang++")})
print("Modules:", {s: importlib.util.find_spec(s) is not None for s in
      ("pynauty", "igraph", "rdkit", "pysat", "numba")})

# Recover all seven old pentagon bases rather than assuming the one printed
# representative has every transfer. Quotient the cyclic rows by D5 first.
V = range(6)
def norm(row):
    x = tuple(row)
    i = x.index(min(x))
    x = x[i:] + x[:i]
    return min(x, x[:1] + x[:0:-1])

rows = [sorted({norm(p) for p in it.permutations(set(V)-{i})}) for i in V]
perms = list(it.permutations(V))
wt = [12**i for i in V]
act = np.empty((6,12,720), dtype=np.int32)
for k,p in enumerate(perms):
    for i in V:
        for j,r in enumerate(rows[i]):
            act[i,j,k] = rows[p[i]].index(norm(p[t] for t in r))*wt[p[i]]

# Once one position on a pentagon is deleted, the rest is a four-vertex
# path. Its bipartitions give exactly ten local patterns including the hole.
pat = [tuple(-1 if k==h else ((k-h-1)%5)%2 ^ f for k in range(5))
       for h in range(5) for f in range(2)]
compat = [[[sum(1<<b for b,q in enumerate(pat)
                if x[u]<0 or q[v]<0 or x[u]!=q[v]) for x in pat]
           for v in range(5)] for u in range(5)]
def one_hit(r):
    links = [[None if i==j else compat[r[i].index(j)][r[j].index(i)]
              for j in V] for i in V]
    def visit(i, dom):
        if i==6:
            return True
        d=dom[i]
        while d:
            bit=d & -d
            d-=bit
            t=bit.bit_length()-1
            nd=dom[:]
            for j in range(i+1,6):
                nd[j] &= links[i][j][t]
                if not nd[j]:
                    break
            else:
                if visit(i+1,nd):
                    return True
        return False
    return visit(0,[1023]*6)

seen = np.zeros(12**6, dtype=bool)
sharp = []
orbits = labelled = 0
for code in range(len(seen)):
    if seen[code]:
        continue
    digits = [(code//w)%12 for w in wt]
    image = sum(act[i,j] for i,j in enumerate(digits))
    seen[image] = True
    orbits += 1
    r = [rows[i][j] for i,j in enumerate(digits)]
    if not one_hit(r):
        size = len(set(image.tolist()))
        labelled += size
        sharp.append(["".join(map(str,row)) for row in r])
        print("Sharp orbit:", size, *sharp[-1])
print("Orbit total, sharp orbits, sharp labelled:", orbits,len(sharp),labelled)
assert (orbits,len(sharp),labelled)==(4348,7,2664)
import tempfile, json
work = Path(tempfile.mkdtemp(prefix="packing-ring-"))
(work/"sharp.json").write_text(json.dumps(sharp))
print("Working directory for next run:", work)
```
