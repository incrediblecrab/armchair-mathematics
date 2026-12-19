```python
from functools import cache
from fractions import Fraction
from collections import Counter
import numpy as np

m = 3
n = 2*m
V = tuple(range(1 << n))
def dual(x):
    return ((x & 0b010101) << 1) | ((x & 0b101010) >> 1)

B = [[(dual(x) & y).bit_count() % 2 for y in V] for x in V]
planes = [(a,b,a^b) for a in V for b in V if a < b < (a^b) and B[a][b]]
assert len(planes) == 336

# A packed symplectic basis is the list of columns of one group element.
@cache
def bases(S):
    if len(S) == 1:
        return np.array([0], dtype=np.uint64)
    chunks = []
    for a in S:
        for b in S:
            if B[a][b]:
                U = tuple(x for x in S if not (B[a][x] or B[b][x]))
                chunks.append((bases(U) << (2*n)) | (a | (b << n)))
    return np.concatenate(chunks)

G = np.sort(bases(V))
N = len(G)
assert N == 1451520 and np.all(G[1:] != G[:-1])
bases.cache_clear()

# These transvections generate Sp: their vector orbit contains all
# nonzero vectors, so their conjugates include every transvection.
W = [1 << i for i in range(n)] + [5,20]
T = {w: np.array([x ^ (w if B[x][w] else 0) for x in V],
                 dtype=np.uint64) for w in W}
orb = {1}
while True:
    nxt = orb | {int(T[w][x]) for x in orb for w in W}
    if nxt == orb:
        break
    orb = nxt
assert len(orb) == 63

def conjugate(keys,w):
    cols = [(keys >> (i*n)) & 63 for i in range(n)]
    gw = np.zeros_like(keys)
    for i,c in enumerate(cols):
        if (w >> i) & 1:
            gw ^= c
    out = np.zeros_like(keys)
    for i,c in enumerate(cols):
        y = c ^ gw if B[1 << i][w] else c
        out |= T[w][y] << (i*n)
    return out

seen = np.zeros(N, dtype=bool)
classes = []
for k in range(N):
    if seen[k]:
        continue
    seen[k] = True
    front = G[k:k+1]
    size = 0
    while len(front):
        size += len(front)
        hits = []
        for w in W:
            idx = np.searchsorted(G, conjugate(front,w))
            hits.append(idx[~seen[idx]])
        new = np.unique(np.concatenate(hits))
        seen[new] = True
        front = G[new]
    classes.append((int(G[k]),size))
assert sum(s for _,s in classes) == N

D = 0
fixed_sum = 0
missing = []
hist = Counter()
for key,size in classes:
    cols = tuple((key >> (i*n)) & 63 for i in range(n))
    g = [0]
    for c in cols:
        g += [x ^ c for x in g]
    F = [v for v in V if g[v] == v]
    t1 = sum(B[v][w] for v in F for w in F)
    t2 = sum(B[v][g[v]] for v in V if g[g[v]] == v)
    t3 = sum(B[v][g[v]] for v in V if g[g[v]] == (v ^ g[v]))
    assert t1 % 6 == t2 % 2 == t3 % 3 == 0
    f = t1//6 + t2//2 + t3//3
    direct = sum(set((g[a],g[b],g[c])) == {a,b,c} for a,b,c in planes)
    assert direct == f
    hist[f] += size
    fixed_sum += f*size
    if not f:
        D += size
        missing.append((cols, N//size))
assert fixed_sum == N
print("rank, planes, classes, unmarked classes:",m,len(planes),len(classes),len(missing))
print("group order, D, delta, 325D-89|G|:",N,D,Fraction(D,N),325*D-89*N)
print("histogram (fixed planes, elements):",sorted(hist.items()))
print("unmarked (six binary columns as integers, centralizer order):",missing)
```
