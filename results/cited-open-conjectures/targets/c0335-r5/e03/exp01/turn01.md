```python
from fractions import Fraction as F
from itertools import combinations_with_replacement, product

import numpy as np
import sympy as sp

# Full ternary-rooted core of depth 3. Words encode root-to-vertex paths.
levels = [[()]]
for d in range(4):
    levels.append([w + (i,) for w in levels[-1] for i in range(3 if d == 0 else 2)])
core = sum(levels[:4], [])
sites = levels[3]
vertices = core + levels[4]

def shared(u, v):
    return next((i for i, (a, b) in enumerate(zip(u, v)) if a != b),
                min(len(u), len(v)))

D = np.array([[len(u) + len(v) - 2*shared(u, v) for v in vertices]
              for u in vertices], dtype=int)
N = len(core)
P = [core.index(p) for p in sites]

# Independent exact Schur-complement check at a rational spectral parameter.
t = sp.Integer(137)
K = sp.Matrix(D[:N, :N])
assert t > max(sum(K.row(i)) for i in range(N))
V = K[:, P] + sp.ones(N, len(P))
B = K.extract(P, P) + 2*sp.ones(len(P)) + V.T*(t*sp.eye(N) - K).inv()*V
b = B[0, -1]
a, c = {}, {}
for d in (3, 2, 1):
    a[d] = 1 + 2/t if d == 3 else 3 + 2/t - 2/a[d+1]
    c[d] = 2/a[d] * sp.prod(a[j]**-2 for j in range(d+1, 4))
assert all(B[i, j] == b - sum(c[d] for d in range(1, shared(u, v)+1))
           for i, u in enumerate(sites) for j, v in enumerate(sites))
print("Schur coefficient check:", "t =", t, "b =", b, "c by depth =", c)

# Exact Perron intervals from x = D^32 1, using Python integers throughout.
def bounds(k):
    ids = list(range(N)) + [N+2*i+j for i, v in enumerate(k) for j in range(v)]
    A = D[np.ix_(ids, ids)].astype(object)
    x = np.ones(len(ids), dtype=object)
    for _ in range(32):
        x = A @ x
    ratios = [F(y, v) for y, v in zip(A @ x, x)]
    return min(ratios), max(ratios)

def packed(m):
    return tuple(min(2, max(0, m-2*i)) for i in range(len(P)))

def canonical(k):
    pairs = [tuple(sorted(k[i:i+2])) for i in range(0, len(k), 2)]
    branches = [tuple(sorted(pairs[i:i+2])) for i in range(0, len(pairs), 2)]
    return tuple(sorted(branches))

pairs = list(combinations_with_replacement(range(3), 2))
branches = list(combinations_with_replacement(pairs, 2))
baselines = {m: bounds(packed(m)) for m in range(25)}
gaps = []
for tree in combinations_with_replacement(branches, 3):
    k = tuple(v for branch in tree for pair in branch for v in pair)
    m = sum(k)
    if tree == canonical(packed(m)):
        continue
    lo, hi = bounds(k)
    clo, chi = baselines[m]
    gaps.append((lo-chi, hi-clo, m, k))

print("nonpacked rooted occupancy classes =", len(gaps))
print("strictly worse =", sum(lo > 0 for lo, hi, m, k in gaps))
print("unresolved =", sum(lo <= 0 <= hi for lo, hi, m, k in gaps))
print("strictly better =", sum(hi < 0 for lo, hi, m, k in gaps))
best = min(gaps, key=lambda row: row[1])
lo, hi, m, k = best
scale = 10**8
print("minimum gap, outward endpoints /", scale, ":",
      min(row[0] for row in gaps)*scale // 1, -((-hi*scale)//1))
print("smallest-upper-bound rival: n =", N+m, "C =", packed(m), "R =", k)
print("its upper gap bound below every other lower bound:",
      all(hi < row[0] for row in gaps if row != best))
```
