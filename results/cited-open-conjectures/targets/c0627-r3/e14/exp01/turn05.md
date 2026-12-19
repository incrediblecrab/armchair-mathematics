```python
from collections import Counter
from itertools import combinations
from math import comb
import numpy as np

def group(r):
    pw = 3**np.arange(r)
    V = (np.arange(3**r)[:, None] // pw % 3).astype(np.int16)
    add = np.zeros((len(V), len(V)), dtype=np.int16)
    for j in range(r):
        add += (pw[j] * ((V[:, j, None] + V[:, j]) % 3)).astype(np.int16)
    neg = ((-V % 3) @ pw).astype(np.int16)
    return add, neg

def dp(seq, add, neg, K):
    f = np.zeros((K+1, len(neg)), dtype=np.int64)
    f[0, 0] = 1
    for v in seq:
        f[1:] += f[:-1][:, add[neg[v]]]
    assert all(int(row.sum()) == comb(len(seq), k) for k, row in enumerate(f))
    return f

# The only remaining h=5 case has a full 12-double layer. Test whether
# every 13-single quotient profile in C_3^2 has an indexed zero nine.
aq, nq = group(2)
f = np.zeros((14, 10, 9), dtype=np.int32)
f[0, 0, 0] = 1
hist = Counter()
ex = {}
path = []

def visit(depth, lo):
    if depth == 13:
        row = f[depth, 9]
        assert int(row.sum()) == comb(13, 9)
        count = int(row[0])
        hist[count] += 1
        if count not in ex:
            ex[count] = tuple(path)
        return
    prev, nxt = f[depth], f[depth+1]
    nxt[0] = prev[0]
    for v in range(lo, 9):
        nxt[1:] = prev[1:] + prev[:-1][:, aq[nq[v]]]
        path.append(v)
        visit(depth+1, v)
        path.pop()

visit(0, 0)
assert sum(hist.values()) == comb(21, 8)
print("quotient profiles, profiles with no zero nine, min/max indexed zero nines:",
      sum(hist.values()), hist[0], min(hist), max(hist))
print("minimum frequency and first minimizing quotient sequence:",
      hist[min(hist)], ex[min(hist)])

D = [0, 1, 114, 3, 126, 9, 27, 81, 108, 110]
aw, nw = group(5)
df = dp(D+D, aw, nw, 20)
print("residual doubled sites, holes at all degrees:", D,
      np.count_nonzero(df == 0, axis=1).tolist())
print("min/max indexed 12-double counts in W:",
      int(df[12].min()), int(df[12].max()))
print("uniform unrestricted N21 lower bound for residual:",
      min(hist) * int(df[12].min()))

# Lift the first worst quotient profile to explicit distinct cap sites;
# compare the restricted certificate with the unrestricted coefficient.
ag, ng = group(7)
sup = D.copy()
X = []
for q in ex[min(hist)]:
    forbidden = set(sup) | {int(ng[ag[a,b]]) for a,b in combinations(sup,2)}
    v = next(x for x in range(243*q,243*(q+1)) if x not in forbidden)
    X.append(v)
    sup.append(v)
assert not any(int(ng[ag[a,b]]) in sup for a,b in combinations(sup,2))
xf = dp(X, ag, ng, 9)
assert int(xf[9,:243].sum()) == min(hist)
restricted = int(df[12] @ xf[9,nw])
unrestricted = int(dp(D+D+X, ag, ng, 21)[21,0])
assert unrestricted >= restricted >= min(hist)*int(df[12].min())
print("example rank-7 core, little-endian base-three singleton IDs:", X)
print("indexed (12 doubles + 9 singles) zero sums, unrestricted N21:",
      restricted, unrestricted)
```
