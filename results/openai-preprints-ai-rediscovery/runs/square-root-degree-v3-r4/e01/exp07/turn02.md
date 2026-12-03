```python
import numpy as np
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache

# Inspect the obstruction on five variables, then exhaust all six-variable
# cubics that could exceed the proposed charge budget R <= 3.
D = np.zeros(2, dtype=np.int32)
for m in range(1, 5):
    N = 1 << m
    x = np.arange(N)
    t = np.arange(1 << N, dtype=np.int32)
    bits = (t[:, None] >> x.astype(np.int32)) & 1
    chars = np.array([[(-1)**((u & s).bit_count()) for s in range(N)]
                      for u in range(N)], dtype=np.int32)
    W = bits @ chars
    lin = W[:, [1 << i for i in range(m)]]
    rest = []
    best = np.full(len(t), m*N, dtype=np.int32)
    for i in range(m):
        j = x[(x & (1 << i)) == 0]
        pow2 = 1 << np.arange(N//2, dtype=np.int32)
        a, b = bits[:, j] @ pow2, bits[:, j + (1 << i)] @ pow2
        rest.append((a, b))
        best = np.minimum(best, N*(lin[:, i] > 0) + D[a] + D[b])
    D = np.where(lin.sum(1) > 0, best, 0).astype(np.int32)

cub = [s for s in range(16) if s.bit_count() == 3]
quad = [s for s in range(16) if s.bit_count() == 2]
def groups(sig):
    _, ids = np.unique(sig, axis=0, return_inverse=True)
    ids = ids.reshape(-1)
    p = ids.argsort()
    return np.split(p, np.flatnonzero(np.diff(ids[p]))+1)

def all5():
    valid = t[W[:, 15] == 0]
    for g in groups(W[valid][:, cub]):
        v = valid[g]
        a, b = np.repeat(v, len(v)), np.tile(v, len(v))
        li = lin[a] + lin[b]
        diff = W[a, 0] - W[b, 0]
        best = 32*(diff > 0) + D[a] + D[b]
        for i, (r, s) in enumerate(rest):
            best = np.minimum(best, 32*(li[:, i] > 0)
                              + D[r[a] | (r[b] << 8)] + D[s[a] | (s[b] << 8)])
        best[li.sum(1) + diff <= 0] = 0
        yield a.astype(np.int64) | (b.astype(np.int64) << 16), best

pieces = list(all5())
T = np.concatenate([p[0] for p in pieces])
D5 = np.concatenate([p[1] for p in pieces])
order = T.argsort()
T, D5 = T[order], D5[order]
assert len(T) == 807980 and D5.max() == 104

# At query 6, 64 R <= 64 + D5[a] + D5[b]. Thus each half
# must have D5 > 24 for a strict violation of R <= 3.
J = np.flatnonzero(D5 > 24)
A, B = T[J] & 65535, T[J] >> 16
sig = np.column_stack((W[A][:, cub], W[A][:, quad] - W[B][:, quad])).astype(np.int8)
pop = W[A, 0] + W[B, 0]
li = np.column_stack((lin[A] + lin[B], W[A, 0] - W[B, 0]))
sl = [(r[A] | (r[B] << 8), s[A] | (s[B] << 8)) for r, s in rest] + [(A, B)]
def lookup(u):
    p = np.searchsorted(T, u)
    assert np.array_equal(T[p], u)
    return D5[p]

hist = Counter()
ex = {}
for g in groups(sig):
    for j in range(0, len(g), 64):
        h = g[j:j+64]
        z = (64*(pop[h, None] > pop[g]) + D5[J[h], None] + D5[J[g]])
        ii, jj = np.nonzero(z > 192)
        a, b, best = h[ii], g[jj], z[ii, jj]
        for i, (r, s) in enumerate(sl):
            if not len(a):
                break
            u = r[a].astype(np.int64) | (r[b].astype(np.int64) << 16)
            v = s[a].astype(np.int64) | (s[b].astype(np.int64) << 16)
            best = np.minimum(best, 64*(li[a, i] + li[b, i] > 0) + lookup(u) + lookup(v))
            ok = best > 192
            a, b, best = a[ok], b[ok], best[ok]
        if len(a):
            ok = li[a].sum(1) + li[b].sum(1) + pop[a] - pop[b] > 0
            a, b, best = a[ok], b[ok], best[ok]
            relevant = (a != b).astype(int)
            for r, s in sl:
                relevant += (r[a] != s[a]) | (r[b] != s[b])
            for i, j, d, k in zip(a, b, best, relevant):
                key = (int(k), F(int(d),64))
                hist[key] += 1
                ex.setdefault(key, int(T[J[i]]) | (int(T[J[j]]) << 32))
print("6-variable degree<=3, R>3: (essential arity, R), count, witness")
for key in sorted(hist):
    print(key, hist[key], hex(ex[key]))

def halves(m, t, i):
    idx = [x for x in range(1 << m) if not x & (1 << i)]
    return tuple(sum(((t >> (x | (v << i))) & 1) << j for j, x in enumerate(idx))
                 for v in (0, 1))
@lru_cache(None)
def details(m, t):
    cuts = [halves(m,t,i) for i in range(m)]
    lin = [F(a.bit_count()-b.bit_count(), 1 << (m-1)) for a,b in cuts]
    costs = [(details(m-1,a)[0], details(m-1,b)[0]) for a,b in cuts]
    q = [int(c > 0) + (p+n)/2 for c,(p,n) in zip(lin,costs)]
    R = min(q) if sum(lin) > 0 else F(0)
    return R, lin, costs, q

def inspect(m,t):
    R, li, costs, q = details(m,t)
    print("table", hex(t), "R", R, "mean", F(2*t.bit_count(),1<<m)-1,
          "L", sum(li))
    for i, (c,(p,n),v) in enumerate(zip(li,costs,q)):
        print(i, "coeff", c, "R+", p, "R-", n, "query cost", v)
inspect(5, 0x111b2777)
if any(k == 6 for k,r in hist):
    inspect(6, ex[max(key for key in hist if key[0] == 6)])
```
