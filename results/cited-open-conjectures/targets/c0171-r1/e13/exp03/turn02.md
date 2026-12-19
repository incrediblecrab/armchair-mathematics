```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import isqrt
import numpy as np

S = 10**12
M = (1, 2, 3, 4, 6, 8, 12, 16)
AB = list(product(M, repeat=2))

def contacts(n, k, l, t):
    return list(range(0, 2*k, 2)), [(t + 2*j) % n for j in range(l)]

def eccentricities(n, A, B, cycle_dist):
    adj = [[(i-1) % n, (i+1) % n] for i in range(n)] + [A, B]
    for i in A: adj[i].append(n)
    for i in B: adj[i].append(n+1)
    def bfs(src):
        d = [-1] * (n+2)
        d[src] = 0
        q = [src]
        for u in q:
            for v in adj[u]:
                if d[v] == -1:
                    d[v] = d[u]+1
                    q.append(v)
        return np.array(d, dtype=np.int16)
    da, db = bfs(n), bfs(n+1)
    x, y = da[:n], db[:n]
    # A shortest cycle-to-cycle path either avoids both hubs or visits one.
    d = np.minimum(cycle_dist, x[:, None] + x)
    np.minimum(d, y[:, None] + y, out=d)
    return np.r_[np.maximum(np.maximum(d.max(axis=1), x), y), da.max(), db.max()]

def features(n, A, B):
    tags = np.zeros(n, dtype=np.int8)
    tags[A] += 1
    tags[B] += 2
    o = int(np.count_nonzero(tags == 3))
    pairs = np.bincount(4*tags + np.roll(tags, -1), minlength=16)
    return np.r_[pairs, len(A)-o, o, len(B)-o, o], o

@lru_cache(None)
def edge_types(k, l, a, b):
    d = (2, 2+a, 2+b, 2+a+b)
    return ([(u*v, 1) for u in d for v in d] +
            [(k*d[1], a), (k*d[3], a), (l*d[2], b), (l*d[3], b)])

@lru_cache(None)
def tables(k, l):
    lower, upper = [], []
    for a, b in AB:
        row, up = [], []
        for p, mul in edge_types(k, l, a, b):
            z = isqrt(S*S // p)
            row.append(mul*z)
            up.append(mul*(z + (p*z*z != S*S)))
        lower.append(row)
        upper.append(up)
    return np.array(lower, dtype=np.int64).T, np.array(upper, dtype=np.int64).T

def certificate(params):
    n, k, l, t, a, b, r = params
    A, B = contacts(n, k, l, t)
    f, _ = features(n, A, B)
    h = Counter()
    for c, (p, mul) in zip(f, edge_types(k, l, a, b)):
        if c: h[p] += int(c)*mul
    assert sum(h.values()) == n+a*k+b*l
    sig = Counter({1: Fraction(-r)})
    for p, c in h.items():
        q = next(q for q in range(isqrt(p), 0, -1) if p % (q*q) == 0)
        s = p//(q*q)
        sig[s] += Fraction(c, q*s)
    return sorted(h.items()), tuple(sorted((s,v) for s,v in sig.items() if v))

for n in (32, 48, 64, 96, 128):
    v = np.arange(n, dtype=np.int16)
    delta = abs(v[:, None]-v)
    cycle_dist = np.minimum(delta, n-delta)
    K = [k for k in (4,8,16,32) if 2*k <= n]
    meta, lows, highs = [], [], []
    for k, l, t in product(K, K, range(n)):
        A, B = contacts(n, k, l, t)
        r = int(min(eccentricities(n, A, B, cycle_dist)))
        assert r >= 2
        f, overlap = features(n, A, B)
        L, U = tables(k, l)
        lows.append(f @ L - r*S)
        highs.append(f @ U - r*S)
        meta.append((k,l,t,r,overlap))
    lo, hi = np.array(lows), np.array(highs)
    # All integer products fit int64: at most 1152 edges, each scaled by <= S.
    cloned = np.arange(64) != 0
    partial = np.array([0 < o < min(k,l) for k,l,t,r,o in meta])[:,None]
    drop = hi < lo[:, :1]
    ambiguous_drop = cloned & ~drop & (lo <= hi[:, :1])
    print("n, quotients, tuples, not-certified-positive, strict-drops, unresolved-drop-comparisons:",
          n, len(meta), lo.size, int((lo <= 0).sum()), int(drop.sum()),
          int(ambiguous_drop.sum()), flush=True)

    def params(i,j):
        k,l,t,r,o = meta[i]
        return (n,k,l,t,*AB[j],r)

    for label, mask in (("all", np.ones_like(lo, dtype=bool)),
                        ("cloned partial overlap", partial & cloned),
                        ("strict drop", drop)):
        if not mask.any(): continue
        cutoff = hi[mask].min()
        contenders = np.argwhere(mask & (lo <= cutoff))
        i,j = contenders[0]
        par = params(i,j)
        h, sig = certificate(par)
        # Excluded tuples have lower bound above a contender's upper bound.
        # Prove the remaining ties by exact squarefree-radical coefficients.
        assert all(certificate(params(ii,jj))[1] == sig for ii,jj in contenders)
        print(label, "(n,k,l,t,a,b,rad)", par, "ties", len(contenders),
              "margin interval / 10^12", (int(lo[i,j]), int(hi[i,j])),
              "degree-product histogram", h, flush=True)
        if label == "all" and (n == 32 or lo[i,j] <= 0):
            A,B = contacts(*par[:4])
            print("quotient eccentricities (cycle then hubs):",
                  eccentricities(n,A,B,cycle_dist).tolist(), flush=True)
```
