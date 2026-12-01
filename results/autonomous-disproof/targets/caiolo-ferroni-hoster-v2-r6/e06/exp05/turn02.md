```python
import itertools as it
import math
import time
from collections import Counter
import numpy as np

start = time.monotonic()
N = 1 << 18
m = np.arange(N, dtype=np.int32)
bits = [1 << i for i in range(18)]
rows = [(m >> j) & 63 for j in (0, 6, 12)]
pairs = [rows[i] & rows[(i+1) % 3] for i in range(3)]
active = [p != 0 for p in pairs]
triangle = active[0] & active[1] & active[2]
pc = np.array([i.bit_count() for i in range(64)], dtype=np.int8)
graphic = pc[rows[0] | rows[1] | rows[2]] + np.minimum(
    sum(a.astype(np.int8) for a in active), 2)
members = [[j for j in range(6) if p & (1 << j)] for p in range(64)]

def flat_layers(W, period):
    # Eliminate every touched right vertex using one of its incident edges.
    # The remaining equations specify ratios on pairs of left vertices.
    # They are inconsistent around a cycle iff repeated pair ratios differ
    # or the three oriented pair ratios do not multiply to one.
    W = np.array(W)
    inconsistent = np.zeros(N, dtype=bool)
    total = np.zeros(N, dtype=np.int16)
    for i, p in enumerate(pairs):
        q = W[i] - W[(i+1) % 3]
        if period:
            q %= period
        val = np.array([q[J[0]] if J else 0 for J in members], dtype=np.int16)
        bad = np.array([len({int(q[j]) for j in J}) > 1 for J in members])
        inconsistent |= bad[p]
        total += val[p]
    if period:
        total %= period
    rank = graphic + (inconsistent | (triangle & (total != 0)))
    flat = np.ones(N, dtype=bool)
    for b in bits:
        z = rank.reshape(-1, 2, b)
        flat.reshape(-1, 2, b)[:, 0] &= (z[:, 0] < z[:, 1])
    F = np.flatnonzero(flat)
    return [F[rank[F] == k] for k in range(int(rank[-1])+1)]

def direct(W, period=0):
    # S_ab=(-1)^d, T_ab=(-x)^d.  The defining kernel is K=T^{-1}S.
    # Since bar(K)=(K-xI)/(x-1), ((S-xT)/(1-x)) H*=T.
    # The multiplier has entries (-1)^d(1+x+...+x^d).
    L = flat_layers(W, period)
    r = len(L)-1
    H = [np.zeros((len(F), r-k+1), dtype=np.int64) for k,F in enumerate(L)]
    for k in range(r+1):
        H[k][:, -1] = (-1)**(r-k)
    for k in range(r, 0, -1):
        width = max(1, r-k)
        assert not H[k][:, width:].any()
        hk = H[k][:, :width]
        bound = len(hk) * int(np.abs(hk).max())
        assert bound < (1 << 62)
        if k != r:
            z = np.zeros((N, width), dtype=np.int64)
            z[L[k]] = hk
            for b in bits:
                v = z.reshape(-1, 2, b, width)
                v[:, 0] += v[:, 1]
        for l in range(k):
            d = k-l
            add = hk if k == r else z[L[l]]
            assert int(np.abs(H[l]).max()) + (d+1)*bound < (1 << 62)
            if d % 2 == 0:
                add = -add
            for j in range(d+1):
                H[l][:, j:j+width] += add
    h = tuple(map(int, H[0][0, :-1]))
    assert H[0][0,-1] == 0 and h == h[::-1]
    g, rem = [], list(h)
    for j in range((r-1)//2+1):
        a = rem[j]
        g.append(a)
        for t in range(r-2*j):
            rem[t+j] -= a*math.comb(r-1-2*j, t)
    assert not any(rem)
    return h, tuple(g)

parts = [(6,), (5,1), (4,2), (3,3), (4,1,1), (3,2,1), (2,2,2),
         (3,1,1,1), (2,2,1,1)]
records = []
for p in parts:
    u = [i for i,n in enumerate(p) for _ in range(n)]
    h,g = direct([[i&1 for i in u], [0]*6, [i>>1 for i in u]], 2)
    records.append(("signed",p,h,g))
print("direct signed mixed gamma:",
      tuple(a-2*b+c for a,b,c in zip(records[1][3],records[4][3],records[5][3])),
      flush=True)

S, T, D = set(range(-3,6)), set(range(-5,6)), {-3,-1,0,1,2,3,5}
points = {(s,t):"intersection" for s,t in it.product(range(-12,13), repeat=2)
          if (int(s in S) + int(t in T) + int(s-t in D)) >= 2}
points.update({(s,12):"line" for s in S})
points.update({(12,t):"line" for t in T})
points.update({(12,12-d):"line" for d in D})
points[12,36] = "generic"
assert Counter(points.values()) == {"intersection":129, "line":27, "generic":1}
for (s,t),kind in sorted(points.items()):
    h,g = direct([[0]*6, [0,s,t,0,1,3], [0,1,-1,2,0,4]])
    records.append((kind,(s,t),h,g))
    if kind == "generic":
        print("generic direct H and gamma, constant first:", h, g, flush=True)

def at_minus_reciprocal(h, d):
    return sum(a*(-1)**j*d**(len(h)-1-j) for j,a in enumerate(h))

for degree in (7,8):
    group = [h for kind,key,h,g in records if len(h)-1 == degree]
    print("degree",degree,"count",len(group),"distinct polynomials",len(set(group)))
    print("H(0) range:",min(h[0] for h in group),max(h[0] for h in group))
    for d in (24,8,2,1):
        values = [at_minus_reciprocal(h,d) for h in group]
        print("d, min and max of d^degree H(-1/d):",d,min(values),max(values))

print("elapsed", round(time.monotonic()-start,2), flush=True)
```
