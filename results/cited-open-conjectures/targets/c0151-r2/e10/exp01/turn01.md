```python
import os
for var in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[var] = "1"

import numpy as np
import sympy as sp
from fractions import Fraction as F
from itertools import combinations

rng = np.random.default_rng(20261203)
anchor = {0, 2, 4, 6}
target = F(9, 16)
C = 8192
ids = np.arange(1 << 16, dtype=np.int32)

def clique_dp(A):
    h = len(A)
    adj = A @ (1 << np.arange(h, dtype=np.int64))
    d = np.zeros(1 << h, dtype=np.uint8)
    for j in range(h):
        k = 1 << j
        d[k:2*k] = np.maximum(d[:k], 1 + d[ids[:k] & int(adj[j])])
    return d

def audit(A):
    d = clique_dp(A)
    assert d[-1] == 4
    for k in (1, 2):
        assert not np.any((d <= k) & (d[::-1] <= 4-k))

def seed(t):
    A = np.zeros((t, t), dtype=np.int64)
    for i, j in combinations(range(9), 2):
        A[i, j] = A[j, i] = int((j-i) not in (1, 8))
    for j in range(9, t):
        d = clique_dp(A[:j, :j])
        mask = 0
        for i in rng.permutation(j).tolist():
            if d[mask | (1 << i)] < 4:
                mask |= 1 << i
                A[i, j] = A[j, i] = 1
    audit(A)
    return A

def edgecode(A):
    return sum(int(A[i,j]) << h for h, (i,j) in
               enumerate(combinations(range(len(A)), 2)))

def isolate(A, b):
    w = b*b
    n = int(w.sum())
    P = sp.Matrix((A*w).tolist()).charpoly().as_poly()
    roots = P.intervals(eps=sp.Rational(1, 10**11))
    assert sum(m for _, m in roots) == len(A)
    pos = []
    for (a, z), m in roots:
        if z <= 0:
            continue
        assert a >= 0
        pos.append((int(sp.floor(a*10**8)), int(sp.ceiling(z*10**8)), m))
    L = sum(F(m*a*a, 10**16) for a, _, m in pos)
    U = sum(F(m*z*z, 10**16) for _, z, m in pos)
    return pos, target*n*n-U, target*n*n-L

def ceilfrac(x):
    return -((-x.numerator)//x.denominator)

# On each visited state, bound the actual s+/n² on both sides by exact
# rational Gram witnesses. Eigensolvers only propose the integer factors.
def witness(A, b, book):
    n = int(b @ b)
    B = A*b[:,None]*b
    vals, V = np.linalg.eigh(B/n)
    def gram(e):
        R = np.rint(C*V*np.sqrt(np.maximum(e, 0))).astype(np.int64)
        return R @ R.T
    G = gram(vals)
    key = edgecode(A), tuple(b.tolist())
    if key not in book["seen"]:
        book["seen"].add(key)
        inner = int((B*G).sum())
        sq = lambda X: sum(int(v)**2 for v in X.flat)
        lo = F(max(inner, 0)**2, n*n*sq(G))
        upper = F(sq(C*C*B + n*gram(-vals)), n*n*C**4)
        assert lo <= upper
        if upper >= target:
            pos, dl, du = isolate(A, b)
            if dl <= 0:
                print("THRESHOLD CASE", len(A), hex(key[0]), (b*b).tolist(),
                      "positive intervals / 1e8, multiplicities:", pos,
                      "D interval:", dl, du, flush=True)
            lo = max(lo, target-du/(n*n))
            upper = min(upper, target-dl/(n*n))
        if lo > book["lo"]:
            book.update(lo=lo, best=(A.copy(), b.copy()))
        book["upper"] = max(book["upper"], upper)
    return G

# Optimize the entire incident edge mask of x, holding other edges fixed.
# Each separated full coloring is retained even when a later pivot changes.
def star(A, x, coeff, pool, stats):
    t = len(A)
    keep = [i for i in range(t) if i != x]
    h = t-1
    d = clique_dp(A[np.ix_(keep, keep)])
    masks = ids[:1 << h]
    full = (1 << h)-1
    total = (1 << t)-1
    low = (1 << x)-1
    old = sum(int(A[x,i]) << j for j,i in enumerate(keep))
    req = sum(1 << j for j,i in enumerate(keep) if x in anchor and i in anchor)
    ok = (d < 4) & ((masks & req) == req)
    value = np.zeros(len(d), dtype=np.int64)
    for j,i in enumerate(keep):
        k = 1 << j
        value[k:2*k] = value[:k] + (h+1)*int(coeff[i]) + 1
    active = []
    for R,k in pool:
        if not (R >> x) & 1:
            R, k = total ^ R, 4-k
        S = (R & low) | ((R >> (x+1)) << x)
        if d[S] <= k and d[full ^ S] <= 4-k:
            active.append((S,k))
    splits = [(k, masks[(d <= k) & (d[::-1] <= 4-k)]) for k in (1,2,3)]
    stats[0] += 1
    while True:
        assert ok[old]
        opt = int(np.argmax(np.where(ok, value, np.iinfo(np.int64).min)))
        if value[old] == value[opt]:
            return
        bad = next(((S,k) for S,k in active if d[S & opt] < k), None)
        if bad is None:
            for k, sets in splits:
                v = np.flatnonzero(d[sets & opt] < k)
                if v.size:
                    S = int(sets[v[0]])
                    bad = (S,k)
                    R = (S & low) | ((S & ~low) << 1) | (1 << x)
                    canonical = ((total ^ R,1) if k == 3 else
                                 (min(R,total ^ R),2) if k == 2 else (R,1))
                    pool.add(canonical)
                    active.append(bad)
                    stats[2] += 1
                    break
        if bad is None:
            row = (opt >> np.arange(h)) & 1
            A[x,keep] = A[keep,x] = row
            stats[1] += 1
            return
        S,k = bad
        ok &= d[masks & S] >= k
        stats[3] += 1

# Bag sizes are b_i². At a fixed integer PSD witness, each coordinate
# update maximizes the exact Rayleigh quotient over 1 <= b_i <= cap.
def weights(A, b, G, cap):
    T = A*G
    for i in rng.permutation(len(b)).tolist():
        old = int(b[i])
        num, den = int(b @ T @ b), int(b @ b)
        slope = 2*int(T[i] @ b)
        win, top, bot = old, num, den
        for u in range(1, cap+1):
            a, z = num+(u-old)*slope, den+u*u-old*old
            if a*bot > top*z:
                win, top, bot = u, a, z
        b[i] = win

for cap in (2, 4, 8):
    book = dict(seen=set(), lo=F(0), upper=F(0))
    stats = [0]*4
    for t in (12, 14, 16):
        for trial in range(5):
            A = seed(t)
            b = rng.integers(1, cap+1, t, dtype=np.int64)
            if trial == 0:
                b[:] = 1
            pool = set()
            for step in range(10):
                prev = edgecode(A), tuple(b.tolist())
                G = witness(A, b, book)
                for x in rng.permutation(t).tolist():
                    star(A, x, b[x]*b*G[x], pool, stats)
                G = witness(A, b, book)
                weights(A, b, G, cap)
                if prev == (edgecode(A), tuple(b.tolist())):
                    break
            audit(A)
            witness(A, b, book)
    A,b = book["best"]
    audit(A)
    pos, dl, du = isolate(A, b)
    print("cap", cap, "distinct weighted states", len(book["seen"]),
          "star solves / changes / new coloring cuts / cut reoptimizations", stats,
          "exact enclosure of max recorded s+/n², units 1e-9:",
          int(book["lo"]*10**9), ceilfrac(book["upper"]*10**9))
    print("best lower witness: types", len(A), "lex edge mask", hex(edgecode(A)),
          "bag sizes", (b*b).tolist(), "n", int(b@b),
          "positive root intervals (endpoints / 1e8, multiplicity)", pos,
          "D in", (int((dl*10**6)//1), ceilfrac(du*10**6)), "/ 1e6",
          flush=True)
```
