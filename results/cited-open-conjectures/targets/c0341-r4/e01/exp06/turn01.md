```python
import heapq
import math
import random
from collections import Counter
from fractions import Fraction
from functools import lru_cache

import numpy as np
from scipy import sparse
from scipy.optimize import linprog

# Ring indices are clockwise, starting at 0. Each variable-length edge
# represents a path with private internal vertices.
masks = [m for m in range(64) if not (m & (((m << 1) & 63) | (m >> 5)))]
assert len(masks) == 18

@lru_cache(None)
def kernel(r):
    n = 6*(r+1) + 2
    hub, exterior = n-2, n-1
    fixed = [(6*t+i, 6*t+(i+1)%6) for t in range(r+1) for i in range(6)]
    fixed += [(6*r+i, exterior) for i in (0, 2, 4)]
    paths = [(hub, i) for i in range(6)]
    desc = [(0, 0, i) for i in range(6)]
    for t in range(1, r+1):
        links = [(i, i) for i in range(6)]
        links += [(i, (i+d)%6) for i in range((t-1)%2, 6, 2) for d in (-1, 1)]
        for i, j in links:
            paths.append((6*(t-1)+i, 6*t+j))
            desc.append((t, i, j))
    adj = [[] for _ in range(n)]
    for e, (u, v) in enumerate(paths+fixed):
        adj[u].append((v, e))
        adj[v].append((u, e))

    # Blocks: (hub bit, first ring mask), then (inner mask, outer mask).
    blocks = []
    off = 0
    for t in range(r+1):
        states = [(a, b) for a in ([0, 1] if t == 0 else masks) for b in masks]
        a, b = np.array(states, dtype=int).T
        blocks.append((a, b, np.arange(off, off+len(a))))
        off += len(a)
    eq, kinds, ov = [], [], []
    def row(cols):
        z = np.zeros(off, dtype=np.int64)
        z[cols] = 1
        return z
    a, b, cols = blocks[0]
    eq.extend([row(cols), row(cols[a == 1])])
    kinds.extend(["palette", "vertex"])
    for t, (a, b, cols) in enumerate(blocks):
        for i in range(6):
            eq.append(row(cols[(b & (1 << i)) != 0]))
            kinds.append("vertex")
        if t:
            _, prev, pc = blocks[t-1]
            for m in masks:
                eq.append(row(pc[prev == m])-row(cols[a == m]))
                kinds.append("zero")
    for t, i, j in desc:
        a, b, cols = blocks[t]
        ov.append(row(cols[((a & (1 << i)) != 0) & ((b & (1 << j)) != 0)]))
    _, b, cols = blocks[-1]
    obj = row(cols[(b & 21) != 0])
    return adj, paths, len(fixed), sparse.csr_matrix(eq), kinds, sparse.csr_matrix(ov), obj

def distance(adj, lengths, u, v, parity, skip=-1):
    dist = [10**9]*(2*len(adj))
    dist[2*u] = 0
    q = [(0, 2*u)]
    while q:
        d, s = heapq.heappop(q)
        if dist[s] != d:
            continue
        if s == 2*v+parity:
            return d
        for w, e in adj[s//2]:
            if e == skip:
                continue
            nd = d+lengths[e]
            ns = 2*w+(nd & 1)
            if nd < dist[ns]:
                dist[ns] = nd
                heapq.heappush(q, (nd, ns))
    return 10**9

def instance(k, r, seed):
    rng = random.Random(seed)
    adj, paths, nf, *_ = kernel(r)
    g = 2*k+3
    L = [g+rng.randrange(2) for _ in paths] + [1]*nf
    order = list(range(len(paths)))
    # Mix extreme and more evenly distributed path-length allocations.
    if seed % 2:
        steps = [e for e in order for _ in range(k+2)]
        rng.shuffle(steps)
        for e in steps:
            if L[e] <= 2:
                continue
            u, v = paths[e]
            d = distance(adj, L, u, v, 1-(L[e]&1), e)
            if L[e]-2+d >= g:
                L[e] -= 2
    rng.shuffle(order)
    for e in order:
        u, v = paths[e]
        p = L[e]&1
        d = distance(adj, L, u, v, 1-p, e)
        lo = max(1, g-d)
        L[e] = lo + ((lo-p)&1)
    og = min(distance(adj, L, u, u, 1) for u in range(len(adj)))
    assert og >= g
    return L[:len(paths)], og

@lru_cache(maxsize=50000)
def rational(v):
    return Fraction(float(v)).limit_denominator(10**7)

def integer_scale(values):
    f = [rational(v) for v in values]
    d = math.lcm(*(x.denominator for x in f))
    z = [x.numerator*(d//x.denominator) for x in f]
    if max(map(abs, z), default=0) > 10**12 or d > 10**12:
        raise ArithmeticError("large common denominator")
    return np.array(z, dtype=np.int64), d

def optimum(k, r, L):
    _, _, _, E, kinds, O, c = kernel(r)
    h = np.array([{"palette": 2*k+1, "vertex": k, "zero": 0}[s] for s in kinds])
    L = np.array(L)
    sign = np.where(L%2, 1, -1)
    A = O.multiply(sign[:, None]).tocsr()
    b = np.where(L%2, L//2, L//2-k)
    ans = linprog(c, A, b, E, h, method="highs-ds")
    phase1 = ans.status == 2
    if phase1:
        A = sparse.hstack([A, -np.ones((len(b), 1), dtype=int)], format="csr")
        E = sparse.hstack([E, sparse.csr_matrix((len(h), 1), dtype=int)], format="csr")
        c = np.r_[np.zeros(len(c), dtype=int), 1]
        ans = linprog(c, A, b, E, h, method="highs-ds")
    assert ans.success, ans.message
    # Floating point only locates certificates. Accept a value only after
    # exact integer primal feasibility, dual feasibility and zero gap.
    x, dx = integer_scale(ans.x)
    y, dy = integer_scale(np.r_[ans.eqlin.marginals, ans.ineqlin.marginals])
    v, w = y[:len(h)], y[len(h):]
    assert np.all(x >= 0) and np.array_equal(E@x, h*dx) and np.all(A@x <= b*dx)
    assert np.all(w <= 0) and np.all(E.T@v+A.T@w <= c*dy)
    primal = Fraction(int(c@x), dx)
    dual = Fraction(int(h@v+b@w), dy)
    assert primal == dual
    if phase1 or primal > k+1:
        print("EXCEPTIONAL", k, r, list(L), "phase1", phase1, "value", primal,
              "dual eq/ineq", list(v), list(w), "denominator", dy, flush=True)
        assert not phase1 or primal > 0
    return phase1, primal

for k in (2, 3, 5):
    for r in (1, 2, 3):
        hist, girths = Counter(), Counter()
        best = None
        for trial in range(64):
            seed = 100000*k+1000*r+trial
            L, og = instance(k, r, seed)
            phase1, u = optimum(k, r, L)
            if phase1 or u > k+1:
                raise SystemExit
            hist[u-k] += 1
            girths[og] += 1
            if best is None or u > best[0]:
                best = (u, seed, L)
        print("k,annuli", k, r, "exact histogram U-k", dict(sorted(hist.items())),
              "odd girths", dict(girths), "maximizer", best, flush=True)
```
