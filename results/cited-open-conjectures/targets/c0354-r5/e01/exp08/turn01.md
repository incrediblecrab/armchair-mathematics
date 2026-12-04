```python
from functools import lru_cache
from itertools import product
from math import comb
from time import monotonic

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

@lru_cache(None)
def tail(m, t):
    return sum(comb(m, j) for j in range((m - t)//2 + 1))

def optimizers(n, p, q):
    choices = [(2 * tail(x, p) * tail(n-1-x, q), x)
               for x in range(p, n-q, 2)]
    best = max(v for v, x in choices)
    return best, [x for v, x in choices if v == best]

@lru_cache(96)
def profiles(x, y, s):
    a, b = min(x, s), max(0, s-x-1)
    sizes = np.array([a, x-a, 1, b, y-b], dtype=np.int16)
    u = np.indices(tuple(sizes+1), dtype=np.int16).reshape(5, -1).T.copy()
    w = np.ones(len(u), dtype=np.int64)
    for j, c in enumerate(sizes):
        w *= np.array([comb(int(c), h) for h in range(c+1)])[u[:, j]]
    pref = u[:, 0] + (s > x)*u[:, 2] + u[:, 3]
    return sizes, u, w, u.sum(axis=1), pref

def cut(sizes, L, R, lw, rw, p, q):
    nl, nr = len(L), len(R)
    mass = int(lw.sum())
    if not nl:
        return 0, np.zeros(0, bool), np.zeros(nr, bool)
    d = L[:, None, :] + R[None, :, :] - sizes
    bad = ((np.maximum(d, 0).sum(axis=2) < p) |
           (np.maximum(-d, 0).sum(axis=2) < q))
    i, j = np.nonzero(bad)
    src, sink = nl+nr, nl+nr+1
    row = np.r_[np.full(nl, src), i, nl+np.arange(nr)]
    col = np.r_[np.arange(nl), nl+j, np.full(nr, sink)]
    cap = np.r_[lw, np.full(len(i), mass+1, dtype=np.int64), rw]
    assert int(cap.max()) < 2**31 and mass < 2**31
    g = csr_matrix((cap, (row, col)), shape=(sink+1, sink+1))
    f = maximum_flow(g, src, sink)
    residual = g - f.flow
    residual.eliminate_zeros()
    # The largest source side among minimum cuts detects nonempty tied trades.
    reaches_sink = breadth_first_order(residual.T.tocsr(), sink, directed=True,
                                       return_predecessors=False)
    on_source = np.ones(sink+1, bool)
    on_source[reaches_sink] = False
    add, rem = on_source[:nl], on_source[nl:src]
    assert not bad[add][:, ~rem].any()
    assert int(lw[add].sum() - rw[rem].sum()) == mass - int(f.flow_value)
    return int(f.flow_value), add, rem

def check(n, p, q, stats):
    best, xs = optimizers(n, p, q)
    stats["triples"] += 1
    for x in xs:
        stats["products"] += 1
        y = n-1-x
        for k in range(p, n-q+1):
            t = max(p, 2*k-n+q)
            for i in range(min(k-t, (n-t)//2)+1):
                s = t+2*i
                c, u, w, rank, pref = profiles(x, y, s)
                P = ((u[:, 0]+u[:, 1] >= (x+p)//2) &
                     (u[:, 3]+u[:, 4] <= (y-q)//2))
                H = (rank == k) & (pref >= t+i)
                assert int(w[P].sum()) == best
                left, right = H & ~P, P & ~H
                L, R, lw, rw = u[left], u[right], w[left], w[right]
                mass = int(lw.sum())
                v, add, rem = cut(c, L, R, lw, rw, p, q)
                stats["cuts"] += 1
                stats["empty_left"] += (mass == 0)
                stats["sum_left"] += mass
                stats["sum_mincut"] += v
                tied_mass = int(lw[add].sum())
                key = (n,p,q,x,y,k,t,i)
                if v < mass:
                    chosen = np.vstack((u[P & H], R[~rem], L[add]))
                    a = min(int(np.maximum(h+chosen-c, 0).sum(1).min()) for h in chosen)
                    b = min(int(np.maximum(c-h-chosen, 0).sum(1).min()) for h in chosen)
                    size = int(w[P & H].sum()+rw[~rem].sum()+lw[add].sum())
                    assert a >= p and b >= q and size == best+mass-v
                    print("COUNTEREXAMPLE (n,p,q,x,y,k,t,i)", key, "cells", c.tolist(),
                          "benchmark,size,min-intersection,min-omissions", (best,size,a,b),
                          "left,cut", (mass,v), "add", L[add].tolist(),
                          "remove", R[rem].tolist(), flush=True)
                    return True
                stats["nonempty_ties"] += bool(tied_mass)
                if tied_mass > stats["largest_tie"][0]:
                    stats["largest_tie"] = (tied_mass, key, best, mass, v)
                if mass > stats["largest_left"][0]:
                    stats["largest_left"] = (mass, key, best, len(L), len(R), v)
    return False

def run():
    start = monotonic()
    for label, cases in [
        ("small exhaustive", [(n,p,q) for n in range(5,21)
                              for p in range(2,n-2) for q in range(2,n-p)
                              if (n-p-q)%2]),
        ("larger selected", [(p+q+d,p,q) for d in (15,19,23)
                             for p,q in product(range(2,7), repeat=2)
                             if p+q+d <= 30])
    ]:
        stats = dict(triples=0, products=0, cuts=0, empty_left=0,
                     sum_left=0, sum_mincut=0, nonempty_ties=0,
                     largest_tie=(0,), largest_left=(0,))
        for case in cases:
            if monotonic()-start > 255:
                print("TIME BUDGET; first untested triple", case, label, stats, flush=True)
                return
            if check(*case, stats):
                return
        print(label, stats, flush=True)

run()
```
