```python
from collections import Counter
from functools import cache
from math import comb
import numpy as np
import networkx as nx
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow

@cache
def tail(m, r):
    return sum(comb(m, i) for i in range(r + 1))

def sweep(n, p, q):
    h, rem = divmod(n-p-q-1, 2)
    assert rem == 0
    product_counts = [2*tail(p+2*r, r)*tail(q+2*(h-r), h-r)
                      for r in range(h+1)]
    B = max(product_counts)
    counts, ties, unresolved = Counter(), [], []

    def types(r0, r1):
        m = [p+2*r0, p-1+2*r1]
        cuts = np.array(sorted({0, n-1, m[0], m[0]+1, m[1], m[1]+1}))
        d = np.diff(cuts).astype(np.int16)
        x = np.indices(tuple(d+1), dtype=np.int16).reshape(len(d), -1)
        w = np.ones(x.shape[1], dtype=np.int64)
        for size, z in zip(d, x):
            w *= np.array([comb(int(size), j) for j in range(size+1)],
                          dtype=np.int64)[z]
        sides = []
        for e, r in enumerate((r0, r1)):
            pre, suf = cuts[1:] <= m[e], cuts[:-1] > m[e]
            ok = ((d[pre,None]-x[pre]).sum(0) <= r) & (x[suf].sum(0) <= h-r)
            ids = np.flatnonzero(ok)
            ids = ids[np.argsort(-w[ids], kind="stable")]
            sides.append((x[:,ids], w[ids]))
        return d, sides

    def conflicts(d, x, y):
        I = np.zeros((x.shape[1], y.shape[1]), dtype=np.int16)
        O = np.zeros_like(I)
        for size, xx, yy in zip(d, x, y):
            z = xx[:,None] + yy[None,:] - size
            I += np.maximum(z, 0)
            O += np.maximum(-z, 0)
        return (I < p) | (O < q)

    def lower_bound(d, sides, k):
        (x, wx), (y, wy) = [(z[:,:k], w[:k]) for z,w in sides]
        a, b = len(wx), len(wy)
        i, j = np.nonzero(conflicts(d, x, y))
        scale = 1 + (max(int(wx.sum()), int(wy.sum())) >> 22)
        s, t = a+b, a+b+1
        G = coo_matrix((np.r_[wx//scale, wy//scale, np.full(len(i), 1<<23)].astype(np.int32),
                        (np.r_[np.full(a,s), np.arange(a,a+b), i],
                         np.r_[np.arange(a), np.full(b,t), a+j])),
                       shape=(t+1,t+1)).tocsr()
        return int(maximum_flow(G, s, t, method="dinic").flow_value)*scale

    for r0 in range(h+1):
        for r1 in range(h+1):
            if p == q and r0+r1 > h:
                continue
            mult = 2 if p == q and r0+r1 < h else 1
            W0 = 2*tail(p+2*r0, r0)*tail(q-1+2*(h-r0), h-r0)
            W1 = 2*tail(p-1+2*r1, r1)*tail(q+2*(h-r1), h-r1)
            W = W0+W1
            if W < B:
                counts["strict: admission"] += mult
                continue
            d, sides = types(r0, r1)
            (x, wx), (y, wy) = sides
            assert (int(wx.sum()), int(wy.sum())) == (W0, W1)
            for k in (64, 192, 480):
                if lower_bound(d, sides, k) > W-B:
                    counts["strict: partial flow"] += mult
                    break
            else:
                if len(wx)*len(wy) > 5_000_000:
                    unresolved.append((r0, r1))
                    counts["unresolved"] += mult
                    continue
                a, b = len(wx), len(wy)
                G = nx.DiGraph()
                s, t = a+b, a+b+1
                G.add_weighted_edges_from(((s,i,int(w)) for i,w in enumerate(wx)), weight="capacity")
                G.add_weighted_edges_from(((a+j,t,int(w)) for j,w in enumerate(wy)), weight="capacity")
                for start in range(0,a,128):
                    i,j = np.nonzero(conflicts(d, x[:,start:start+128], y))
                    G.add_edges_from(zip((start+i).tolist(), (a+j).tolist()), capacity=W+1)
                cost, (src, snk) = nx.minimum_cut(G,s,t)
                L = np.array([i for i in range(a) if i in src],dtype=int)
                R = np.array([j for j in range(b) if a+j in snk],dtype=int)
                opt = int(wx[L].sum()) + int(wy[R].sum())
                assert opt == W-cost
                assert not any(conflicts(d, x[:,L[i:i+128]], y[:,R]).any()
                               for i in range(0,len(L),128))
                if opt > B:
                    print("WIN", (n,p,q,r0,r1), "cells",d.tolist(),
                          "admitted", (W0,W1), "cut",cost, "optimum",opt,"product",B)
                    for e,(z,ind) in enumerate(((x,L),(y,R))):
                        print("slice", e, "retained types", z[:,ind].T.tolist(), flush=True)
                    return True
                if opt == B:
                    ties.append((r0,r1))
                    counts["exact tie"] += mult
                else:
                    counts["strict: full flow"] += mult
    assert sum(counts.values()) == (h+1)**2
    print((n,p,q), "product",B, "product r",
          [r for r,z in enumerate(product_counts) if z==B],
          "ordered splits",dict(counts), "tie representatives",ties,
          "unresolved representatives",unresolved, flush=True)
    return False

for triple in [(49,2,2),(49,2,6),(49,3,9),(49,8,8),(57,2,12),(57,4,8)]:
    if sweep(*triple):
        break
```
